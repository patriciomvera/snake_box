import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s31152 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 3959791659) (lf 8264952087519248678956) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 9371909871923351961676) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 7674638245168773726220) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403029131) (lf 837764097616855084) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 9371981911925203976236) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 1035953265466703956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 8191147083631627206676) (lf 1957999) (lf 1957999))) (node (node (lf 5704687637) (lf 98964099989511) (lf 5704687637) (lf 5704687637)) (node (lf 12819259559) (lf 7896044232040197341236) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631495) (lf 124805308317708) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564565) (lf 936845490254381104) (lf 7852564565) (lf 7852564565))) (node (node (lf 15033704600) (lf 139646903238740) (lf 15033704600) (lf 15033704600)) (node (lf 175926021652528) (lf 918836584202731578) (lf 175926021652528) (lf 175926021652528)) (node (lf 6376087631) (lf 1022425979412856888) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 8191327250706466537534) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 9371783753541599313964) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436448843) (lf 1080976068808933452) (lf 5436448843) (lf 5436448843)) (node (lf 66528037642313) (lf 5682263785514463297550) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918813498284261508) (lf 1026915282100977708) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8855234388183685070992) (lf 7600896323561772761134) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709085573265) (lf 1008923972329013334) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911055) (lf 8560145015501272629268) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 102262634921989) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 918833288083767348) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769429) (lf 124805308383252) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 999903581619077182) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414891845003001860) (lf 1026940570868416602) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904068) (lf 1035930175722389562) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1008928926708973774) (lf 1022439175700070488) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211559))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 963864884029325356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697860) (lf 8265123242996786741326) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 909355) (lf 846773496498749454) (lf 909355) (lf 909355))) (node (node (lf 927837190347636870) (lf 927837189810274350) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824083) (lf 981880382318870574) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9371972930014716657754) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 6125057705276382412822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139161) (lf 1035940073541779532) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 1080962874132299828) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107521051) (lf 1022431474957811738) (lf 6107521051) (lf 6107521051)) (node (lf 14093884496544902529086) (lf 8560081975002093977638) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 1035953265466703877) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 8412724206189379584058) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101272273) (lf 7010429357724455305228) (lf 15101272273) (lf 15101272273)) (lf 3473717))) (node (node (node (lf 1384583) (lf 3187075) (lf 1384583) (lf 1384583)) (node (lf 131403519221927) (lf 8412697176895033917484) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609573945547) (lf 1026938369496236116) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194661) (lf 855771900063236116) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 927840488345157684) (lf 14027071633) (lf 14027071633)) (node (lf 134702322458773) (lf 8855446057362144362542) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1144037459111116896) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 7231979445490303877146) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 221197) (lf 113258624122958) (lf 221197) (lf 221197)) (node (lf 4228341807) (lf 8412724202890844700724) (lf 4228341807) (lf 4228341807)) (node (lf 745549) (lf 127558583844968) (lf 745549) (lf 745549)) (node (lf 3514795) (lf 7969930285327948841008) (lf 3514795) (lf 3514795))) (node (node (lf 7046766629) (lf 6641611587432091074604) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 8265069198701746569292) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076771388835266596) (lf 747685508469276684) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522881)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 810742498980167724) (lf 11745468587) (lf 11745468587)) (node (lf 6107521035) (lf 8412724216084984234060) (lf 6107521035) (lf 6107521035)) (node (lf 9076870068535266394278) (lf 7010591487311040937996) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476787339) (lf 918828891043889196) (lf 11476787339) (lf 11476787339)) (node (lf 7583703087) (lf 6862999539014284247086) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 1080990361923141716) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 7674674278363839266836) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454231) (lf 8486340042399976734772) (lf 16577454231) (lf 16577454231)) (node (lf 122609976533143) (lf 1022424876948422668) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007221) (lf 103366442352696) (lf 2007221) (lf 2007221))) (node (node (lf 1335331) (lf 1008923973335646294) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 918836586618650682) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 1044959920468590648) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 8560262142076933308496) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 8043699245025388494892) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 981897974504915022) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659625) (lf 846758103335731214) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1171471) (lf 1080958476085460999) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8264979110216524578862) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 8855473100950141190230) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040714415) (lf 8560262109091584475156) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410069) (lf 1144016568860000314) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 8043708256622689763380) (lf 12416622761) (lf 12416622761)) (node (lf 103972048106303450790821912) (lf 1022431474555158548) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164312) (lf 972886381901316166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125905692565667) (lf 119855693889626) (lf 125905692565667) (lf 125905692565667)) (node (lf 918844288368394372) (lf 8043744288718243676218) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1144036915530088654) (lf 5682236762817187397644) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3375405))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 1035922479140995116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 8412724217184495861838) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958125) (lf 8191327224318187470862) (lf 1958125) (lf 1958125))) (node (node (lf 5435957263) (lf 1008901983103090734) (lf 5435957263) (lf 5435957263)) (node (lf 11363716797751741530148) (lf 1144009971320127534) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134419) (lf 1080983765390327898) (lf 14430134419) (lf 14430134419)) (node (lf 16175145169) (lf 792721505682587674) (lf 16175145169) (lf 16175145169))) (node (node (lf 6107389979) (lf 1144026463994478599) (lf 6107389979) (lf 6107389979)) (node (lf 105015911276699) (lf 8265105214304626065460) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 124805711134758) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783967) (lf 7969822198936891752496) (lf 17114783967) (lf 17114783967))) (node (node (lf 11745435815) (lf 125353252028516) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044291) (lf 9371954898024021098554) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976446263456) (lf 8191020978444014092300) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326265))) (node (node (node (lf 1384581) (lf 3383707) (lf 1384581) (lf 1384581)) (node (lf 105015105904807) (lf 9371927868729675431980) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858267791) (lf 1144031961552699476) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 999887088139354132) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 963869285364187188) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 8855464071760653877294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1080989262948466788) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 8560262112390119358490) (lf 2007219) (lf 2007219))) (node (node (lf 4228079639) (lf 117656670355540) (lf 4228079639) (lf 4228079639)) (node (lf 8523341871) (lf 9371954894725486215220) (lf 8523341871) (lf 8523341871)) (node (lf 696397) (lf 1022435873675477028) (lf 696397) (lf 696397)) (node (lf 3211529) (lf 972880885953790008) (lf 3211529) (lf 3211529))) (node (node (lf 11342766245) (lf 7895990184446622285868) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 963882476215369804) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 855771899526365196) (lf 128108474179749) (lf 128108474179749)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 837764094328520748) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 9371954907919625748556) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243941) (lf 936852085981970444) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7453250302387237781643) (lf 981879282806915077) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 7896017207143898185774) (lf 7583703057) (lf 7583703057)) (node (lf 101553310987325458780586000) (lf 1144046255204073556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735119) (lf 855787293226024980) (lf 8523735119) (lf 8523735119))) (node (node (lf 5838675991) (lf 102263641767994) (lf 5838675991) (lf 5838675991)) (node (lf 1107989974287270038) (lf 7600977391653600460852) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571222) (lf 1022439170599796748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 972878685319921720) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476983971) (lf 1080981567373705302) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 8265069188806141919290) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 1022431477776384068) (lf 140202833862875) (lf 140202833862875)) (lf 3408159))) (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 8855355984270085161004) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 1144027563506171982) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 792721504877281294) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5301985295) (lf 1144008872412823596) (lf 5301985295) (lf 5301985295)) (node (lf 1482931) (lf 9371783754641110941742) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 9372026971011221946454) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992464) (lf 828750302433181718) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780631) (lf 963882479369502796) (lf 10805780631) (lf 10805780631)) (node (lf 34638576115739) (lf 8855364995867386429492) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622509721) (lf 1022413882503069718) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 999917875270238296) (lf 1040507) (lf 1040507))) (node (node (lf 125906229502117) (lf 1026943869403299936) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 8855401027962940342330) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690018385) (lf 846754804666581004) (lf 53332690018385) (lf 53332690018385)) (lf 3506477))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 8043744281021662281772) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 9371972923417646891086) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958115) (lf 6789095454835348815892) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 95666438078510) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 9371909855430677545006) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 8855464099248444571744) (lf 48933972369477) (lf 48933972369477)) (node (lf 8892402629997261095088) (lf 891800697484918810) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 102264984453258) (lf 963883578881130574) (lf 102264984453258) (lf 102264984453258)) (node (lf 846779546229620890) (lf 963869284357554228) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060489179290) (lf 124807321747518) (lf 122060489179290) (lf 122060489179290)) (node (lf 17114587327) (lf 891816092124102704) (lf 17114587327) (lf 17114587327))) (node (node (lf 8486285992611741450374) (lf 126452763656294) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 9371972912422530613306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876195) (lf 720660612170072076) (lf 1876195) (lf 1876195)) (lf 3473723))) (node (node (node (lf 1646737) (lf 3506559) (lf 1646737) (lf 1646737)) (node (lf 131403384938639) (lf 1008900882584829996) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439695047) (lf 1080983764853276756) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177933) (lf 7010501419716539875348) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 1008905281503756340) (lf 14161191059) (lf 14161191059)) (node (lf 12416606375) (lf 1035923579860729902) (lf 12416606375) (lf 12416606375)) (node (lf 103367511432038389123694614) (lf 9372026979807314968678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 999889287967916068) (lf 1859795) (lf 1859795))) (node (node (lf 6375858203) (lf 123154228576340) (lf 6375858203) (lf 6375858203)) (node (lf 8523341883) (lf 9371972909123995729972) (lf 8523341883) (lf 8523341883)) (node (lf 6510338139) (lf 103365904982064) (lf 6510338139) (lf 6510338139)) (node (lf 3326217) (lf 8560262128882793775160) (lf 3326217) (lf 3326217))) (node (node (lf 11879653541) (lf 8486285994806401679404) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1035940071327039564) (lf 14564270279) (lf 14564270279)) (node (lf 9003074083391570215076) (lf 999887087602483212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 8412553061706957799468) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 9371972922318135263308) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243913) (lf 7674701295563557027852) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017446539126980612) (lf 1008900880973791239) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849681) (lf 8855247898978539700270) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595533) (lf 981902374564741206) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 999902481302142996) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879251) (lf 1008908580172857402) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 8265060178308352278580) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1022431474152505358) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 118759873577048) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894308389) (lf 1144031962157006934) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 9371873833230728282170) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 1022439174492110918) (lf 140202699612375) (lf 140202699612375)) (lf 3227941))) (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (node (lf 130304007577741) (lf 8265069181109560524844) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 8486466157483194499150) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 891800696679612430) (lf 893003) (lf 893003))) (node (node (lf 783705509597364358) (lf 837765197128482862) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1532083) (lf 9371864819434403758126) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 8855446081551400173658) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194345) (lf 936836693490270230) (lf 16175194345) (lf 16175194345))) (node (node (lf 12416393365) (lf 1008918475777507404) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957843482) (lf 981883680853753908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 119311374549144) (lf 1022439171270885398) (lf 119311374549144) (lf 119311374549144)) (node (lf 1941693) (lf 7010555471708161441828) (lf 1941693) (lf 1941693))) (node (node (lf 8412526040113556504708) (lf 123154362990688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 8486484160886587736122) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025179297) (lf 720657313635139596) (lf 123710025179297) (lf 123710025179297)) (lf 3309873))) (node (node (node (lf 598057) (lf 3424633) (lf 598057) (lf 598057)) (node (lf 105015240155307) (lf 8855401020266358947884) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465358) (lf 9372026966613175435342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859755) (lf 8191048004439824875540) (lf 1859755) (lf 1859755))) (node (node (lf 10805715085) (lf 837768495663366196) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 981880384332185646) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385237) (lf 1035951067651424352) (lf 5973385237) (lf 5973385237)) (node (lf 974931) (lf 1044923084815794202) (lf 974931) (lf 974931))) (node (node (lf 981886983751221386) (lf 1008919575154917454) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107373) (lf 8486484157588052852788) (lf 12685107373) (lf 12685107373)) (node (lf 6510305357) (lf 118757994029144) (lf 6510305357) (lf 6510305357)) (node (lf 1974497) (lf 1044938479454978096) (lf 1974497) (lf 1974497))) (node (node (lf 3825541159) (lf 1144046255673950320) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1080966173204283450) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 7305604284502109274124) (lf 1876069) (lf 1876069)) (lf 3375425))) (node (node (node (lf 7379454317793767374980) (lf 810742494416699397) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 1026915281094344748) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 1035951066443415636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 7010555462912068419604) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 1035926877187244039) (lf 12013756563) (lf 12013756563)) (node (lf 16577454265) (lf 1144009971320422446) (lf 16577454265) (lf 16577454265)) (node (lf 135804653084887) (lf 1022395190134030348) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 828759099197292592) (lf 2007157) (lf 2007157))) (node (node (lf 1288081174635429910) (lf 126452763508820) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 140200551866543) (lf 1080962874669400116) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523620447) (lf 1022431476434206768) (lf 8523620447) (lf 8523620447)) (node (lf 3244303) (lf 999906882033008708) (lf 3244303) (lf 3244303))) (node (node (lf 15637815465) (lf 6862999537914772619308) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 8265105227498765598796) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798886) (lf 6789194529629104635916) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 3959808043) (lf 8412526040109193527340) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 8265123241897275113548) (lf 5302231115) (lf 5302231115)) (node (lf 135805324288167) (lf 7969786150348663422988) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476770955) (lf 918828887084204037) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 1080958476622889004) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092016033906830) (lf 1080989262411497556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 846777894947979284) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840614172431630340) (lf 98965107179572) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819259543) (lf 8043618184630142189620) (lf 12819259543) (lf 12819259543)) (node (lf 122609976631447) (lf 1022407284762116108) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 972874287273410608) (lf 7852564533) (lf 7852564533))) (node (node (lf 15033704592) (lf 139647037456468) (lf 15033704592) (lf 15033704592)) (node (lf 21475344440) (lf 8265060181606887161914) (lf 21475344440) (lf 21475344440)) (node (lf 8523604059) (lf 1022431476971077688) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 8560262132181328658494) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 7600977387255553949740) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 9372026965513663807564) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751456828358694338600) (lf 720657313769357326) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7527046280383705464964) (lf 1035922479140667397) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 837765193840148526) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709085556937) (lf 9371954913417183887446) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911023) (lf 8191237155624174780436) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 102263507845178) (lf 1677910037) (lf 1677910037)) (node (lf 8120639529) (lf 9371864822732938641460) (lf 8120639529) (lf 8120639529)) (node (lf 66526426865737) (lf 1022413882368851988) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023655) (lf 1044939577892864062) (lf 2023655) (lf 2023655))) (node (node (lf 88255274414894044227608580) (lf 1035947767908483077) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907571876035) (lf 1080966172667183162) (lf 125907571876035) (lf 125907571876035)) (node (lf 1144037465621479638) (lf 1044959922616074328) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3260711))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 981879282807242796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936861435992506508) (lf 8855419053356566134862) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811051) (lf 7674638246268285353998) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 95666437783598) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1008901980485746734) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 8855473103149164445786) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856721) (lf 6789149499130388987926) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 112159112495180) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 98964100251700) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825607806998102042) (lf 1022435873004388378) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 7231952430489609371686) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144904496058220550) (lf 1035953267547095140) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821732469624815622) (lf 8486511182484352008250) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 7231790286609372577804) (lf 123709622460577) (lf 123709622460577)) (lf 3522869))) (node (node (node (lf 1646727) (lf 3219847) (lf 1646727) (lf 1646727)) (node (lf 105015240155279) (lf 8486484153190006341676) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300559) (lf 1035945568885194836) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 891800697082265620) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 98964972666932) (lf 14027202705) (lf 14027202705)) (node (lf 6936804533563976614036) (lf 1008901982096457774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587207) (lf 8855473108646722584676) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023669) (lf 7305766421785276301338) (lf 2023669) (lf 2023669))) (node (node (lf 172045) (lf 113258758340686) (lf 172045) (lf 172045)) (node (lf 516155) (lf 8486511179185817124916) (lf 516155) (lf 516155)) (node (lf 6510256205) (lf 1022413883442593828) (lf 6510256205) (lf 6510256205)) (node (lf 3547567) (lf 8191327243009885143088) (lf 3547567) (lf 3547567))) (node (node (lf 3825606697) (lf 6862972516317008347180) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 8855365009061525962828) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132901) (lf 792721504743063564) (lf 130307766132901) (lf 130307766132901)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 9371756731943835041836) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 8486511192379956658252) (lf 13893214411) (lf 13893214411)) (node (lf 9076843046387410583718) (lf 7674674273965792755724) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624270987) (lf 94566926155820) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 7527082325669036064814) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192783) (lf 126451891093588) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735143) (lf 7969822183543728963604) (lf 8523735143) (lf 8523735143))) (node (node (lf 98966046916740) (lf 927843786745823290) (lf 98966046916740) (lf 98966046916740)) (node (lf 16577257623) (lf 8855274923874838855732) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 1022425976460066828) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 855785095008075832) (lf 16443547829) (lf 16443547829))) (node (node (lf 2617548835) (lf 1035945568885194757) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9371864826031473524794) (lf 4765294659) (lf 4765294659)) (node (lf 8523604047) (lf 124807724630084) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 8560289168072744091736) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448781) (lf 1008919572671791182) (lf 5436448781) (lf 5436448781)) (node (lf 1080992019110461640) (lf 7010429358823966933006) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3154255887) (lf 1080958477629521964) (lf 3154255887) (lf 3154255887)) (node (lf 3959857203) (lf 8486340039101441851438) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 1035945570093285462) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762097385646) (lf 8560289130689348747284) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5972893717) (lf 927853682350473292) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 8265069185507607035956) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297584074776) (lf 1022435872601735188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164280) (lf 999907979665588294) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229436579) (lf 119855828107354) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 8265105217603160948794) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 720654015100207116) (lf 1843297) (lf 1843297)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1080958476085788716) (lf 1433647) (lf 1433647)) (node (lf 1062963875027648652) (lf 8855446074954330406990) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941731) (lf 720658413683654676) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 1026916381478387758) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 8265105211006091182126) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14698569923) (lf 9372026973210245202010) (lf 14698569923) (lf 14698569923)) (node (lf 16175145137) (lf 828750302701617178) (lf 16175145137) (lf 16175145137))) (node (node (lf 6107389979) (lf 1144026464598868044) (lf 6107389979) (lf 6107389979)) (node (lf 105015911211163) (lf 8412679166894570913844) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 124806382223408) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783935) (lf 8560118009296671146032) (lf 17114783935) (lf 17114783935))) (node (node (lf 11745419427) (lf 1080990361923141637) (lf 11745419427) (lf 11745419427)) (node (lf 127008023109831) (lf 8486529196882861523002) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859683) (lf 720658413146783756) (lf 1859683) (lf 1859683)) (lf 3359035))) (node (node (node (lf 1646725) (lf 3408255) (lf 1646725) (lf 1646725)) (node (lf 105015105904783) (lf 8412724198492798189612) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606508239) (lf 1008926169741606996) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315497005) (lf 1044923084413141012) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 981883680853491717) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1026916380605972526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 9372026978707803340900) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 747687708834709540) (lf 2023651) (lf 2023651))) (node (node (lf 6375563287) (lf 117656804573268) (lf 6375563287) (lf 6375563287)) (node (lf 1040447) (lf 8486529193584326639668) (lf 1040447) (lf 1040447)) (node (lf 1826911) (lf 1044959919126413348) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 7969849224932702535736) (lf 3227913) (lf 3227913))) (node (node (lf 11879653543) (lf 8043564137036567134252) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 981896874993287244) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229124) (lf 891800696545394700) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 7896044227642150830124) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 8486529206778466173004) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755045) (lf 972880883000999948) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 981879285692973100) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 8043591159733843034158) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901283135817486237712) (lf 139646433427540) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735087) (lf 882808890990297108) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838659603) (lf 963872583899070522) (lf 5838659603) (lf 5838659603)) (node (lf 1107986675349635222) (lf 918833285667848244) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 1044959917515800588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 999900283084193848) (lf 8121147479) (lf 8121147479))) (node (node (lf 8338730055520019054755) (lf 117656670634070) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 8486430117691059191866) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 1022435875822960708) (lf 123710025162959) (lf 123710025162959)) (lf 3490079))) (node (node (node (lf 303109) (lf 3506535) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 918828890037256236) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 8043744299713359953998) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110232232) (lf 828750301896310798) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81605370723237347941498886) (lf 810743593928343557) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550840499) (lf 918829987132964910) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 1144031961552978006) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992432) (lf 103364831658006) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393367) (lf 963882479503720524) (lf 12416393367) (lf 12416393367)) (node (lf 32439015923739) (lf 927840487338524724) (lf 32439015923739) (lf 32439015923739)) (node (lf 123159866687688) (lf 1022425977131155478) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007707) (lf 1044953871544025176) (lf 1007707) (lf 1007707))) (node (node (lf 6641602578041397330052) (lf 1035951066443415557) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 963872582892437562) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 7010402336126691033100) (lf 6510288977) (lf 6510288977)) (lf 3522861))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 8265105209906579554348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784527) (lf 8855473096552094679118) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958091) (lf 7010456383720266088468) (lf 1958091) (lf 1958091))) (node (node (lf 10805715087) (lf 1144009971790233646) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995733) (lf 8265123225404600696878) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972369429) (lf 1026943868396666976) (lf 48933972369429) (lf 48933972369429)) (node (lf 974965) (lf 936836693758705690) (lf 974965) (lf 974965))) (node (node (lf 119857170497674) (lf 963883579015348302) (lf 119857170497674) (lf 119857170497674)) (node (lf 855786745484361882) (lf 9371909858729212428340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 124807724400708) (lf 120410617757850) (lf 120410617757850)) (node (lf 1148553160883421374) (lf 936852088397889584) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1384489) (lf 1144040757645852677) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 8855473085556978401338) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892579) (lf 6493947545257412608012) (lf 1892579) (lf 1892579)) (lf 3506491))) (node (node (node (lf 1384601) (lf 3539327) (lf 1384601) (lf 1384601)) (node (lf 131404458745999) (lf 9371954890327439704108) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439694991) (lf 119854821228628) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177901) (lf 6494001592850987663380) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 10403111059) (lf 10403111059)) (node (lf 12416606359) (lf 9371981913024715604014) (lf 12416606359) (lf 12416606359)) (node (lf 122610110882003) (lf 1144040757646000230) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 792724804620124198) (lf 1859763) (lf 1859763))) (node (node (lf 4228046863) (lf 123154362794068) (lf 4228046863) (lf 4228046863)) (node (lf 8523341871) (lf 8855473082258443518004) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 124807187660848) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 936853188714823742) (lf 3195149) (lf 3195149))) (node (node (lf 12416524453) (lf 8855220876281263800364) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1080976068271833164) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 1044923083876270092) (lf 1892455) (lf 1892455)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 8486340038001930223660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 8855473095452583051340) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755017) (lf 7969849200743446724620) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835723) (lf 1008900883591462956) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030833321) (lf 810743598491795502) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085573321) (lf 9371927891819419615318) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 7674701299961603538964) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429659287) (lf 1026922978548154426) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 8412634130898297126964) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 1022435872199081998) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 122058408460382) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894341157) (lf 1008926172224684122) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 963872580610719802) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612367) (lf 1022435876628267088) (lf 140202699612367) (lf 140202699612367)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 8412643133699505373228) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 8855401038958056620110) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 936836692953399310) (lf 892971) (lf 892971))) (node (node (lf 927820697673220230) (lf 918829990421299246) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466531) (lf 8265069182209072152622) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 1008926171352268890) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 972865490509299734) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877013) (lf 1026932874152804428) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 1008905279020630068) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 124805308432410) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16376496316) (lf 7231916400593078714404) (lf 16376496316) (lf 16376496316))) (node (node (lf 8412526040113757855876) (lf 1144037459110920197) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 47834057990211) (lf 8855419042361449857082) (lf 47834057990211) (lf 47834057990211)) (node (lf 15101321425) (lf 6493920523659648335884) (lf 15101321425) (lf 15101321425)) (lf 3375413))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 963864886311043116) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929432590) (lf 1144027563506466894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1663147) (lf 792721505279934484) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 837768490630152199) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 9371927869829187059758) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 9371981940512506298464) (lf 48933972254741) (lf 48933972254741)) (node (lf 974899) (lf 6789194537325686030362) (lf 974899) (lf 974899))) (node (node (lf 981886983751221386) (lf 1008919575289135182) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685058221) (lf 8855419039062914973748) (lf 12685058221) (lf 12685058221)) (node (lf 794715) (lf 124809066578008) (lf 794715) (lf 794715)) (node (lf 17047617760) (lf 7969849220534656024624) (lf 17047617760) (lf 17047617760))) (node (node (lf 7046766631) (lf 1144046255808168048) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 9372026955618059157562) (lf 5436416071) (lf 5436416071)) (node (lf 57731139018789) (lf 7674539165976971395084) (lf 57731139018789) (lf 57731139018789)) (lf 3408193))) (node (node (node (lf 1138699) (lf 810742499852582956) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 9371972904725949218860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191291231262545068174) (lf 1080987063388209236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941709) (lf 7231916391796985692180) (lf 1941709) (lf 1941709))) (node (node (lf 14161240211) (lf 1080962875541815348) (lf 14161240211) (lf 14161240211)) (node (lf 12416508055) (lf 7527109350565335220276) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 1022398488668962828) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 103365905481776) (lf 8121131109) (lf 8121131109))) (node (node (lf 1288081174635429902) (lf 131950321729620) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 17114325167) (lf 9372026952319524274228) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451415) (lf 1022435874480783408) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 972891881338503248) (lf 3178773) (lf 3178773))) (node (node (lf 15637881001) (lf 7527082324569524437036) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 8486466156383682871372) (lf 14564335817) (lf 14564335817)) (node (lf 108202919607636519910162470) (lf 846773496364531724) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3440975))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 3959775267) (lf 8486313016404165951532) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 981896877006602316) (lf 6107537483) (lf 6107537483)) (node (lf 128108608413863) (lf 8191147079233580695564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624254603) (lf 918828890909671468) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 9372026947921477763116) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 125352379449428) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 7010591491709087449108) (lf 8523751535) (lf 8523751535))) (node (node (lf 810731505810817156) (lf 1144013270325116980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12013854871) (lf 8264979113515059462196) (lf 12013854871) (lf 12013854871)) (node (lf 118211661586583) (lf 1022413881831981068) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 999895885037682736) (lf 7852433461) (lf 7852433461))) (node (node (lf 123156108083344) (lf 981902375437156438) (lf 123156108083344) (lf 123156108083344)) (node (lf 21475344432) (lf 8486421110491804434490) (lf 21475344432) (lf 21475344432)) (node (lf 69825364418639) (lf 1022435875017654328) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 8560226106682844512324) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292748) (lf 918828887621337132) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5167996941) (lf 1144026463994839116) (lf 5167996941) (lf 5167996941)) (node (lf 132506789404901) (lf 6493920524759159963662) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 918828891447050372) (lf 1080958476085460997) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026295952) (lf 7896044228741662457902) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178579145) (lf 8486529212276024311894) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 8191291198819703324692) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410071) (lf 102262634921991) (lf 3825410071) (lf 3825410071)) (node (lf 8120639513) (lf 927840484922605620) (lf 8120639513) (lf 8120639513)) (node (lf 66526426865689) (lf 1022418280415428628) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023639) (lf 936856485370658884) (lf 2023639) (lf 2023639))) (node (node (lf 125905424130211) (lf 1035947769988956250) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311491) (lf 102262635135034) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144037465621479630) (lf 1044959923018727518) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309863))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 1008900880974118956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 981897976518230094) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 8560081961807954444302) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 981880385204600878) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 1026916379263664174) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 1035947769116541018) (lf 14698602707) (lf 14698602707)) (node (lf 16175177937) (lf 846773497035620374) (lf 16175177937) (lf 16175177937))) (node (node (lf 483355) (lf 1144026463994478597) (lf 483355) (lf 483355)) (node (lf 103916399648923) (lf 1144013269855010868) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066955) (lf 1044959918455324698) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544365527102) (lf 8560118003799113007142) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144907794660253702) (lf 1080989263820882020) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217821735768226848774) (lf 8855446063959214129210) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101272225) (lf 7674512144379207122956) (lf 15101272225) (lf 15101272225)) (lf 3178809))) (node (node (node (lf 1187973) (lf 3416479) (lf 1187973) (lf 1187973)) (node (lf 131404458762415) (lf 8855419034664868462636) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609573945543) (lf 1080981565829988436) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 936836693356052500) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 963869282075574277) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 9371954891426951331886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 1035953266674679908) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 8191291202118238208026) (lf 2007267) (lf 2007267))) (node (node (lf 156132396138508) (lf 1144027563976278094) (lf 156132396138508) (lf 156132396138508)) (node (lf 8523341883) (lf 8855446060660679245876) (lf 8523341883) (lf 8523341883)) (node (lf 794709) (lf 1022418281489170468) (lf 794709) (lf 794709)) (node (lf 3383707) (lf 8560262124484747264048) (lf 3383707) (lf 3383707))) (node (node (lf 7046832169) (lf 7527055302971760164908) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 927853681478058060) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644037) (lf 828750301762093068) (lf 134705812644037) (lf 134705812644037)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 12550774955) (lf 7527109346167288709164) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 8855446073854818779212) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 8191183108030599725068) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476885643) (lf 963864884028997637) (lf 11476885643) (lf 11476885643)) (node (lf 7583703085) (lf 7600869301964008489006) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434513) (lf 1144040757645852756) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 8191183112428646236180) (lf 7449927759) (lf 7449927759))) (node (node (lf 98966248267908) (lf 927843786880041018) (lf 98966248267908) (lf 98966248267908)) (node (lf 855785096216887446) (lf 837768494790950964) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061571270) (lf 1022431474018287628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 891813892027105336) (lf 2023543) (lf 2023543))) (node (node (lf 3422855203) (lf 1035945570965700694) (lf 3422855203) (lf 3422855203)) (node (lf 13356277955) (lf 927843783457488954) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195735) (lf 124809066807384) (lf 123710025195735) (lf 123710025195735)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 8412634126500250615852) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167947789) (lf 1080977167783460942) (lf 5167947789) (lf 5167947789)) (node (lf 1080992019110461608) (lf 720658413281001486) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5301739535) (lf 94566926450732) (lf 5301739535) (lf 5301739535)) (node (lf 3959840803) (lf 8855274920576303972398) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353737) (lf 9371981935014948159574) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 720660612841160726) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 927853682484691020) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 8412643138097551884340) (lf 101716906541208) (lf 101716906541208)) (node (lf 103972048137830297449857048) (lf 1044959918052671508) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543863466033208) (lf 972891879459455056) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125905692598437) (lf 1144034161046044762) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 8412679170193105797178) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338137) (lf 6493893502061884063756) (lf 6510338137) (lf 6510338137)) (lf 3440941))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 94566053740588) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1008919574282502222) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 6124994653782087483412) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 1080959577006932014) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 8855401021365870575662) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569875) (lf 1144034160576233562) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 103364831690778) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073868947) (lf 113258623828046) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 8486466143189543338036) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122060489244874) (lf 124806919094328) (lf 122060489244874) (lf 122060489244874)) (node (lf 17114718431) (lf 855787295105073200) (lf 17114718431) (lf 17114718431))) (node (node (lf 15503515811) (lf 1080990363332509798) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 8855464078357723643962) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 827491) (lf 7231799293808627335180) (lf 827491) (lf 827491)) (lf 3391803))) (node (node (node (lf 1253521) (lf 3441023) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 8486511174787770613804) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945487) (lf 1026940568519524436) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177957) (lf 6493992585651732906004) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403094675) (lf 981883683739484212) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 9371972905825460846638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 1144039658134372452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 792723705108496420) (lf 2023635) (lf 2023635))) (node (node (lf 4228079631) (lf 119855693643860) (lf 4228079631) (lf 4228079631)) (node (lf 4228341807) (lf 8855464075059188760628) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 1022435873809694758) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 7969876246530466807864) (lf 3260681) (lf 3260681))) (node (node (lf 12416524455) (lf 8264925065921484406828) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1008918473160163404) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229092) (lf 936836692819181580) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 8043618180232095678508) (lf 11745452171) (lf 11745452171)) (node (lf 14698537163) (lf 8855464088253328293964) (lf 14698537163) (lf 14698537163)) (node (lf 57731273498665) (lf 999902480765272076) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5167521805) (lf 981879282806915079) (lf 5167521805) (lf 5167521805)) (node (lf 97318524526737) (lf 8264952088618760306734) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553901350691461164236816) (lf 8265123247394833252438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449731119) (lf 936852086518841364) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256777027746147745798) (lf 981886982274367546) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287171734) (lf 7896125296833490157620) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061472918) (lf 124805308334094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 104466222415934) (lf 8523800679) (lf 8523800679))) (node (node (lf 1351717) (lf 117656804851798) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8855364999165921312826) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862863) (lf 1022431477910601798) (lf 140202833862863) (lf 140202833862863)) (lf 3178789))) (node (node (node (lf 565253) (lf 3342697) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 9371864818334892130348) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 8265105228598277226574) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992018976014504) (lf 103364831592462) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113811198713999) (lf 810743599364210734) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170915) (lf 8265060175009817395246) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 8412724223781565628506) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510795824) (lf 855771900197453846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877015) (lf 981896878013235276) (lf 14563877015) (lf 14563877015)) (node (lf 11585104751532957909034) (lf 9371873829932193398836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008925627905540248) (lf 1022431474689376278) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 1044957170078908510) (lf 1007675) (lf 1007675))) (node (node (lf 8412490009117514285188) (lf 1035951068658057312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 9371909862027747311674) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025179345) (lf 5534689831825006821388) (lf 123710025179345) (lf 123710025179345)) (lf 3359023))) (node (node (node (lf 335897) (lf 3375481) (lf 335897) (lf 335897)) (node (lf 91277957943850287122169870) (lf 8412679162496524402732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 9371981930616901648462) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958059) (lf 7674539170375017906196) (lf 1958059) (lf 1958059))) (node (node (lf 11879456911) (lf 1144009971924451374) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 8412697177994545545262) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 9371972933313251541088) (lf 46734814781461) (lf 46734814781461)) (node (lf 958515) (lf 972865490777735194) (lf 958515) (lf 958515))) (node (node (lf 119859250946194) (lf 981897977390645326) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399665325) (lf 8265123228703135580212) (lf 103916399665325) (lf 103916399665325)) (node (lf 999919527894007962) (lf 124807858618438) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2089201) (lf 972880885416919088) (lf 2089201) (lf 2089201))) (node (node (lf 2751782949) (lf 131950321795184) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 1035930176930496570) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859779) (lf 6789095450437302304780) (lf 1859779) (lf 1859779)) (lf 3522875))) (node (node (node (lf 1646745) (lf 783720902088310828) (lf 1646745) (lf 1646745)) (node (lf 7010555477762724118670) (lf 8486529189186280128556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 1144034160575987796) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941733) (lf 6789194534027151147028) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 1026919680013271092) (lf 12013723795) (lf 12013723795)) (node (lf 12819308711) (lf 1080959576134516782) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748119) (lf 1144046255204139120) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 972868789715271718) (lf 1728691) (lf 1728691))) (node (node (lf 6375530511) (lf 125353251864660) (lf 6375530511) (lf 6375530511)) (node (lf 12819325103) (lf 1035926878395613236) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701903) (lf 1022424879364341808) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 972881985733853246) (lf 3244301) (lf 3244301))) (node (node (lf 15637749925) (lf 783720901215895596) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 112158239785036) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 6789140486433576091660) (lf 57731273252903) (lf 57731273252903)) (lf 3293511)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8855274919476792344620) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1035940072535146572) (lf 1679437) (lf 1679437)) (node (lf 66527500754985) (lf 8191210129628363997196) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552868493) (lf 1026915279751708677) (lf 112711552868493) (lf 112711552868493)) (node (lf 797232803100295312) (lf 9371756733043346669614) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595529) (lf 8486511197877514797142) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194287) (lf 7969849205141493235732) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429642899) (lf 1080966174076698682) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 8486421107193269551156) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882133) (lf 999877189246369806) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 936853186835775550) (lf 17114783959) (lf 17114783959))) (node (node (lf 88253503491431971867082756) (lf 1008926172358901850) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 981886979388637242) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699579599) (lf 1022439175163199568) (lf 140202699579599) (lf 140202699579599)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 130304812884109) (lf 927836089292013612) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 963883578008715342) (lf 130306155323533) (lf 130306155323533)) (node (lf 909411) (lf 972865489972428814) (lf 909411) (lf 909411))) (node (node (lf 7600842263877932630150) (lf 918829990555516974) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 8855364992568851546158) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 9371954915616207143002) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 999887088273571862) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416458905) (lf 1035940071326973957) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559987) (lf 1026919677798547508) (lf 105016045559987) (lf 105016045559987)) (node (lf 123159866572952) (lf 1022413882771505178) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089087) (lf 6789194543922755797030) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 1144037459580928096) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 981886981401952314) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025113761) (lf 6789068428839538032652) (lf 123710025113761) (lf 123710025113761)) (lf 3391797))) (node (node (node (lf 1187975) (lf 3473785) (lf 1187975) (lf 1187975)) (node (lf 105015240155303) (lf 9371909854331165917228) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644899552838074382) (lf 981902372551442516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1071986468854513834) (lf 828750302298963988) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 14026940557) (lf 918833288956182580) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025301) (lf 8412724199592309817390) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 1080987063925211232) (lf 5704818709) (lf 5704818709)) (node (lf 811059) (lf 846773497304055834) (lf 811059) (lf 811059))) (node (node (lf 1812111373) (lf 1080977169192976462) (lf 1812111373) (lf 1812111373)) (node (lf 103916332548268) (lf 981883682867068980) (lf 103916332548268) (lf 103916332548268)) (node (lf 6107603021) (lf 118757994225752) (lf 6107603021) (lf 6107603021)) (node (lf 3162371) (lf 7969876242132420296752) (lf 3162371) (lf 3162371))) (node (node (lf 3288670245) (lf 139646903238776) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1144016568390189114) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280644) (lf 7969687071156861091852) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440961))) (node (node (node (lf 1006739467) (lf 810742494416699399) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 8855473077860397006892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 123153356161108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941677) (lf 7674638249566820237332) (lf 1941677) (lf 1941677))) (node (node (lf 7748434236364146507923) (lf 98964099989509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577405095) (lf 7600896326860307644468) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 1022399588180606988) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131093) (lf 855780696961564720) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805772432) (lf 131950455947348) (lf 10805772432) (lf 10805772432)) (node (lf 139650796044462) (lf 1144013269855305780) (lf 139650796044462) (lf 139650796044462)) (node (lf 6376087639) (lf 1044959919931719728) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 999913479102775376) (lf 3195157) (lf 3195157))) (node (node (lf 1400875) (lf 810742496564248620) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 8855401037858544992332) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 7010555458514021908492) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457359))))) (node (node (node (node (node (lf 286727) (lf 3391829) (lf 286727) (lf 286727)) (node (lf 3959775243) (lf 8855247897879028072492) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 9371927886321861476428) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266394310) (lf 846777894411108364) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403045515) (lf 918828887084204039) (lf 10403045515) (lf 10403045515)) (node (lf 3288719377) (lf 1144008871808794668) (lf 3288719377) (lf 3288719377)) (node (lf 53331750412365) (lf 1144039658134208596) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 7231952420594004721684) (lf 7584211023) (lf 7584211023))) (node (node (lf 83572884127876) (lf 1144013269854748679) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577454247) (lf 8412553066105004310580) (lf 16577454247) (lf 16577454247)) (node (lf 135804653068487) (lf 1022421578413490188) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007269) (lf 1044931881311469616) (lf 2007269) (lf 2007269))) (node (node (lf 123156108083344) (lf 981902375571374166) (lf 123156108083344) (lf 123156108083344)) (node (lf 21475295280) (lf 8855355991966666555450) (lf 21475295280) (lf 21475295280)) (node (lf 6376054863) (lf 1022439173552586808) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 8560262135479863541828) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 7896125292435443646508) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436448837) (lf 963883575726997582) (lf 5436448837) (lf 5436448837)) (node (lf 128108608659657) (lf 6789068429939049660430) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 918828891648401540) (lf 1080958477495304236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080961228892078224) (lf 8043618181331607306286) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353741) (lf 9371972927815693402198) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718383) (lf 8560226080294565445652) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 102263642062906) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 7896134304032744914996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103971162662587912732344344) (lf 1022424877485293588) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 999906880153960516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99517413499043) (lf 1080983766396960858) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 1144016568389894202) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144037465621446862) (lf 5460875833932270125068) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3326247))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 1026915279752036396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697804) (lf 9371927887421373104206) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 109412288176133264657432618) (lf 999902480899489806) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473615) (lf 1008901982968873006) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 95665565368366) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 9371981937213971415130) (lf 14430134467) (lf 14430134467)) (node (lf 132507057660081) (lf 7674728322658879438870) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 745499) (lf 1144026464464650316) (lf 745499) (lf 745499)) (node (lf 103916399583387) (lf 8043744285419708792884) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 124805576917028) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457101795695841518534718) (lf 846777896827027504) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11342766243) (lf 1080989263955099748) (lf 11342766243) (lf 11342766243)) (node (lf 118211393151171) (lf 1008908579166224442) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101206689) (lf 7969660049559096819724) (lf 15101206689) (lf 15101206689)) (lf 3309881))) (node (node (node (lf 1253509) (lf 3359103) (lf 1253509) (lf 1253509)) (node (lf 131403519221903) (lf 981879284820557868) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 117655797940308) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693645) (lf 972865490375082004) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 963869285229969460) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 8486529190285791756334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 9371981942711529554020) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 8191327230915257237530) (lf 2007251) (lf 2007251))) (node (node (lf 1812127759) (lf 1144027564110495822) (lf 1812127759) (lf 1812127759)) (node (lf 516143) (lf 1008905280631341108) (lf 516143) (lf 516143)) (node (lf 794701) (lf 1022431475628900388) (lf 794701) (lf 794701)) (node (lf 3178761) (lf 882808893406216248) (lf 3178761) (lf 3178761))) (node (node (lf 7046897705) (lf 783720898799976492) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 9371873843126332932172) (lf 5973352521) (lf 5973352521)) (node (lf 134705812644005) (lf 103364831576076) (lf 134705812644005) (lf 134705812644005)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 7600896322462261133356) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 1008918474770874444) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 855787292689154060) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 963864887317676076) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 810743596075876398) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 131949449314388) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 8560117993903508357140) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 102263507550266) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270054) (lf 9371783757939645825076) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8191327264458147414166) (lf 1022435872064864268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 936849888300892216) (lf 8523817079) (lf 8523817079))) (node (node (lf 11208532131) (lf 1080981567239487574) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 8043708259921224646714) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 122058407960670) (lf 123710025195727) (lf 123710025195727)) (lf 3490077))) (node (node (node (lf 106501) (lf 3424615) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 8486421102795223040044) (lf 103915460059277) (lf 103915460059277)) (node (lf 7315496973) (lf 113257751412814) (lf 7315496973) (lf 7315496973)) (node (lf 8855486620552901755048) (lf 720660612304289806) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301723147) (lf 1144008872278605868) (lf 5301723147) (lf 5301723147)) (node (lf 3959840787) (lf 837765196256067630) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353681) (lf 1080981566367072342) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 792721505414152214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893333) (lf 112159246417996) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 8486430114392524308532) (lf 1531963) (lf 1531963)) (node (lf 123709622509769) (lf 124805308399638) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496542763149099064) (lf 999913477223727184) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125906229469349) (lf 1144034161180262490) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878448541828) (lf 8486466146488078221370) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338129) (lf 6789041407241773760524) (lf 6510338129) (lf 6510338129)) (lf 3457325))) (node (node (node (lf 204817) (lf 3424627) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 1144008871808499756) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784583) (lf 9371954909019137376334) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941675) (lf 720660612706942996) (lf 1941675) (lf 1941675))) (node (node (lf 5436219409) (lf 1080959577141149742) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741415444) (lf 963865985822670894) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 981902380672499858) (lf 8486529217773582450784) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16174948529) (lf 855771900465889306) (lf 16174948529) (lf 16174948529))) (node (node (lf 120409073868939) (lf 113258758045774) (lf 120409073868939) (lf 120409073868939)) (node (lf 855787295844221082) (lf 8855401024664405458996) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060489244826) (lf 15235252384) (lf 122060489244826) (lf 122060489244826)) (node (lf 17114718399) (lf 882808892869345328) (lf 17114718399) (lf 17114718399))) (node (node (lf 15503581351) (lf 126451891093509) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 1026922977675739194) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843875) (lf 7969669056758351577100) (lf 843875) (lf 843875)) (lf 3440955))) (node (node (node (lf 1384593) (lf 3473791) (lf 1384593) (lf 1384593)) (node (lf 131404458746023) (lf 8855446056262632734764) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967695) (lf 1035947767908483156) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974509) (lf 6789140490831622602772) (lf 1974509) (lf 1974509))) (node (node (lf 12013707411) (lf 981883680853491719) (lf 12013707411) (lf 12013707411)) (node (lf 12819308723) (lf 8855473078959908634670) (lf 12819308723) (lf 12819308723)) (node (lf 103367511432038939215151126) (lf 1080990362460094566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 103365100175396) (lf 2023603) (lf 2023603))) (node (node (lf 6375563279) (lf 119855827861588) (lf 6375563279) (lf 6375563279)) (node (lf 69823216705583) (lf 1026919679140855860) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 1022418282294476848) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 7969930289725995352120) (lf 3293449) (lf 3293449))) (node (node (lf 15637749927) (lf 8412499018511429255212) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 1026932871938080844) (lf 14027399367) (lf 14027399367)) (node (lf 8707908163813707907236) (lf 972865489838211084) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 8264979109117012951084) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 1026932873280389196) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 1044938477039058956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5167751181) (lf 1008900880973791237) (lf 5167751181) (lf 5167751181)) (node (lf 132503030849709) (lf 8412526041208705155118) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573325) (lf 8855419057754612645974) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 972880883537870868) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893331) (lf 981886982408585274) (lf 10268893331) (lf 10268893331)) (node (lf 1107989973884518550) (lf 8043699249423435006004) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798001593970114710) (lf 1022413881966198798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 114361827065936) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528357404707) (lf 1144031962022789206) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161633475) (lf 927843785873408058) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 1022435875957178438) (lf 122610245099727) (lf 122610245099727)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3359083) (lf 1155205) (lf 1155205)) (node (lf 130304812916909) (lf 927836086876094508) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 8412679181188222074958) (lf 112713566560397) (lf 112713566560397)) (node (lf 909421) (lf 855771899660582926) (lf 909421) (lf 909421))) (node (node (lf 113811198697611) (lf 810743593928343559) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170899) (lf 918829989548884014) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 8486511200076538052698) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312604388730732592) (lf 891800697216483350) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 1008918475643289676) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751532957909018) (lf 963869282075836468) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123159866687640) (lf 1022435872735952918) (lf 123159866687640) (lf 123159866687640)) (node (lf 2007229) (lf 846773497975144484) (lf 2007229) (lf 2007229))) (node (node (lf 8412526037914533249156) (lf 123154228772960) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630151028807) (lf 8265123232001670463546) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101321433) (lf 5682263784414951669772) (lf 15101321433) (lf 15101321433)) (lf 3457327))) (node (node (node (lf 598041) (lf 3408249) (lf 598041) (lf 598041)) (node (lf 91277957943849737030778894) (lf 8486466138791496826924) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 1080977168320561230) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859787) (lf 7969687075554907602964) (lf 1859787) (lf 1859787))) (node (node (lf 14026940559) (lf 837768490630152197) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 8855419035764380090414) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385285) (lf 8855473106447699329120) (lf 5973385285) (lf 5973385285)) (node (lf 974947) (lf 999887088542007322) (lf 974947) (lf 974947))) (node (node (lf 119859250946186) (lf 981897977524863054) (lf 119859250946186) (lf 119859250946186)) (node (lf 12685107381) (lf 8412697181293080428596) (lf 12685107381) (lf 12685107381)) (node (lf 6510305365) (lf 124808529707088) (lf 6510305365) (lf 6510305365)) (node (lf 2089185) (lf 999902483181191216) (lf 2089185) (lf 2089185))) (node (node (lf 3288670247) (lf 131950456012912) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 9371981919621785370682) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 7231817308207136849932) (lf 1859747) (lf 1859747)) (lf 3350935))) (node (node (node (lf 1646761) (lf 783720902222528556) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651750) (lf 8855464070661142249516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131406606491791) (lf 1026943867054456916) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906676941) (lf 846773496901402644) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 1035926877187244037) (lf 14161207443) (lf 14161207443)) (node (lf 12819308695) (lf 9372026949020989390894) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881991) (lf 15235022971) (lf 122610110881991) (lf 122610110881991)) (node (lf 1108019663920054450) (lf 999890387479543846) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375858191) (lf 126450682986501) (lf 6375858191) (lf 6375858191)) (node (lf 17114325179) (lf 9371981916323250487348) (lf 17114325179) (lf 17114325179)) (node (lf 6510338127) (lf 1022425978875985968) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 972885284268736580) (lf 3162383) (lf 3162383))) (node (node (lf 12416589993) (lf 9371729710346070769708) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1144026463994544204) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798918) (lf 846766899294666764) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 837764096744439852) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 9371981929517390020684) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642341) (lf 8560262104693537964044) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774698310208405636) (lf 1026915281966759980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961229026328744) (lf 7527109347266800336942) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132506252353743) (lf 8855446079352376918102) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718439) (lf 8191210134026410508308) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 1080966174210916410) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639541) (lf 8855355988668131672116) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769431) (lf 1044959917650018318) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089207) (lf 972881983854805054) (lf 2089207) (lf 2089207))) (node (node (lf 88255274378863047984037892) (lf 1026940570734198874) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1008908577555513402) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9371954918371161194702) (lf 1044959922079203408) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162407))) (node (node (node (lf 122887) (lf 3375473) (lf 122887) (lf 122887)) (node (lf 6936768500368374268044) (lf 9371873825534146887724) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 9371909873022863589454) (lf 130305886822541) (lf 130305886822541)) (node (lf 909387) (lf 999887087736700942) (lf 909387) (lf 909387))) (node (node (lf 927837190414786694) (lf 927837189676056622) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550824099) (lf 9371873826633658515502) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1026940569861783642) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 1044923084547358742) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563942553) (lf 1035940073407561804) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559979) (lf 1035926877187506228) (lf 105016045559979) (lf 105016045559979)) (node (lf 6376087579) (lf 1022424877887946778) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544902529118) (lf 846773498109362214) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10846892702916925472774) (lf 1144037459715145824) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98530627489893313900199942) (lf 9371927876426256826426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321377) (lf 846758103201513484) (lf 15101321377) (lf 15101321377)) (lf 3424565))) (node (node (node (lf 1253511) (lf 3539321) (lf 1253511) (lf 1253511)) (node (lf 97318524477583) (lf 8265123224305089069100) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 1008923970718318676) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 103364831641620) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 927840488210939956) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 8486511175887282241582) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974708232082422267924) (lf 9372026976508780085344) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 855787293628678170) (lf 679987) (lf 679987))) (node (node (lf 221205) (lf 1080977169327194190) (lf 221205) (lf 221205)) (node (lf 1564735) (lf 9371927873127721943092) (lf 1564735) (lf 1564735)) (node (lf 745557) (lf 124809469231198) (lf 745557) (lf 745557)) (node (lf 3416479) (lf 8560181059691454447664) (lf 3416479) (lf 3416479))) (node (node (lf 3825541157) (lf 139647037456504) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 927853679062138956) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280612) (lf 8191048000041778364428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473729))) (node (node (node (lf 9597722763) (lf 837764092583575557) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1035922480349102124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297806) (lf 1144037459110920276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906480301) (lf 7969786154746709934100) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 98964972961844) (lf 1220629) (lf 1220629)) (node (lf 16577405079) (lf 837768492375031860) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 1022401787203895308) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 882802294725836848) (lf 8121131061) (lf 8121131061))) (node (node (lf 123156108083344) (lf 8926462036) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325425) (lf 7600977394952135344186) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451407) (lf 1022424879901212728) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 1044949475376562256) (lf 3277077) (lf 3277077))) (node (node (lf 3154485291) (lf 8043591158634331406380) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 963882478497087564) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777063) (lf 7231916387398939181068) (lf 131407277777063) (lf 131407277777063)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p31152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40e632b86f10aa540de1de85f69fbf1844359454186d640e45bc85410cfa40dc50445419fbe150454d82130e761ba483950398eb2425a7efc54115360d64504836b206e2de434e8fdea06f1cc4342828d1f82428a7efc7590cde0dac5b381811fbe156c5ae4fdf8a822a6c10983751aa219742078f818ace2c8241cc62d0ecb07dc19647618a120c5a2a0d0bd10ce1d943ec854106d20d647e88a088a830da43498731206e150481c8b5d1f021d8441c4f819f02163c84b4839828640dc41c47618f261d84438874490733f7c599475f893211f22a0c3690d261cc481b90c316ba431c39d8b430dd21c1c2ab835116de1d145b381fd041a1734433886b0eb228243b2875f16f20a0c81f8669107e205441c85412149431e327907aa18b102c22050c3920623fc7ca507b85720d427cad0bf06a23e5415f82c120f543063b6805aa17f196c10b82191f2542f6349873121451f1e40e87c6a177181431850b98eca1ea285bc6850e7d42d641d8646a16719cc857c415211541de37a82bf058241dc2aa4f81a0722d7448188ff1f02196c10b82190aa215340a6908d899600b27c0d09720722d7485790b1029a23fc859854d02162d0c3769037211a3c8474f85c509b23e02846c36b06ce2df48468a9aa16742bc47f890320722d7485890b3069a053c84b9037081e0d6459088ff1412029404b87571c3a0dac5be50b38dea0afc83c854ca163153c37a8352a15f425c3ab875916fa2de439886852146219c3b287d906be0e141448375153542b624486b48a83150432350ab84261972854d0750cb9429e10983790d4e0d343778752a14b1ccc81b873b16861b8c372870709822dbc2a18661080e1acc599860f0c222dd43508608a14740dc1b58744a1431cc43a2509f8432053c1a8509d80e201d40bf509b8796060a84cc6910e89425e5b390958aca2d0a849c69b2015423635387528a6f02a40bd45338a6601d429b42a38e4a145a14fc2a300de0a7a81bd08d206e2df42b5908f86ee3e32846d08d16a240dc5be86a50b0e2cca846c56b211e2d74262908d2123194c2a6508da06e2df438e856b2119423e81b8b7d0e3a15ac2c08b330d4a42361bb87528a2b160c5ae450f8a2a1bb4287508b8d361972844c417082600b281bc58916a240dc2b5858316ba1054843c4c50a99421639887150d161d022fec5cf0bf9420e2e986a107961c84306508183de07a42f6507f8ba6175c0e848378eca20dc3235055812e387240cc761103140fe0de905506d20a0c81f507d90ca205283dc41b20ed41e6047814d20ef1064016507588221034016507386ea0d3225bc4b7102941c60148152a0df1bdc1cbc08f072e03ec016506d86b219f4120506b858200b2834c25d0549419e14686b2a0cb412443650638baa175c01650558e621cfc3a2871506d241545ba50618e2e161439f47f9908e1fe282fc36905121a1482ec7311f821d0282dc7d9070941667cc883ea0af19fc8055055839e2a6a829c68520a31cc43a0504f851a1ad2826c5d10e0e19d42f6504b86b2404a824c85b105d411e1018252a08b07fc14282529f473e8c3235043877a17f2820c0db054940fe8198252a07b12fc276503b8ca2192481d473f8e621cfa81dc7070bd940e62af8b42a06f162c599503584060a2412947b7908e1eda819c7b7108e21ba3b6c83d0ed940c615e86f701ee0c42817c38d079d0bb601d81e9031e06da171c2e30dd20bb2816c0df030d027e01b8235013d40ae262854ea05303c407786f6a04f0acc1a650258e4a047a811c2b10621041601c82b1057a04120c1c723030540861f784670969407e01c813900f1407638582e6a037063c0da501985ce0b8c38581f50c61405e026839308160f3280ac04b0412082c0e8501383d607a412050119aaa0f6c6ab447188e20e4c1e6500f84d20d2c0c8821a9f1f3e3c80683d307a211941c68440a01b0fb41f784409f1f11c47c7500b841a1972804c6a1200f102c32e4ff984123fe2775c1d703ba3baa802c04b03da01e2801c0ed020940060a8815306963ffe2a4865c9ffb082433f8507881e1972280c5070a021bda7fdc13d02f93fe635182789fef01341f980789feb08d41534ff38ba61c6c37b4ff184763fa27f7cfe9014219fc1204fed81b205f27f5c3fd0d9218ca7f4c037013d1e5e43187969fcf04f40c247ef90c21fba7f2c4a300f13f8e3e688650f213f861b68fdf816205ea7eec3fd00f13f6e427885b0f9d3f66075810a9f77163c7dd4fd78e620dc47e28fb30e8d3f5635484829fa721a43e544b78ebe21aa258c4b100e212da7c8cf910aa93f4614183849f9f1cc41b7869304061d147d983389f9b0acc17545eb8ba217aa7e5c7250ded3f2620785529f8f19ec207873b0dce154a7e2c73106e205147e1c20106713f0643987e1870a1d8e3b187e09f7f0ae437b4fbd898a165c7ddc4150a993ee626285971f6f10542aa4fb585720d327d9c86b1f6321943e64faf85560cd27d6c2b91f57084c1a64fa9863e0e0a7d3c5ab0eb53e961fc86329f47219441c4fa18a3e1c4c7cfc6ff063e1cb27cec2830d260da41c087411f371f647ccc86910cd3e5e04b8de69f2b154c37a83509f27154c7c8c4cb099a00b20c1c5d30d46073c3064181830201b40c14f8f87260f527c6c71f0ea518b60368073054d18ae31580770c59) (ReplayFast.packedGroup 6 0x1bf42908728a10f163484350b587361772825c51f0e514116101833aa07f07e4319503781aa02fa7fac1ff108911ee329847a9fdf0e341e841138222044c007c00f0ecd3f0e28e87289f5f084c81f47d58e6a1f527cec04722453e3e2e891089f0343547c04869806e3fba432c7311f39218e38c903690c301347c7475d8e621d7242dc5cf22352166398910a90a71cd47d748518b9e214a425c04b21b908160198204908f1cd47e1483d8d124112415c67d2095043601b810c9047036c7fa45fb8b9e17ea19cc735067117762e685dc8bef173c2fb419f8066067a0d0c03303410676019819c873b00d41ce439f806a0e7a04cc02f013104560208114820700c408140b3807e02ca0e0c0430381070e02181c2837f010c0df43a1806a0e820d1c0330345071602181c4878301141e043c3808a0f0a1dfc045077d0f1602283c48e871cc43a145f98b9e17e23d5c8650f551e36432878c900f2194403481f90ca208a3b8c8690ee11fce434882a8fd320f43f447a3907a1e8a3cdc83d0f351f8e41e87f28f871f8c3e147b38fc61eca406c81f10191e4e40f87928f1f207c3c74845908e42d241ac8471089209642d88588f7f216c3df480990b620223f6c85b10491f5e3eb87ec903b1f5c41a48138fae204a402c7d710091fde3eb87f68f7320743dc47a5903a1e923cec81d0f391f9e43187e6801f2184007479f90c21e7a370c8510dc11dc642586e080b71dc402d476f8ede016a3b4c76900b51d9e3b3805a902b160c1b8814b066e1b7c39883390c8a1b6c320874710d6219440a8542a1331cc484c43358e6a0cd219dc73506750cde39a83368e8f1cc43a345438e66150a2efc5cd0bbd17862e685e0a22f013488b5115808e4452835c04720d5438e2e990e2a20b126488244a78ce2129a85ec04d2179219e2cd8866a04b0124812409f81b6027a840c5d1210140be026902ea0db083483650618d224182238c04d08e1406e0f4901aa01f023480750038072400a7f5c1fb1fd5449e0408ff083a3012c0e843d1809a0f421eac04d07a90f3e02683ce879b01341e643d3809a0f4a0dac03b0369029601b80a4814300dc05041938bae064a085c0390215041e01c8106817b011c05e40c1808e0302306c5d30c193f6601c8fd8823f012408f40bf808e02fa05cc047017102ee02380ba814700dc05140a7806e029a084c0390211449601c810c8bdb17442f6460b8ba6182a304c5d30c11181e2e98606836700ec0d941bb807606ea0dbc03b036d06e601d81b8875700f41d543a9807a0ea21d7c03d075d0eb601e83ac876300f41d845ef8ba217ba2f8c5d10be144660239118a1d719cc875507f809641fa3aec3730b12442a007c75d001d448e05c80892243022c32e439587a217541ca86f6a23f196410c82170dee447626384c90059446e34585f8a233035c2319114a22f0e4c1e75115811602ea889c21306ea09ea888c047009609e2887c6690336088a886c04d0a1d442e34787150e8d44262eb8659036e090a883c13f030d441634d840b08fd440e7328e2308a2398a880cde902c6398285cc0190036054a410cf9910411ebe42387af04451f2e85c87caa1ff211c3d744a7806e00f4253844aa1fb348468090fb82ba34ea87cc5b9030943de7648e5b02ba378a87acf9b07053ebe1018fae845308a432e47fd908e1ff2879c36906ca22e2878c57b0e7d43be6f3815d1d9943a60cd90e885930aac16450ed8592209e41388470f8143ae01b803b052e082412150e98e061734334828303fe177c111882510b61eb2417c283105d3f6e7ed86e08f6b21a43da50e78d3a084c1ba827ea1cb0194034829ca1c71a5c30450e19fa61f62417c1ff04a51fee417885b0ff5437e423882690a71a2c2fb476b90a61dac02d50dd84ba074286dc80f0f0b21843c2484d90ca213437050d988a213a44a9477d90c61df286bc3e30a5912be2578078a1ab01240258316909f216c42786e08f7b21943de477790c21dda869c8010ee7218c3b950d186fa0c3a867c04900960c4a866c0e100f11db602d876d10211e664298798a197035c03c50c99f360e020abc14100f105560ab802102a91f5619c87d50a8542f6262839507993e0618b830f01e604cc08f48678d4a10543a986ed0a9920ee2a8854f0ca642f2418d0390aa6197426684cb041e082c016480b85820afc83a47d58faa1f8c40d4205840208140ce47ff90b6202a3e6c81f0ffd1d163f187d48c8f211c41845418506095228ad0cb21922df42a087cd0a2915068648b7d0d0a150458687310c8e0d943a246478c8e19ec590464790de211c41d90c916fa1a143e68b5d0a822c34398865f080a19d433e8b6f1412173410086468e831cc43a086db06691f368648b7d0f9a13145a8871721922df42a08b0d0e62197c33a866f0cf619f45b78b79164228242e6868504020d94146874110ce21bc43488470f5220ec11284250c8d1f368648b7d0a822c34398864d0a9a154c2b581431f0216342c78b5116661c5c34883710e7e21ac43287cd0cfa3f0c50450cb8cde2de2864c7571f0319ec7c08b66a18f1cd40a28338a1871acc1408276a17b1bb43a950a581c612ec851c077054d413e332904ea07f0de4353865d0a92106c20c903f06a5410e2e79042a12f1c54345873ea0e7073c13c506b81aa02ea81fc2bf20d5)) (q (ReplayFast.packedGroup 6 0x1c5c87852cd8c3e1ca2965c1cd005940262e99008a59321b4963c8250e514b163a2887320a14b0e2c6902aa52b19a418f819b25294b06308868320cd4afe2c69154a57b0ac43928310a5234a4439452bb856e40a417552b9a0a24ade320833489a71efc412884f0596134c39652b5a0ce4ace39592b1904a210a957c28d04454ab618f82c8a5570d7c7da50678cca419a954d1f320a14a9e1fc83b0a54b1a141b286dca5470ef4830858510de1ff422b52a1a1c20e0294fc71f24954a761008334a5131a14387861f2512414294dc497218944e6437886d21be20942ef872b032a44e2946d28d10dd41761b5905ca5330acc7e682e50272041a40fc81f1081486e90d886ca52f187c94ac5df25221caa949c61f0bb94a4640f8856a357437c8d5528f8c221772946c8350d654a2e0879022a30719e48c15289a0b21ac2943cfa719ad04660138021023247ea3c0c05700b20c9c3c08102a50b0b1c0ce501787a20f3480b91d2a50703dc07a86f6a50301fc0688fe9014248ac05c927f88161aa4931527d8d4609da93dc0d302f949de93b87668897136c07381028887112c32684428f8f0afc10b83508f031f1c3c05279826e041a0e0c5f503810f162fa81c1078a1fdc3d35007875a0ea433b9006a4ef1e7c0df824b017149d601780cd0ecd13f630084fd07a149ce327865b088d1aee1fe84bb0d861aec32e527187fe18c493885f0833306641cf52718c6619b4318526f8e1617c2936c7f70f15120626d838b073911ee23d84808f731a7c3a942938ede1ee4149526b81c612ea934c0dd0971470e03991c2a4cf002c0df52658c92194c22352638cfe4662930cfd324bf1f641c1525d80ee01bc25c525b81d6041a92cc3df0ed5495e07184b900ee0a9292ac7230d46073c3045253870e1acc377c8350fbd10f633e84358e121cea18ac435087a1972186c3150dde0c328d3c1fb234d494609580e709d20452927c4690179493607c86f6a4970ac437b42e183ea009c81482e12493179c0db52478bd218d2922c5c10a79490e076810685e70bfc17986f6a48318143194305860a1bda91fc5e9075948e691c865ca47b0204050523b811a054a91cc089017548de3c28114a46b0e341d45233857a00b2918c07d016548be2f283aca45b1e940e2522b80fe034405d47419f323f4c3a052298fb61f647d88f990e81489e37986eb06251b7639a86d7108a1f4443787408daf1b5c36e9225a0a23ecc19a522383e206da910d08923a5487e0f981b4801b430402d87890fee045400683bea43b201c42b521b904a1caa90cc7010e061bec5a1456d8e26147c2b684ec8e671ccc3988ccca39b47341c052178db60cd290ac0c71e01484e09c82d7065948460648e30a41f1c8c306520d8316070a905c5d10baa11141f683aca41335846a485f51aa935b66cb8d6d0bea368a903c0d504c63e72902cce10c263352901c06f00da0cb2900c06d017147fe8fe8b7d0e0a324a8fec6fd0dfe2d128fdd11d0a2147e638a908520ca214212ac20304a947de03f80b89fdf0fb47f751f58e2a421489991f3904a21b28f8c18b033947be38391ed875a11028f5c5eb22763fba8f4c03d006e11127f1c36d04063f847f18338a3cf0ecc27851e585723f2a8f1d0ef1cbd478609d9124a3bf1ba41a851dd816236aa8e0c2b92381476e1b5909885830b041a851d981b2029a8ebc0d3017d475635081cd0c19474e350865ca3a3034405351cf82ce38da8e6c7ab0fb5472e08082caa39302c471b51c785720c428cbc667232d47161558336a38701b415251c186ea46fe1098352a37343048dc50dba1b614a28decb6519a2066c53751bb8e1e1d0a8dcc8110a5146de8db8c650a4232ba8dbc51f0a36323a8dac1cf062d434e8698098a36703cc08f51b186ce07fc8bf51af972a121c5c3433b903620643a28871067546b60368106a35706542ef51a98d421c841e58606a34f0ffc31a51a583361c0c2ef51a386e61d0a19dc37121421d0c32086db067546861b986932141467e388884ea33b082413d519b8e161bda8ccc2090cb9465e1cd85e0a32b06c41755193963e121c5984345868a1bda8c8d0890cb944b6385912ca31f1c8437b518d892e102c8a9c6a122a5462e38585eaa31301fc01651878d262bba8c2c51d09dd460e0d885ec9feb1a547fa51818c1e18228bfc0b10d2a09528bec07722f701cc29e5179881616828bbc06f00e605fa837c60f0bd9402e3a7874b20de402a8bac06d097545ce0a28336a2e30acc173516f9e363c8476b916d868205528b5c5c70b823cc28a1c4bf228545a60d886790be1459e33b83aca2cb0d5c39d51638d5219728b0c08d02a1457e106834ca2bb0acc37b515b811203028acc20d204d455e0418fe8a2ab103c2a65153879611e28a8c3910751453e7d98742a29b183c1d98606a2970e341e651498d3e1c6c306860703de18d28a3c0f3204945161ce87d700b5450e28e84eca2833e7423e513f90c61ca489ec7f310a944ee33b83a70bd544e618c82e4a26f021c05c5135828214f2899c6fb0c261caa416c1fb0c651f3620384c3105a20cc83e87cd101a150c22e816709e144c67568ed109d23b52897c087018142d633390b4a25b06c4172512b822a44a63c28766a247021c05d511b892e102c23c510b81c205fa884c3b30bed18be0fc862ea1bb) (ReplayFast.packedGroup 6 0x361403a8073026e06dc69283ad09b2359463b4cd78ba2174c6688613063e2d82668c31f16c5333e127878106b20d6c2e885d30cfa0c6499093271ac233445e18ccf16c61bec30f901119ad4cbe1fa9340a0230aac2e9875519b60d941c187dd0fb61efc7d8933099a319f41ad93210f024c9c6b0824f06b217443098cd120222f02993c5d10ba607ec3188075065945ee2e885d7264d3346309861719a140463aa920506ca4cba631cfd30f75093e2e885d32022093c1fd8c6322f618c29a2c5db1aa53e3e3f4878898c70d6c2e885d72022093c1fd853d00e606dc0a091e10baa0eb49a28d610ba2354c6908d471b32176c9a7424fa68a40443c0835b0ba2175c127807500ee0ff41fa832d036e44946b48d610e4e3532127d3450f02093c2908d5a849f17542e883ad268a19f41ad90111f1e1e04328865918c601a403993570a3e4d646b0872718c2364c6a98d4d200a07dc0f982f71a92352c6a38d5104ee176c1278ac4a6b340449a8c5d10ba64d429abd3451ab54d46364862a98c7356c28f85d30ba218c46b087271a9a318419681331b2531862e885d318c6184c63053458cfa0d6c8088f8f0f0217442e985d70baa4c84883818700ea01cc0988137036e18c41d68d931ad2147c2908c63166e318430993449ad335a46d14d938dd61bc42e985d50a26144423283ce9ad317446c98d691b0a34ac2ed82c7269f137459e50118f020d6c2e885d30bae19f4808932126864c6c883818700ea01cc09b81b70c62195c2e885d5075a11049a793511b2635a46cd8d2b084e176c26e8beea6a31c9c2d98d82a69f367c2d98da2a02323f43c0835b0cfa17442e9821d1aae16bc6af934f262e40446aa804526a218ac365934d0c62352c6a3807303a607ec0f780cf006614ec6a68d4909f6062c69781250ede0c7c3ce819ca6a34d3c2e885d51ac24d5c6a683ad1aae195c2208d53084e0c7c9a853578dd619443798141065a14ec0f681f709f60c5c9aac6d126a71d443ad53518ba2174c58e861316354d3e6ab86570ba2175c03a807707fe0fdc19681b71ac211046a98d4d1a8e176c213831f163523f647e8d5aa69b17442eb81f5036d4d062e885d507593e3e032806f01ba038c7c753178ba6175427b83d0a19f3ec419a509583de0c3a3c0d31706b20d6c33e93410eaa060484a86ad0ace156c2b290cf00e64d2c8018d2102c6340411d8d990f014d2e32b86f10aa634ec9a3c1451779433e14d806f0ca2195c37886590ba207ec0f98d610da2090c6a390cf0aa632fc60285db0876354a867c081014210ec86750958ba2175c0db81810ba6175484a832d00ea18c46b083ad219f17446a393471aa542560c0909492031bac37990ce91fb16cc6ab47818cae1bc432c85d3043a23f45ba8b0d16fa240438a868b06ca41446a38d4d10d621c4439855b03be3ec43c687930ec62d741c290390a9a0a040a1856b04863f3c19b8093055e05ec0bc81650f02031c0918292a12b42542e885d7036e195c3788d99021603b42a993498aca156c63953418cfa4c5c1ac835b0ba2175c9a0932126864c6c0c38073026e06dc2b285d30ba218ac6478c851686322c3089344a68f15942ed8c84a68b35ac69682c71b114d0e0328067030d4d063ad86570de2174499f855b26864d143088bcf268232fa9a2c6570de22f649a08cc8a687195c37885d3198a2f549a0c54d0ea20d8c6a8533f8ba617443158d60a67b0fd41d6533b8272449299cc86b1f620cda99bc10901d60c4a99ac5d10baa4cce1fb83ac9acb35942ed8d7ea5e734040b081631a764bcc6905321a64204f40328186a66347140af82caa65f195c37885d10ba62f045b08ccf210a21ac7d891c5028605242a98cb4a65b050403c81f703e6090a995c5890b1630d2994c71520b94c9e0f981b6a64b21b48424d999a9a351c1638d209a7336646d084e91a714c867f3931b80de037c06c8f8ea62f0d641ad8b67178e4c6c66e93170ad64c82991c14523894c862e98cd90cae1bc43aa8ce10e2a0d94345874710d63ec48e281430292154c65d5317a63633741ac8bc706b62d9c2e98cd90cae1bc498b875519c242142a6886b19763ec498fc14923894c7603f80a0a637174c2e886ad0c56336466986110302358298cc1551a894c5e1af836106ca2b8c67086a71f194c5607184b8a6271c1c39d50e1a1c20e12988c6850e1e41428c1c70b230542ee1f990baa1b7436c08a476d8eda149a987c6490c9e09ea986c3dd0716136c1e185290fc62042985c6790bd513fe09a84ff07e214e285dc1ef21754c261c683aca60f1fa44085305882a11fa285c5050a161bda182d02506094c0e0c781b2a603036c7f452ff83d607e4305456d898615b297ec2b90e460c4297dc2bf042e0d3297cc5f103ea17aa97bc677074a17c297ac67f048d4bce09d9002a5271bec94952f181b6038c22252ef9c7e3af40b98f20a5db1b1c360865ca11b196c10b908d0a994bae2998f30a5d3103c2a850778dea41da973c65b042e08647c852e581be441a8edc58b23b54b8e2c5873ea5c3102c24c9152837707cc0dd52df90aa3e641b591baa5bb184c89c48638b9e218a96dcfe9088d4b66098811ea213442423c52d78b321d4a96ad0631f7d44fe34385cf0c2e44fa969c6a51f1941de2aa841b20ed4b46262850ca59f0f2c390850ca1e3))) (q (q (ReplayFast.packedGroup 6 0x13a408a87870efa1f9c9c482c305b239dc225938ba47e3d3a9c4c05903a6009c0db85d90bd23d3c1c5839f09b64e1699d8e76a6170fcc1e84117857a074c0138d73022e4c2c98b86f6a6af11d405d530b9eb2076c79f82f51e9a03d476290cd81f605a476e42d183664c2c0db411785a2045a185c14121990b466b982e11cee00a416182d10656132407d923f1dba3d3c1858f55219b0ffc29c430b81ea3b1402a80e50052112c3bd8785022a49442738f5102ce3d5c1f993371c81045e08b82ff827a3bea08bc1d3065903d60e98d7301ea3d1c17d82ff1e7e076c0ea8f59270a3cda07ac0f51ae607640ef81e71e7e3cdc7ac830b022d124e00d801307ea4332240c41d05c703640504117a6ae4a0a07ac1d301d61204171802701ea0b9c38581b5043a00a49c58f59247e3d3c7a382c31cee045c77d81d91e7e42ec7a881d32712006c00980790c6a434c06980e10d5a37ec7208f5308a2124a240d38b1eb212040e98d7305f61c8c79f938503aa3cda240c4811eb24e2e0ed81e71e7e0bec7a34481858603ac73b805900aa074c07280211ae64e2c941870b090218c29c6c0bb1c814e2e07580f50dc60bfc173538980b201540728021090301c41f983fd07fe0fe47a88f531eaa3d3c26d81030efe1fa42409387883a10a40508dfaa70b03dc013928305a249228cdc2b123354e0e1c683ed07514e0638e859d26b94dfe1ed83bea6fb4a0c08f537ba50239029bcc07f01a202829bbc0eb023d0bbe17c82ef0ded4dd60fd832ca4b3011492c53738026006c03c53718022006403c536fa052041a168c2db05a21bda9b6c06d00e214f28a2c045071645129b5c62d0412470a981c1fb0c61020e04180850cb948fe1fc923e83d307a49815369871617d41e0536780fa10a404c5365826a46ca9b1c0d11fd1434e01b80d900f1124e1f080c9085201f48698492a6c3118c237865ca6bf0f641c583bf073a1f9c3f8535d8d4a1d4a429c36110a51d061b282010e8110f61ad843ca6b70e441d7535984b6099c32e524187ae01c43f28481083a0282113c07300ea4902110c2210c76089a923c3f9248d4d5e2f382ec8f2f062c02187690ede1e5c3d2819d050606fa9a7c04307be17d43b781c38f4a070a9a6c07100de0eb401581b6a697140c07b811ea68711cc88a533788ea0f32998c1fb03e617b2996c47522454c963f190c1000a0efa990c4b9096619c4224531b8112096c05e4fdd81c63f7298cc2dd26754c5e3848707036d4a26120824701b6028292dc08720c548663578d56a427360469751f78c2e320260ec6111839467606891f6a02300ec01b82469fb717442eb92229b3304ec29e4d87820e0b9a6c1cd8305cd36163938d609b070c446c0c12f24b5067e33e86e5033e1cea6b7c137030d359609c92429a8700840834c6198c2319a672c2f52339333e00c805d0141314e03f80bc850f48ac13c424f87e24c5a0cfc6510cae19642e885d30baa19f41ad824f050e333c0cf81410eb216dc2e093270a7e480c196806100d207dc0f6932d18a60f3c23f83ad00fe11040504c539abe195c32884791aaa35846a58d570d5e174c6a4844f0bea314a0cfcccf050e093c1ac835b0dd6195c37885d30baa067c29f83d1079e164c288854d19c914fe03a80770659067e1ad8287199e093c3ac83590dd61bc429f819f0a261634672cfd917530554690873382be34ea0cfd3271ab645ec2e885d5043a351c6b08d5503c21ccc6a485f5031633940e184e90f4234bc3cb8133033e0cb42ed8077075a354a399d3271ac20bec0f68d2f242613a469084d90e6514fe6678d5b06b21bac32b86f10a9a14340aa86f10cae15346aa8d5f1a76139429f8145175133962e885d3194a32ac30f8ca899a319849444ccf850e0d6c33e813d199e05f2399cc6119a10a1e12782870b8a1cca667c06526351cce6678287049e0d641ad86570de21d643ab85bf0a9a2dbc3998d2b02be05546a147338ba61744315873316de34b40af931896df04dc89247338b96174c3938cd116de4864399855f19891cce399861119922de45ec8cf509820aac1b28715109e4c925b7c7330b9617442e98bcf19ca2dbc65f8ced0556052438284c106ca1c547ed833699a317442e98c8f190b32143088c8a999f0a1c12786570ba2174c33e87590b7e171c2e2862b1b0636146c48ccf19a235fc22084d719af2fd45f8861317dd33466c18d851b0e1bac32886570de217442ea83af075a40342238d8108f2143411a844f09ca35bc3578c3a999f17442ea841d084e0ebc6bf42879a9a333c143824f06b617442e98d210eb2058c680823b046a36646a58cd116ea2dbc3088b7899a317442e987271ab617046ab86af16da184c5b94ccf850e093c1ac835b0eb21e04667872723c2356a667cd3b0ba2174c9a5814917aa2f3c3088bd88f0303b408542879ac2093c2e885d30eb218aa127c6570ba2174c33e824f19ae06046b082870c620ffc1fe83f91ab6355c6a98441084e135c5f6428799ae0d6c66781811ac21bac379807303de4cdc1ad8781049e333c66b81811ac24d346a381ef1a92062c02181f91a9635340ef80330ba617443158cd1043a34846cc8129250a1e543cb837f0f3e1b243aa81bf1aae2da414391f907b61da266bcccf049e1e041ad85d10bae175433e8cd71a9a4d0c98d9107030e) (ReplayFast.packedGroup 6 0x15c73b803100aa006c00987890f16430440980c300f206647ab84e71df604f47a3872709b214a20ccc3cd08ca4cdc7a980c91c8104fe77d813f1eae16e40c0413f83323d4408b8ec5008201647ac81031ea60fa409f80571cee00c402a8d7309d6113c11683f71e9e0e2c1df87ef05ff1d9c93a82e181924dec6fd422d8036004c03c80d302ea39020ccc1171d8a04fc00d801307e201e40698e41033205d47ab419987e204fc27b85b90a69045e1168e7680af39dc0918ec501e63b7402b815d1bf5040e1fd819880af39dc0918ec502523d1c0958f551df6015c09080591eb2008400d80d921a60fc41fb83fb1ea23d3c7a9838b05b6120408187f10fce13741ce4103a6d20bec79f40ab8d8618d202cce7700b23bec124801b015613647aa40ab87fe4dd202ccefb1cee016408b8ec50156040c124c1631bf508fe11f864f0491040e0918f3700aa0394010801b21a603647f4813f027a21a410e8f551e8e0b1c081877b0efe1e143cd91f11e7e405430292511ea1045e00d80f31dba057477d8dfb0262434a02cc07107ae0fcc1fe83ff07f23d447a98f551e9e04ac02c81171d8901661ff8f5507f23d3c1f98f5107160ff47a983d700e2008427480590fde4dfc16dc44d08a24e3208bc03100aa00846b980f31dba05746fd92810142390420e8116815739dc0558ec5045b03cc0af8edc822f03248a240f59c824d5c7ab40ab81ea3d441f981171e9e02ac1f183e11eaa3d4c77d8199827e03849b940ab81ea3d4408b8f4f07e639dc09180410062015400d80270156066403680c30ed61dd41708efb21a603840698dfb1ea639049b3821d036606d415b901c8333004c3f48ff6815703d47a881171e9e0fcc73b80271eaa02ac2ec819903660b6c2f185d909b60fcc0918041006201540728021005235cc17f83a10fca1f9c3c28769064208b4050901709c20452190cdfb048a033406282091ea6493c72042ff80421074050842d1bf50b6e26d8123008200c402a801b0186016c3eb83a11df601b486980e11bf610a47a941998156179c73b80f51ea2045c7a78123008200c402a801305860adc22582e70efe0b6c86040ab81ea3d4408b8f4f07e639dc0918041021e00c402a80e5004e06dc16182b708961dec3bf87850f3e430406182ff20320b9c2f986050dce3cfc07e8115038a139c05581991ead0bfe00982db81860bfc7fb40f581ea0f6408b8f4e81eb39dc09180410062015407a8f5507fe045c7a7838b0642016c3eb82db0bb213741cf42db804e0b6c0db43218036004c06187e900f10b861ff804100aa03940a093730616030c270912a85b70adc73b80f51eaa045c7a7838b07fe048c0728d7305b640642f982dd09c213ac29985b71ead0b7608a926d07850b6e15b83ff0042006c009802706160b6c318911d231d045e014923e81eb009c014938b24a21e1c3be81230c06112c2ec82c3036d0166091804100aa00841fe83f91ea63d3c93a92411bf5015601381d300b203d476281171e8e077c0f38f371eb20c841f983ff07f23d447aa8f4f00aa39dc16e82c3036e1764301405581ea3b1408b8f4703ce3d6419083f31ea20ffc7aa84e907f23d3c1c5807103be3cdc0ec8f3f00b2015407280211ae60b8418381151e9a1e240b987e31c820efc22680ba8643045c7a381e71eb2077c79b81d91e7e03d47628d73064203b41708edd060e05a47a64321822e3d1c0f38f5903be3cdc0ec8f3f03a6009c0148d731cee48fc7a79307036e49242ec832103a20af47c793850dee1c9495d5385822e3d1c0ec8f3f01ea3b146b986ed01f640c476e826d261b059c7204f8f822e3d1c01382bd03ce3d6407a8ec500b2008400d8013005235cc7aa86031ea24c2c88e87250a021442301c4db071649447c7839e864300a408b8f4703be3cdc0f38f59247e3d3c73b81d91e7e03d476280550be618147a886031eaa0b7427483212619180e98392bb022e3d1c0f38f5903be3cdc01381d3036e178c92481b303b23cfc010801b002635cc88e8603048a3bec9bac13f21a54c1e01481171e8e077c79b81e71eb248fc7a78e7703b23cfc07a8ec500b2015407282c3056e40642f986051ea20e2c16e8f55257613841e187f10efa137408152bb8a721fa609f8efa8c07405430182bd0ded17fe2ff81d10d3a18ca3c1c5e90c610b761c5805900aa0b7422584db0bb21dfc3f4839e85bb13a402c80550896136c3bd877f0f061fbc3f4881305ba149a866c0211fd11796983852683334cb472041179ae6045c79b81d51e7e0bf415e8021004e004c00d802903c23d640cc86052616447437b8707217506667a881171e6e075479f82fd03c23d6415e80f51d8a016402a81d301ca008400d8013004e00a46b9819902820ffc18584e1223a045437b8789245e1f8c7a7838b078617cc318919b26e906667a881991ea90b7602c81d307160efc1e1839d0be6121c31883fd1ea5066607280f51d8a015427481150f0e1f9c3be81171e6e075479f82f51e9a0bf40f08f59057a0b742f28f4f07164e1402c80550896136c0cc45e581ea3b140148d7307f20eb42f290cd0ded0b7608b8f3703aa3cfc17e81e11eb203d47628055005235cc16192bb0e160b7473b844b1e9e4e261fc83ac822f03d4762805501ca00a408b872305fa1c9479f81db1eb20c2c7aa930b1ea2)) (q (ReplayFast.packedGroup 6 0x4d8a91bc137248548be06a931aa3170fb49844c5381a2314a3dcc71b0f7145a63859168a2970fb48a5502f87da40ba80dc03b2035459e144901c856f0ddc7da42b5856e0ad2890c6ff255918de31b8c7b0cc231dc3328a4509fa0d645cf83630c6e31ec3328a45087a2cec3308c77224231fc63e86ff063e13f41ac8b9f05561c1c2e8866317da197c31d83350f9e3f4c3df87d9255a0e040ca8281051217c456186a7041244fe93184370485448631b90db8e7a1d6a80ec3612542214a80bc2e91fef360418946378c6e18e63aa8c7e8c6f18dc5cf83650c722cec1558ff7202d3e4e9c186068c7310f431c46378c72083431b835918fa4aac387905110e61d8c21e8fa9167518e631b8a450eaa31f463f870f0c722b0c141905c8c731a74522875518fe31f4387866918ee17443358bed0c6e197c31d897312e218e4635840f0cba084c1088215173e0d94828886b1f620ce40a18f928c7329143aa8c7f18fa1c3c3348c770ba219ac5f686370c7640645cf82130ed230ac2bf92e310d641f40a3863b0c6e1c3c80c8b9f0ba21c1c31c8543097a130c8f28c5ea0330d940a492c50671405e31b863b24491a56058869506e6162c3a3886f0f6e1ff412b864508b940561ff853c8ec3060c0e787609fef1c3c63e415783ee055a7eec1f104660a9a7a8c1391ea10f862d983e09f1f0ea408183ac9eaf03740534f538cf61cea3c1c3f90f053d4698c936e81d313a407481149e7f01fc9158edd8d5202e20d1c7210c15003602284e900030034992800103453b1603b807105493a7e02081270ed539060d9918b0369387603b8071053a1a7415347f181aa02f498d91208013002405947e980964b2a3f2c6a908f917a62f481b68fc716c422984908faf19cc368479b81b60b623cac0d5226d1e1e32a865b09051dfe135865c8efb192432a82408ef707e47ee4775811e023432e42b5856a00b23b4c69b081619c432e46c38556214c63182ca8c0b3e44301c14d00590f861f084d7084e17962f2839c8bcf03547ce45e38baa174c37886eb0a1a17661f783ce8903120461f8581193512062c3857d188d09f624083a884eb09f432a82748a572ac40c18bd68a531b9c39d44fd8cea4c4a27bd0270e12124e327873a890349cc803444f8aa2154c26285a6845b08b4220444b8e4a144a1f5c1a903250f5e8b3844686430c840bd43c58cc24a3a1d0c4c50b321532190c79310e10bfe083924301e2154a170c0250052132c0a8855285b7036416cc0811fd10b1e70e81631d3d092638c851d227d08b633f8fe9088506860cd8f36822f40949a586f681eb4304408852a800b001476280eb022d015e91687f480ab02ec05c844d04960f12002c00500e601dc02b84e100aa049c07a405580ae001403b84e100e6015407ac5391ea9016607d924c80ab015c2708041000a01dc02a802909d2139c7a88f57079a016422684651ea60f9c07a8edd01da39dc018876b100603b473b8005045a3bea07ac05709ce3d5c2748f510052001403b84e1266e4c3202bc0571df6171c8bb800480af3d4c02b81271eaa001403b8073024639dc0928f470a723bec0768edd01e2043c03780210e4a03d47f385b90a2d040e33b85ec80af040c73b80ed1dba015c002806f0042059c9c6405785c200a40818e7701de03c402b844d01da3b74020800500de0154072802101ea3d4499281a2820700c4020800500aa00a4124879b05c2040c8608f4f07d23d640f781f503f63cfc79b8f4703160b1c0d085d9271109263c480e5022908b6124806f247a45dc20e85ab0921068e3c4811483330c540504103806a0f848604005800a3bea02bc3d707d20f6c7ac8f511ae60f841f38f4f03323d52002c057026e00140819372833348bc27e86f6820703b476e80eb1d8a034c986400580e2015c09b8187000a17147aa400580e2015c0758ec501da3b7401080051ea203d60b5816701e9001602b80eb1d8a049c0818f5301ca13a40d18005246e03ac762812707ae06620d1c05702063d4c16d8f4f07f23d640758ec509d2049c1eb8071008201540728021045a203c3ca92751bf63fa410e8b6f0b660b0c29587271e8e0b6479b82dd0c26068a16dc0eb1d8a13a41eb807100420e2c17f87ef05b60efa17fc03501d63b140938199808201546b982fe8207015c09b80eb1d8a010402a801b0026040c07084931eaa01e47a7812707ae0fbc01a8f5109d20e2c11687e50ece135c0cc422d80ae03ac76280e5246d0666010839d083a028404a8dfa80af045c02b413f8b7a05fa02cc19907de3d4c06680c91bf6390423a922a80af3b1402080591eb204fc7aa83eb00ae39dc018805501ca08b47a884e91df60c84061912a864305f403a8320845b3b14010822d00e20fbc1f68f531e9e4e1c170813f1eaa39dc26d804100b23d641f580570062015401390c10ed21dfc3f3844b07420b0c2ec85db036e3cda170cd73019a0b82116cefb045a1384762832180b23d6409f8f5507d6015c73b80e5003613640b18dfb21a604f47a3872721b508b6762804100b23d6409f8f5507d6015c73b803100aa008401483cd089a08b4227876b10060c847ab84651ea63bec0b185b31bf612042484321827e3d5402b80e50641113e116813f1eaa015c072802903323d5c190c4e7022908b6014804100b23d6409f8f5507d6) (ReplayFast.packedGroup 6 0x49429e1d13d16ee2a0467393c18c3e49429dfcf1106fe3c0a874ccb1194e2d4c52e8ad10c3e43a2984d3090a994ef630b8ce6a777023c0408446a77301c48514c078ad2157c603521da43a1ca29dbd3b5274e47fc9c78c9b8abe326a9dac55f19994ece07182a6a16342c432d8550a763057c9d6828d1ce93e2e26c8e509d573aac26c8f8aa75b157c53453ab8a3a2d4a9d4c28913ed4e9e2af8cc6a71f1a0c30b851d27221ca49c78a3e844f089c27e53a5a47e448c06b9264a0d709dc835827ea7430afc9498352844f0d641ab86750e0e0d7c15c82270426470405d90252626189c37687231f7615348aa8653207601c403b93a3222a0a9c0e58278a04b19d438385d1252642e49d193ad0e4a1c8c81292f927520c34079811f02a618b40438274a5f31974047815301e609dc41c830ca04b07240f48e1d8c6617b205dd1c104260ae41ac83570eae19d438385d10b7640942c7858d0c4e053c0a685490e46197497c80711c3a4e8c05d81cb04e94be633a870725f200ac0e5903b24ca48fc9808274a5f34ea49d8830d023e01b431680bb04e9409633a87070ba24a4c85c938d27464eb439285a90d5219742099006844f0ae41ac83570cea1c1c1af93a1044e4c4c9d28347029a189c376872322aa40ec03a80770a7e409418681e9273140ee1d48abfa5f218cc2f546278cea1c1c2e886f7098a152c7c0865d03d240ec84a93190c4e17fa113c75715e64ebc1af93a106b20ae41ab86750e0e17441138353252642e49c693ad0e4a1c8c9d58abf274e19749d4830d01e6047c03981b31f4a40ea9d6c6750e0e4e3401e93a30ba21bdc02c83970722197426793ad061e4ec60f485ff20754eb6383867527464cc40d9832d2076046c2ff8316844f2bcc9d786550cb6085c10c8227271a1c943918fef157e11e43c384a101712bce1b38af6957f0d9c5798ad127222afa9d1d38d00ee0fe49d14227842e4e3401e82190caa4ebc15c85d106be1bdc86a911f072200b49419031062e14fc901933103d20ea403c8f9d1fd217b411392730f0e12049d653af86ce2be29d6c36722d6147456853a185720d641ab87570cea1c1c2e885bb2742163c9d283470a8e152437b865d0e461aaa9d2c2b906a6196c10b82190aa64e3437684cd099600f486a802ca7430ae433a87070ba24e841a9929321724e349d287250e4616a49d3865d27524eac18680f3023e054c03a8025010249941d453aba10207429d4c6750e0e14fc998882d036640ea9d3c03d0816104c84483a901e601dc29f81d106194e9601e90b925261bdc02c83970722054c32e84cf0102140c93283110a7e45429d0c2b90ba2195432d821704324e349d087250e4616a47f7847d017201c40378633274706cc2f653a1807a1bdc86a911d072216a401690310a7e480c7f4827ca73f3ed432a8f8ca27b1c4434186170bf244f4395539d8cca08923e6c68d077a1f342fe539ba1024e662f68fa50be14e5e33c82310bda17c41fc903ea12b17b42f883f91f4a20b484a5395a5621ca29c9c0d5054d4e4637e8248a71f4ac4833538d8be24be40d9538b85724704262814f09963e040e5802ca70f1c3c38b8c66a70b0dac2c18742a20b102c3389105247e111a9bfc36b0b0642829bdd2931b0d4a6604080a4a43f419c41b883e8853187c33090df21fe20d4918822508521ada8d5c61f0df619849469311050221bc8d582409b0f0acc6c34fcd8e124bec1599159069e361e6c380ed1f9a487c1734d8785664a640da807303e6361a9bbc1fb07e618d20d3c2b1034e4cda9bac1cf25460c5c187802926d304cc08f5367839e1c8c92a830f0c1e0c6439553638426409a9abc28925194d3e89780c101120d4299bc2110396064a238d25503060fcc85e84710aa54c965fa809714994c6e20d802ca63307340c95313899610642a6530d881e415a984c6f10cb93f962548fe4a60f083412047c7a5261f1a97ac61f2437486c98852cb8a7e4b160fd8634a51b1a1433093110c3e4a32631c19b24e2318c89052bb8cc24aec3e59270a57f0a0c0ff910ea577066c10092aea5671a8c92a81cf0c1e430a956c20d1f691f5610486730cb91b662c1814b21421d0c320863f0db21f52951c18324aa4a761f983cc9fbf0a247ef50938ce6105484943218d26162c05883210e8d4a5626292bea44719fc97a922304894a4e011802702a54a3e34982891f824282942c6670cd2289293ad2b30d6537de04b8df68efb47cc98844af8c0e182c176877c895b12b4257527185564a728fbc61f23ed044e0208112a443174c910400180820002006c3dd001917961f185e4a28b0f648a2526d83b64d3a846c219211949463819294a3df19ec8f747cd8b021f321cac04d07291f8e1f387e28233019c08c524f8d224a8a8f5c1fb24e11b5e33b91ea8c7b18f436b520b8cf6482a074c12701d149361f29368a33717448cd45ff83de17fa924c5bf03010b8620c82e08383076c0e0524783be4a128b5c5bb22d544ce38891329fbb036c7ee478383ea1e0a2f4c1f50bd113de1ab84f6a48707d4924412f825e4dda920c1f5248d47c60ea91f0a463198494948638d1a218a8eac72323a948560629230a423032490a4f3f819e484242dc71510b5214638a8850909707ac425482b841a20aa086c1370219208e0fb882281a3034479f523f80fe)))) (q (q (q (ReplayFast.packedGroup 6 0xa949a680e308850e3e330861f2462207c35942fda0da065410683590cfa1cec374835109fa47fc3c0838f0cc20bf41448af9153a187c080831f0bbe209c16742fd86b213f4106867d0e761ba41a88781071e0914040906d0dce1b8c0cf82fd013a2d7c20791551f764c342dd86ab045a462c92084ae96bf0bb49498153036e03cc0f9831285fb02849a6920301b23bfc1cd8f5f05f90e3e5b88aed02020a2473b4227871e19720ddc0db014d02ee05d822703762d7c7d6829e9ecf4dec1a84edb9d06137426c8f6726663da2675c67b25352d7e5af81bb19d53a861c0876310bd35fe660855d183133ae6bf87091b0e3d4c0158027075e37e46758e718ad2308a675c28d19d63d3c08384d702763d526fcc569146935fe3c08ceb1f5a277a675c0051cee137426c8f4f1eaa16dc2e083f707620eb433d93bb2626054a5afc1bb16be0acc384849389260d420ddc357037633ac1a0879b0c5a44946bf910099d7470414f41bb96be0d043c08df91d422dec6758cf50202066c18f8e7103763a12750c28d1db537e653d8a8514162a1c30f8101063e3a849658e8496bf47fc8388b5f16f633ac67a810103360c7c6fc82ce96bf41c41468b5f021a480c99d8ffb1df141c653d8a8514162a1c330861f063e0e0c8e087df13be27dc41a86890d6540ee42b87bd059502ee05d84fc9fff040472f4fad86ea3eb27e6c02520e102ee1ab80ba9db73bf491b8f6e900b100432e462780b6201424840bb844e0ae476d8b5f06820d1c3c080bb053e35fc8129101029e4c0205dcedb16be1e041a38341057219d43838f6f13be49f481280bb0c4e053c98986ed22aa029481d91011f1701c47b8c07502f93dbe73c8efd09b217147ad4b5fa3820a7c4ef855f16be15a47af840f25d2154c2df84cd02163be27afcc25063e2c8a77cce5b02be3b225afcb5f063e333276dc6750e0e3b6c1a087811df2480c7fd82d922013c2e73c84d91eb53be63c08e8509b23dac2e28f0a9db7470414f89df021a480c99d93311ff60cb40a08e5b02be136476a4eab8e2614743964e7b859637e61c18d258f7a1f6a086cedb02c2057c6fc8ef9021a39d24efd3c527522a1217ec56916462ae408082891ce9089e3ab82fd06be4ab417e822706be3eb44ef4af38c3e4ef21e4c04d079200b24efc35f25f63f340dc829f1f162bcc1b389f715da0a340d041ed83da07424ecc0dd05b11fce80d827704fe1d860f8939289ff198430892c1103e469217ec2270e6e1d5c39c835706b21d8475582fd196633d45438ced13be27749d7856904264704612814f029a103c831865d0d021aa43518c5b19e60ef438c8611258217dc3f9883e85fb3aac1af8e7b042647040a7814d09fe480c41c82fd26263c1c02581ed03960cb4033802c85fb4704109858f0a8e448c13a827b05fa19447df44ff86be3aac73d91c10f0205340a784ff16f6276c4ec8cb1063e040483187130a3a3a2c692925089ff0d7c73d91c1029a053c10982b923fe3d7c2db936509fe4c4c188830d0e1a06f402581cb278600b418f89049ebf39ec1af8f5f0c5a047c188830d0dd607241308fff1b093d7e1af927d0c563d7c28e93bf0b8e3dbc18f837f16e2187c7b24f6f9e923dc43578f6e9ebf329c5a98a5d0c3e0c7c1468f4a9cf739ec5794eab8b1a13142a6865723c91d863ab93b50eae0d5c8ff83590e721cdc1af87610632480c99d88391ff63aac10991c124fa4e9c3889251278606f4783c27704ea1aa48914eab95e63e2c1b389f7051a040472d4e7b9f1643a4389836713ee4f045764e458caa196432d91408ec30ae41af87610b6e17042e28e45238213fc73d8725062213d408e91e502a602049794e7b8c5647fc1af93b926ca4e9c1868711037a494489e861706fe3c1a722c2b923fe0d7c5798f8b063e39143928311061e13d40de91e5227a174c9d34e458a320ae48ff90e90e261cb442e86471c8a0d4c9b292fd279e0c32722c6550cb2196c69293a7276e1a0c30b91089a4b1c8c97e9031193704d408f4761857247fc1af876119361c94188830f1fb204740de8d25042647040e781c902a618ac0438d85274e09ec38886510d52142c9288617227a3aac18f837f166a391422a8f5e9b0b35fc15380e30b91349615c835f0e4a0c3c0de8311023a3f6414f8af31f160c7c9e38d851cf6462c692850d02a64eec9ad4f8b86ce2a7273dd13d274e174c8f284c7267a36169d684d909ae0a3473d4d25a7623e2a64dc35f2796084c8e093cd193635fc93e93a71a4a18ac30b831f06fe4eac7b24d7f8c5a35a606f817c9a4b47fc93e93a70c564edc30b913d0d5236240de92f899370d7c2e48c9b0c5a038c15381c923660c323b0c2b923fe0d7c2df85bb27a2084c8e093a10f0206e49e9872506220c3c3b0850302360474182862b02a617549dd83af1ad2361469284db1afd4f4e8e0821305720d7c2d493cd0d52326c31691b306224bf4186870d0dd606f49e1865d063e102c5af855d16454f461af829f27962bcc9df872506220c3c7ec85030236047418293ad09b20a34691527d839e49f29dcc62d277214e29dbd3b70e224e9a27fc18309fe4bf29e7c1bd27854f362af8cca99374efc28e8c9aa79743a428e93c7063e4f262af8b5ea78f0a7c7a493ad278b0a341418af6a36b1c8c8da525196f62a146758cf10c26) (ReplayFast.packedGroup 6 0x29ec35b85ed01fe183c18c8ea10e511ade3ab89f701760b7c1be8f6e87471d5c00286d7087a02ec35b873907451e3e3f0884887471ab438486b70f1e0e8c1588c071bf20b843328201275600ec0ca81ab044643fc3d987df109220a46b886b30d061fcc391818315e61a1c8cd804d01ee15a45f392211aff08540164d718c1e185c92a87f2905315a455c836107091e3e384878f1f8637e44148d710ad230626b8c2b10dfa385c0ca82e91b022bcc3f986830e224b041c7884309ae4b1a579c723039e0c4a414cfc30d5a1bf418c90ed0fe61a0c38892b48fe715a460f47ab86324f2a3c7c569146a2ae460c820106c21a2430f93cf20ce058442087ab27391ade15887090d5a1cec27e86490c9e2bcc17281951ae23f0c3f9835f0e76197c32684fd0dfa1e3c1008829044630646bf87a90f663f4c42483390d6e050c24485510b1e31426b8c73b0cbe13f439a86ad0dfa0a7c3c782011ae2088c3d487b31092385c5768c190d121ad421088369c2f187c4144af389fa1c24356831906522bcc7e190ed0d5a18ac3c78f59054e038c06d8f7f1c2e10ac60c8f4f183d43b692a937703053d3e96092b122652bce39d864909fa1ab414f8af31eb24a9c8d38f4f09ae3d52579c60f0c3e2bcc57687230c120d8417a8f4c9f87183c92a8af28daf1d5c36b4e77a7764e9a458c60f0c2e495454046d7851a0ac435687090dfa10f44ef88b1115e1e3c39c93ad0ad228d4207929514ba12fc389851d1cee29ec185882d073203fc92092550dae2a049c78d85892e163c354847881ff1bf42f682e90c1e03fc6c2482d881e112422085bb01ba0b64974430ba52a103c194832b05aa3f9497b926f0bda111c1d3882d0616434c951858f0b9139de330861f0e52217486f883524620e6494d8441147e121434386b08f1f1bf47a984fd146a29ec2ae861f07364a845349231147e437c7de885d14ba14ae3898fc2800b02ec29580050f1e0d725e8c0730c6920a633285df10521fb43d988430446288632086b287470b549d5926f0bda0e8c1c8882d0e46466a3c7c75701761ab400282b10e721cdc2958a21051a199437e85690abe2e2c5df840f252a2ed425f87130a3a39dc18c90ed27aa2f443c782df24de17b41cc860f1b0b487426f478f881e0ba40ca81af0f1e050c97485bf0b6e399a3c7ca210f1e024c22385c10b76361473f478f82ca1e3c11053d58c3e1ca442e90df106a48c435b8399090a1102876c55f177e15a45c59295176a147438982b1051a1bf407f816305d2065411087ad21fe20943ef8729070a183c30b8bd724aa0d9c5584e77a52a2ed4389828d0e5a217c3b18386800b1d5c05d852b14420a3435686fd27aa2c3c18f8eff17a21c1c7a98b8b0202025c73b9125021618b40024eff8cca066c30f8eff0bbe1b6c87653d58eae02ec9ea4e779cee06ec6df53d58e123d4c9eb452b8eae02ec33e843d161e0c7c29587370202157c5df93d527af15a45c553d58dfa103c94a8bb5097e1c4c28e872d10ba215c41a88070f7a137c1678399032a4a6c22085f1173212145e886870cc2187c35853d389121ac2295c7570cfa02ec2af8bbf09fa1cec5e886e71f762e6434392a11716103c94a9155176a16ec220914b27220e642958289071d4a86343861f0cc20e6c2449231103f207c35847b1a54249c23c7c78f0f614f468708846a79f211c14690e0a7970a3410083810fbe1f6c87f8fb1273a058419c513d8f0239d241ec6890f6e20d441e913d20cd460638c884e84a71edc41a82530d6644f60de9180a1871a0c30f8661226644f442e81bd106a430a9d7c20305124a8419a51698d3e1c6c3044e8786c60aac38244d38dfa134a73dce7b1d0d089e326865b048d06c610481b1044d44fe2df8ecea0f7051476741b18cfe08242e89169036244fa113c5d10cf245a411393ae8eff102c3bf907aa78f0a341c253c5807600dc11f53c38d4e0dec7c653b7828a4eda7d1c6651ae23d547d1921f0e4e1f6c1c053c188461ad29d5d26f275617b29dcc025005205429dbc3391fa61f649a651858e2646129dac3f70b914ec625183aca75f45a48c193ab87f20ea29d4c49725f94e9e02c815aa32b1c2c8ca53a187360e3a283c6710a0d4dee39090e2a6cb480c7fd40bb8eb202ea9a6c3670709089604b866b04494cf6039806d05394bf62058446a5f30d9c7678e6102ba37a27b7c3671edd4b2e72f81631bcd4a5e7828ec902d63aba05dc7570175494626c8f309edb38d475981751e3539ee26c84dd1ed91c1638281011cf53a2e90183109d0f3a1c26b8e8aa37f392c73481751c4546966f88dab02ea372a8acc20d05660d541a8514186aa4562884c4c10b02101c2a150ad8d0e42b2874c6170d6541ee24b847ea0ef4b9c83b8350a0e30c7c7a350138d4a423a21fc437087e197217ec379237d02ee17e80ba9a4b0e0469282ca9ed31f741c142fd85fa08341ac867d087a1cec374835119ea2dec18f878102023a0c9018ffb1cbd0bf621e82fc9dff198494b42fd86b23eb417e4b5f81060282257c20d20f50bf617e91c30eca0d64106867d0e761ba41a886e309fa2d7c257824701b602041529013062603cc08f8edba52a054a5b8d2890102091a5afc35909fa470c3b2820d0cfa1cec37483510f02301c0a7928903e24c5c0158edb0ad23d7a257c1f11fba)) (q (ReplayFast.packedGroup 6 0x39de20d80a49bf312fc8c24d85a77e3c7a6b8d06b039641e2678c40f088d331e0a28363108d32b639484d70bb903f608e84c901f9329e2e7919e983f184c60f4c478e4a447a603d23f08f92dee099876496ef07fc141822496a7020c0524b35888e4ec42244b23856a1bda584c4150aa12be6140824295ef05342a392d495b704044824ad18d5211fa555c60f073217aa54ec1450e5d2a163b189f69417065411144d18e52134491847a3809601343064789837e1e8c3c449f785120e124efc68321d1252618f8524928b2a641418a06916329941418ad690831d8c411482d8d06185c38885f8905314ac528482385124d3240bc71d25a11f0e5e5918316111eee30b87110e551dc65508aa523522aaa1c7c377273d00163ac8004859705143b840bb85121f82002c757000a33d41c780bb17ba1cd441191ff16fa0aac165855f199a4a5465984bf0f761f3c40b8cf30fc22be43e19254902f173c8c047bb828a2df43b8c36323890b2e3ab800501762f7441191ff16fa040467a838f028a0aac39a828d05122a1c57c819f24fe316c40b9109199a4a541708cb3254612fc67985cf0e321dc442787bb0f9e0b2a40bc2ab102e206c3df874505970b2c1bf91c490471d5c0028cf501762f7421e8a870fe70a340a2836327a11f0e30787f28f6740a4085477f85764cda35bc4150b1e15421c7c757000a15a4612427d842a084401640ff80b20542002c7570176001413e836301fe1d5c00280bb04fa1adc3ac87c3071e0ac421e867b0f660c642af8ccb05c24a5441485d30e461a8c0e792a3061e163c3bf40ff8eae001405d827d0d6e1d643e1838f01fe1f8457b47c38dfa0c7c155810105961f0c42f852519624a549e640ff800a1d5c05d827d06c61d5c00280bb04fa1adc3ac867b0e1210f441182b10f660c642af8ccb05c24a544168cb124824e2425f80fe9047277c92a882306fe4f34414ccf10e222a1494a882d19623fbc25f851d105231641de81450b0e211c276880d0fa520a62078d8490470d8c3d9d3cd252a32c43d7c5250f5b217c3b183828e5f0d84101833887470c7c1d146b78eae00143ac8e708a47131437b438f8eb22dea13ec75917b50016002838f0eae09f429186b70e5e0c7c15587ad06c61eba3d6c2ab063e183c92a87b3252a157c3d6472f8e5e1fce1b18145070a1f7c3ed88351f620ce431d8a208d6f00141c786fd0d6e1d5c002827d071e2a743f0c20306c24eda3d7c3810f5e1f6c31d90ce8a571bf429547c1a72a419a3d7c3810fbe1f6c41a8fb1256e1aca291c38f04fa00143ab86fd0a461ade18f82ab02020b2c3df87dd0bdb0d8c1c045238ad22c8a1c7c27d000a1d5c05d828d05120e3c2f686b7141622c41ae831f055613f42918a7a8d6f0a242f6867b0502067c104927f0d6e0c7c15587c10abe1eba3e0c6fd05c24a5495187b302020b2c3e1885f0a4a1cac3888cac8f671bf430b8cad020240ec29247af863e1bf408082cb0f86217c3d6872b0e22331c93e835f0e091eb6307861724aa331a35bc6b727911cbe307861724aa2dda36bc64506711ade170929509462d4c95186d7166917b637e8a9d063e0aac08082cb0f86217c2928ad1252a157c56d45258dfa3aaa291c6fd0bd90e3e14687571bf21d5c002827d05120a4414782810dfa067c1c782090d6e1c1c603856916463d7c155810105961f0c42f8949128a1bf46b8872f0e561474291852509ae1c44600876f0fe613143d28183039e49f417781c527063d0a377c68727a51b5e9c88b768d6f1d5c13e80051f861bf42b48b231ebe306415585ed82020b2c3e087c321be217c91884d70e5d128e35484150cb90e8e15591ca871f0a242b48ab885ff0eb422140ff8e26147407f427d8eae1c241d18f530cf6001436b843d01761adc377866504020bfc2af884104fa20a415886ad24de17b417483a71b022bcc319903f00de01cc0e48107061a00841af8fe9279e05f4185c1611bc509f62e886ad06320ca419582d505ae4bdc93785ed007a0e9c7d287230d46060c0268fe5061639dc1c78687188e09f441190d31df10e3e332925285ff00143ab86d707461adc37782010cca1c2421e82b10dfa02ec7e1855f09460bfc17481951c2e088c66087ad252a20942958ca685ff02ec3ab86d7000a10f41d186b70dde1cd433d82010abe128c7e182b11b022bcc1c782e1081e20b41d6807505fd0e3e33286fd1982331c2e6838e89471ab433d87091ea60c6419482d721da1ebc170840f105a0eb403884a3054e3fec22382d91df11ebe6608f4f198d0e3e3418711071e487c26b840127a91bbe21e86fd11624eb494a8a5d0e261474394885f0ec61f8235bc7570e120e8c33d80050dae0ac437e86b70cca08043d988410abe1eac3778adb252a2b4425f87130a3a03fc39481950f5e217207fd26f073203fa377c3610d120e1437790668f570d8c3d548418402199430785ed1053065411190ff0fbe1f861b183848f671adc3568757000a1b5c21e829f074619ec05d87b30c3e1f842af8adb05c24a544168ad127120eb428e83f71ec91f8630f85cd0402199439a86fd06c21a241c7921f20ce135c200884127aa3ec490b47b395da0d840a293ce8d6f1ab43ab80050dae10f414f870907463d4c33d82b10dfa27dc9d683610d124a544168a5d073212fc389851d071e) (ReplayFast.packedGroup 6 0xa2e384867b22ca0cec0868ca30a3a14cc0c08d591aba356c38984bf13760ac433d86fd17920d8c0a28f1f1e323b541be835b02aa29cc20788470eb61f3c7e9869d104a213c3ec85070eea149429582ad070a09a40a88319064a0a2c77a80f3099a2bcc936854d10c23ca22eecb4909a62eaa19dca5f06d604343ad87250676131444c840f0aa605340a7854d0ad6297c387874310e61d8c2ee81431f7a19ec4cd8a391f5232b6595832115292d562e887071f7d28e615c837501324354831489986761314207854d0ad6297c387874310e61d8c4358fb10bba154c0a18fbd021a22640cf8a3916aa1d6a51cc78102860604392837d2202026c0a880f301f20c4418b8ea1037a144c1d9913d17221a545544899996e225e7d48b048bbb0cec262840f0aa6050c2a6856b1f7a19ec52f870f0e4a043437e82b1233610f4384875b0e761bdc35683570ba60dac1ecc74310de21b486f88250bba3f3c1ec45dd8ba61c3c37e8bc1142e2f0c334861319590f66387874310e21e4c4358fb110da2094437864721be0ce4423863b0c82226444b8a6b147229b482e91330c2617dc0bd8323064a17741ec80ad05252bde30f923109ae1ca252fc10d0676131420787250cf63ef42a685530eb6050c2b58c4f030226f44df8a5f1792053c0a68af720c61c2404c8b690f022b9489781010162388a52fc6fd06c63f8c572869d1ede29cc42387d10f9e1f4c7e986470f7e1e4c3ec83a302f20e0c5b4810f06320ac48cd831315e633540de8cdb0e221a3452f4cb789a632da5aac69d1ff90cee086864306751ef62af8b54867732f43de836b06751ef62af8cb886770cec086855f16aa0c7c1c187d91f321ef2370c31f0dc10cee19d867b0fab1c248b246e1a57e0a0c8e6433b86760434321c6ad0eb50cee3ea833b197a2edc38784d316aa2a54101869320310cee3ea8cbd06762eda269c3650e1e1cc426944c18f9e3da219dc3650e1e1cc437e864309820cec155863d8c7a1b8442787451ed321b495c433b86ca2d9434e858302964e1419d854310d610047d88f6f196f211c500464386ca1c3c3988b5509a70c7c1558cb709a618f6321863c996f0c7c1b28f6894bf184c2fc47d5821a05543ea8bb706c6297a5dbc55f176d297e086875b021a157c0c081451d9a0d6c52f88470e8a21cc3ded1bb210a15ac3de92e1196d32f608687d58abe32f23dec7bd0b16160c62047bd997a160462740998d3a42aa03ec07d018a02623d5c69d0fa90b3e35390aa821b1ef4086840f0eaa1eac16783a10a6606048d391bd0a3a210481d9181053e3c0a420c9491552210442f51bd83022eac565837720760a241b3829f1df9469e20783a10cf61c7c9e1837b0b36266c8cf82b923823eb486a814f0e6e2bda8cfd3c30b360b8488f8ff2a3330d9c55447bd865e043420787ab059e0e84299867b0e3e1ef428e818106c605146ad8f1f1e323b543a787371eb71dd407f4807853e3d6a3decb49063e3d7c1b18acb0d4e3dbc529828d0f610b3e3d5875516ca0c7c8cc8c9f059e215c29242cf8eaa1eac8cc8c9f0a3a19ec25f8b65063e1bf440387bd233e2f1481d8101059e137c0ca91bd07321c1c2f8519f8f7a1d543d58b650dfa0e8a8ccd02502193fce5d58b9127222f0a3d5c2b10f56043420787550dfa19ec38483a1087a1cec2998357178a2eac50b851d051a1f045e18ff30996447c14f81811e05447e9e1859b254535fe3538ffc8f571d5433d810d0e121cec21e840f0742447c19787ab053e35fc3a8874f22c315349848551099a45826bfd1810a66466416b8d7ea3331c7c8118d811aff0d8c78547ab85621c7c33d810d0e1210f420783a1223e0cbc35393c306f6166c9ba899b05c235fc3d58a5314724e445364d7f85624354187902303963604174901b0ba219748188d7ea23f1d54086840f074210f464f84ef94de080488f871f0e2612fc9e1837b0ad613bc3e7814515a504363aa873d021946161978155030214cc64a9183828a147476a513d8e5e471454a51059e224cec73350cf899a0542812c40f07413d9e1a3865c9cf312648824e498c4a1b424a4cbab12922c1265ac0b10b0e3922277c8250ffe14742774ad386c60ce213ec4cb099a09f432e499b80d600f401b8065264247a2277c4ef0a49202e338849925f913be18c928b09dd0bf624c840b088904362b28f67000a3e9433d86fd0abe266c4ce8cb916aa433c5db903b14be3bfc65a85d1021a1a9c1bc82130cba202c81282fc821b32e45aa831f0202433c5db903b14be0a34569829f021a4cec1bb83671cf1043689e810c96c72cac5a492a327222d8a8c0c28d051227b289ac35925593d9e2b28f669d570d5c7554f67800a3d9c2af843d14be1fcc65c511f95c243a614187e09ea30b947a882ea9ecf00142af8f67176d433e5aa831f1d0d300e2af8c02a07f40c408b503b85720ddc7e1c35922bd3e9600285650abe15a46014f6786ae13f421e870906ae0acc39d864f1ecd3dfe53b861314f93bfe18f8efe97a340541ff8bd09ef70de47d54f6f8cfa067c8cc4dff87ee0ec2542c361063e498442947c18d06185c38887c088470d845428848883f10042428423083e11fc23c91d1270637fa7a7c2891e9d3d96244851d1ef53d7e18f91669e9f1a2435a4f43807a00ec2f84eab86f24d8a750c53f2269))) (q (q (ReplayFast.packedGroup 6 0x2c623f0c363035e16649e18725098a1d544038e87021a18943f080a3033e2a545b28689275e0a2415493a10dee1c1c5b04807835e16649e186250eaa0c7c54a87af81762d92312c43d014515560cf8f6889db035c89b441f8cb6106420d90110059028e086841f0c4a15a405142ef9132328a051c5550a660bbc051835d021a304458c8bf9180e0c7c080851d06ea0dac276462585de028c1ae8377035e219c2b486248cd72d942448b2a8c4b1c7c17780a306ba0ddc3aa85550a660ae408686fd16322fe418f81010a3a13b451c93750c4915560d782ef01460d742aa810d0cd6282a042c0a5253202142a9466b898a1cdc8f2818120720d041b58d508aab166484784ef8ca60e821ecc71d0ded0e8e38e8599074240ac32b841b01fd028e051835705dd045e3a087a88147028c1b5810d022e19ac1d18143083e0434423874510e628042c491ba874719ac299810d1402147452f411781461cf41b5870f035e1bf426287251f7a108c8cd85d30cae40e42a681430eb615ac35683d8814706bc051835f0c7a32f46ae875506c6467c5e240a381460434505810d083e1d540d78117021a050c1d1810d14024f3c27741178846195c1d040a385de06bc08680a306be0ac431e8cbd0e3e1a9c9e190d50e7240e47b4854504fa15a449b40a3821a282c0c081af0aaa14cc0518a172306294a051c1af05c206bc2aa853305de0434500851d0f5e0c6408b837b0ea22c2439c87550ea21d3c05141178e3e40e43d884cd0e120ac441d9023100e43542a2874d022e1ce4033827c94bf06040a28ed4940315a45fc45558846195c2aa4865863e1c3c432463d86c60dac5e440a38c7a0a7c6bd84b114023d8421584271c063d7404180a300e20ea2403c7550c7a201a51ccc0d0f82302a500cab517c20a0c2c38cb5206e3d8a370cadd196a312231ec28d0c79155626285990aa90bbe08682ef083f15a451542ef835e0bbc15c810d1402427c052841f0dc214cc6088ca3012e1474709441f821a0bbc5008a0b06d6107a505c5691821107e0d782ef021a13143928b5514023eb420f86e1821a0bbc5008fad13761c242b48c06883f06bc0868ae5083e33543708b6894033eb41bb8ef50ad21892177c2ef0cd704341d1c56917050bbe17784d30e7a0e8c21a8a0087470bbc39e83a30eb5108e26287250f610e8e10082ef09a6297c51c83a3152a1a4c14187410f5208921d1ca3905de0d94100866f0746297c33589ed0a661c3c08687090562282c55d8acb0d36147404b8d8d084528e61778365040219bc1d18a5f0cd627b4269870f035e1a7451c8b4911e223cc59584150b1209f45378742947328e417742eb807600e417543a38dfa04340d782ef06ca134c26287250746080433589ed0e7a10d47de8b2a94df050c4358fb1196d27b634884030db91ec6384924a87471c3c58c87090562466c37b8c090ba619a460592dd21090bbe17783a31971108e5a98e1287471d541af8363197a2f140868b83035e4f0c6ae859b0a662eac2588f6517210bbe1778bc914e60e8c21a8b68883f1314392841e87471bf493887cf0f7e0e8a20fcc110e120ac48cd86f719aa17541cd83af1b150bbe0868c9d1e523bd420f8a1715520a0c1778533175614747aa8755053d0bbe50b8aa9050606bc2628755053e2f146b986891ed24e845828bc1063e1c1c1778f46883f06bc20f84230a66294c28e8755053e3dcc537442393da13143aa829f14de3d7c8c08a011ae63da220fc7351dea043433582010f6214cc57082830eaa0a7c7aa851d0e9e1d4464f868908463e8c85686b5083e30d2570c533159614743aa829f15c23dce8c08f548f6306bc262875521d20a7c57091811ae63da454a831f0f613da6384929e9deb1d543de8ef49e532e0c51590e915693bd63aa829f1e9932760d7810d0d4e4f0c1bd8cdb0eaa166c2588c9d1cf314cc7ba8f730a3a327c2448c34993b043464e8b829abb1a9c66d4d598b364d7266dc71d25ad32f61b1919899730d8c5e44c9d835e04349e1837b0b3214cc5fc851d06c63dd264ac3690675301e3878a2b16322ad4601c31f10c92ede14191b08bd71a5c2f5462586ce2ad20d7c569176d06ae0d781ab03a117ae3128f930bd5282e100869310ca0a0c3a083190f52282c1724bb7821a300a52fc10d09a62c6451cc7090e7a26ee3ad866f0e7510d63ad866f08691f8658c8c0d1ebe2ad23ded18114de18f61418ae08bbb1cc431e44ed9ed64cec74e433b8d26414213ed03904fa154a145d20519b5043619d86fd05161f842ee88990a3a12fc0c0870f0a6604341b585890e8621b43ff882509da14941d9831f0f7a103c6ad8f310eb6169c34d9093133522663878b49063e0dac1c187dd0fb220947cc872b210a41443078c9d0d26495456545dd8fc21c3c145833b0a6604341b585dd097e14742c4874310da06043ff84ed1e3e0ecc3ad889906f91f86145833b0a6604346518b690a3a0c7c0c0810122090a2e33d833b0e120a2c8b2810d0eb61f8428e84bf021a0dac38781810a6616243a1886d0ffe13b41d9889906fa3c7a44cc10d030214cc34e8899081e3dbc4cd85a71e61266e24c8c07101522665db855f23091f86086836b17561f8444c875a8fc32eac56587e1087a0a0c52948998d3a157c64a840f1ede294c7e2874510e646ec2b58e792655) (ReplayFast.packedGroup 6 0x48f410682449f270dc419c4e4987962b948a991d5023a4222644d0a10e86190490b4c85800a324a641c86f23412f5e2bf909897ab1c5c64c4bd38d0a42825e5c61110c52f0e34e850687e70fcc0fa86349773163c98241b3808a010c0d94baf800a028a5d0c4fb0a652e4e423828321c12e1664a8fb30e5d1f0e437886d21be20943e14a5f9906323c3098c88943747dc64244df9c922f0c3ac84de858b0b1442747c38e1e297a26fcbd31c922f0c7c98bd717262e842af856917722e1433d929517aa2ebc37e870f0a3a213c437886d21be20943948a5f0c1e2f2c38384df02021f0c50d4f938eae2f0c724c56517412e4e7c98bd71c922f0c2b885770ae62ee45c98baf1f4710541d04f938af216242c5858317862ebc5c98d8b17713dd61448bc09ee710542cd854c9ed703b4043815094373d5450d4f65863e3d861b590f523753d7606f82a69eab1a14146905c9e8f0c7c1c04f438b164262794c31f0dfe1caa77ac369251d3b56387873e9d0f08442514e7986d64c42724c0051741387633786d09b1b1bb47dd4d8b898a3eea6b9c2350f3534961fb803d008e03540ab4cb9881612642204cb7814a4a6410c8350848f08340cf83590cde41b494482470d7e020a65ac21322c52aee34e8209052e2aec12243b586e20ed2656c36926ad1f8e06487e28233017c08c4ca38cae482a5a4c66d16912b8638b8ae083671c540d942fd8ce20bf264ec7012169312615d9318981b17149724c0b808649da3cbc6fb227101560ed8054836300cc3cb40af9cd2058c6f840ad8d3a0a5c0d8400f88061224343845908ae02b4057800e981312142234c078c2e184c5b64be187423ef488b4bc98cea3d0a259c06d09652f0633190ac95cb1c845724bab98d6147c62e4b69871a0eaa5b2c69b08f92d8e24586b496c31a143584b558ba61a8c7fe4b498d2e3922555c69b232110c63588aab08612c662e6866716312cae329844896331cd4349820310892c4637d92cc8fa7123c58846d9841209021dac8151f661b62007c3b5001d18fe3a288730fa62064261857b0e8e18fc2a14b058c2e218a57bc32f06b92b961e5851695c31a442c287469597082413c4abba6f209e255ac7cb04492a562c9918c874b19dc83a802d074a1102539c1ff050a089214ec20d05392026205880894df1aa47b74a0b8ba6282a52fc6fd15ed294e324926508920fd425c4a3983ee407a50bc03d006e1122505c4c5231d28062078f5313db1b9c2a64949804e054249bc4030d62453422b48178b32205a44cc61f252248c244bc6170bed213e38790b6896f12dc87848418d0a43c2413c77502b10b8e04082e29043047c18642cd904e0b32404c69b0932266c8c58440900f1a440a283710b164ce43a347af8e4a1eca26fc51d097e1bf440488250f5e137a3f0c36f0d26080c91247af955614aa385c3711f8a16248a74705898a4792370c77502a113460a2837126724142162c61f0cc21c3c37e886f10da134486f88250bbe0b1439544d18c3e173438787310dfa21bc43690df104a134442744ef89de336a36dd17f2066468a361c5e708f919ae309852a8c4b0aac2ee4471a6264c6c2a6441f9f323f4c95c42ef839641aa143c69125c50926339824483671a2c2fe41ab8e1606ac17441af83664e8c70e410d83d60a82051c1af050e0924051819f0db61bf412480a3041a18941438359083e0bbc335831f0a4a217486f87130a3a14cc086867d05720d445b88195028644d41af8fad0b4e4d3c238919709fa1b82335c6fd035e0924051820d0c4a0a1c1ac841f05de1c4c15c8351028644d41af8fad033e2da436d8cac883f06bc143824901460d64106810d05720d440a1913506be3eb40cf84c50e4a2d5420f86c30cd61b6e849875a8d870c7c0518249226a0d7c36d87048cd715a4238cc11156a0c845f0441f850e09240518359041a043433e82b906a22dc40ca8fad0c4a1bf458c8b69152a2d843878c951042465a178c66b16310a1e051903b0493189405181af050e09245d587130cfa067c1788bc9129221547cc906117223254554820909450bc612482870c4a0bc43aa884117890bc60518249033e19f414381af04121a9c9e184a30cba1d542a48bc508e23fca124c2490ad2201a124c28704923a1c18f82498c4a092454a87550f5d0926051819f0cfa1c7c31281af021a082435393c306f6128c7b787550832106c2a2911f20d6107c18f824906c6043425880a3033e14cc73c873714021bdc28e82f11ed5092637e8bf9181a2f841248c0a883f2d8c5b24287883e0a1c3618bc915520da4387869320a221cc3b18625112d1b0e0d7841f050e2aa43928625160a0c7c0868b83098a028c37e819f0eaa2f14344828927422f0438386f70552040465e8d24850f1c9431281af098a028c3618287035e1b0c262872511311b0e2cc93c2883f1f8431e87e1100e1c940d784c50c4a028c37e819f083e24dc18f84d315ca04043614937898a2a545b482030d261c3c828886b1f6244f419a814305523ee437b8b2b0e0e27b43338b60883f107c44cc75b014606bc0cf82090d3a0a5c8758f6f2222106420d883b0e6e1bda41dc2bb2465107e0d780a30c4a0a1e3ad819f0cfa0824251869d052e3dbc8888241048a107c1768286883f067c33e870703521bdc15e841e900f18940868c1109a6)) (q (ReplayFast.packedGroup 6 0x2f6e2c48bfc97b316245a74af595ea016e02d8c9117b2337c94a8e7097b315dc7de8c5880b7016c2c59295098a3eec616856917c5257e024804d0a2d25764af895d0059016e2bc8c7b0146016a5e3c5890af2327a5bcc6b716cf16242c58c3a931f16244c74b238b12264257acc91196215cc0028cde95c7125c2214a83800a3242538c42f17b629c42c48bb094e310bc5ed8fbd108b162c5ca442f908a10bc5e285730aee2ec47de8b94885f10bc422c37709de21142bb8587193e1cf40028c64908b29c44228573187529c6538856b25a6312a538c8450e7a001461648458ad64b4a217c73d000a2e8a212c42f084a2112190c3730641117e1f79021096a117c32e4a178246393a4eac65b0c9e285a3e5c40b08760e3423e424d8cfa1cea02dc24d1992016c2bc85730aee33d46578fa318ad199e02d8565191d141e9018fe6884304cc8d943c190a61f2c95f424d8abe323a02dcc8f034e09342af8cc88013016c3b587f70ef200241e043338816125c23e42bf8cfa0d6410691df0e7509361998cf506d60ccc67a824d0b1e315c2c68caf15c221ac7d882bf17b210845bc850706b2083464782c10bcf16fc7ff4507866633d4126858d195e163c62b8ae1150615ac4358fb1057e2f6457088730ec621c43c9886f0c8e1a4438b905d07060a04141831915ea084c8e0837524fa050c67781792086043c0de830c88431c2421e835705662a0c7a98cb70b7e3e5c61042bf828a29c2126c5e702860ccc67a836b15c6141c4358fb114e22f644ea9313029e275c0a6802d057e21c43c9817b015205e408788730ec621bc398838507060c645918c2116ce3eb427e8f6d1b1e2bd467485c70d2609343338f7d084221125b3cc2106820d6454180a520a92c8e8aa8a010dda0d041884ae38b12162c6578fbd18ad29c642391c5150610f45bc45e7a5d2323c2b48c2086671cf419945558d4a120a283d0a10e86421484c86930e2e33bc62b8af5213632ba199c005191d069e2f38c7d1976069c5b3843d066629c20d3cc7d1976069c6708507178e4c8c7d9855490b74214832885a8f7f1efc26041a78a0e2f1c3aa8cdd034e02ec57141a7834e3f4c3ec86a70eaa337463e8cbb070a0a34538819f0cfa08247b78d7f0946106c60784b1189a12245914b7b87de0f42591c507178e05140c08f171da63c7439b81510e9601620d3c507178e051419c81a7066d26e638b85890e8d1a3638c868c90371c2432b841b164512fe25f87170bb91b5e0e6920e8c7f0d942bd8717098605242a1863f0dad1fee2ce93c28f6b174c2e886308667141c5e383330e8a3f4c43987d90aaa33843aa90f119b915562838bc706e22dec2c58589189a3ef465043338a0e331c5e341a78a0e2f1c1558b67137226dc101820106662b8c53886a706f615541ad8f6f034e0e5c76f4795903221c440d87451fe51b6e306860907264a722f3c50706c62f1a0fac1f503691506041809e8a0f4534538879523822b8c14187fb0302141c14f8efd06ee1d6a283ccd303021e543fd85071976051c7678d3b067e0ddc67085831dae16943b4913c8a0f453453881810f2a470457182830ff6141c2e98d5119b20ddc347932919c1141e669914d14e206043ca91c115c60a0c0ff82b90ff6179c1a9837719c21a4c36d8507181e08943d4866f0f6a39dc05485409cef141c8a6865d1cee400a36dc6970d36336462687150b161b6a801d14d14e219742838415181e313404b91dc8bcf06048a68a7115c60a0c3ca87fb0c9e195410c833f1dfa3b3c98085e725f238dc6c081672005334e8a68a7103021e548e08ae305060ae41a88d4f1d9a3bec327865504324c042f390ef1c6a44b40b38d811d651e568a68a71137226dc63e8cbb029e05348318cd306960d040c083750f2a2b8a669cc7d197626dc4dc814d029e418c3fd914d03023c541a3835719a619bc84a840f0a0e1da404c93a5189a4724571509583021fec8a68a71181e4a6404b8de8a007060475a4cd3a29a29c466e87fb03020a3477e879b0c5a400c880479585063bec14f879b0f2a379c71a80970162303c3b48c4c96f742648508743212e3134349871719b22b8c84d8ca08ff71fec1b58ce08ff70d9c5718eab0e3e0d9c57186a705721fec109835f229a1d5439b873919a60c3c18b8b7b04ed334e66e8b670e3e29c40f481cf212a336427f8cd28d1b1a3482147fb86ce1fea837c73920de1aca63ec55f18f9453e1ac84fc8583042c3c082c0a29b0d6415c843d16ce31f4080820d06a21e04896c1811cbd0d561aa9159056646546b2912ca2870204016513d8ac2303a3fdcfad15c511763fd845c99671f0c670851b196544e6384803b00720ba27a8c7091ea10fce80d860d07e6182288fc357071d3dde74b84dd1eed445e78f8e3d02e63aea822c61310c51e461b685770f213f8636f85428f23052c2038fe10f2241f47d885430dbe4112882c34b25cd43c61b193c6a0971c4c82550e1863244ca863c40f216a112425482d8a16f0c641c150b5881e1102089c3bb022542b638991429623495426f477d8e1e1df45884c5d8b06162462e50ab8b82171479747c38a42028a34ac7c3109d181e34b937b0c0e06f434a509f90d63ec4863502b90d63ec47e250198e1e213c8f98b108d2b0ecc34a4ffd8af23fce1b28c889fc715e48d04fb982aa) (q (ReplayFast.packedGroup 6 0xfd454040018002212c0cf82da90971a3c1d7c3af268113fe69c84ff09ca139c69944ff9b2e13ac69b400180023104054868f0ca2195c6af8d2109fe11fc6ab84530ba640bc69084ff1aae357c32b86f10a9a058c2d78d0110964ed49a0461580921852425c6eb0de230d44ad85170c2b03cc42544ff8ba217541fa83ab0876327a000c68f265e4924347933501521a3c32886570ba200048c5847c8003355c6ad83e7188234840958c5501921a3c37586f10ba2174c8178d5508a2328c42580f30a2634bc2748c37187213fc6b086150001328e6208ca19a42327e0b18d00988331043474c559aae356c05486510cae01240268c9f1a5e11f486c8d54988303b49a08075020d30d661a857d18811a3e62a868f0b8e354a347cd530c96195c220868f1a4e48dc93c8d3f0042067c05281611a11327e37586f1009201342894c8f808e4622642c4df17660ef45cb4c558302354a60cc2c31fb12dee6a18fe895db04dc885428b808e0a2a543c5d30baa2dea347cd530302058c68480d90cae192c2e384410d1d212e2eb85d5006e450a3e4c1eb04be41fa3e2c1f701c61f0636782a68d1f057c0b18d3f247a34222e5c6f30dca331c1738fda8a7708d414f44fb9f824212255c6130c22199a212c047009609fa1fcc07302f90a6669781671a290a2e01c85d70baa021c076802c84a3342468784db19f507ee0fb93b283eb09146b041b58f8235ea0cbd3711fd1037e0cb875901be06046b08181036a065c3648d5718961bac37985b30b5e356c6af83ff0f6a01cc0f7853b09f60c4a0dac19703021b240cf85d10bae07d42e986e503f647ac47e8c4a81bf065c06f86cf033e037c0cb8759030209446ab86570c9616cc6ad828b0ace111c0da428b8cae192c0dd9335088109462e885d3051506d62e885d31096306206fc5d3032e1d640da80df033e1f142e885d7030234046a78c5103720b7c0b18d2081bf192c37280df0ca2183c0cb86d1036a1cec3ac819f014e0b6421d81810ba2175c69d824502be06e416f8d20836b037c0da85d1032e1d6466a819f05b240e42ad8cc0836b17440cb864b0eb2335432b81b508921744328864b0c1e065c368875919aa06d42529340836b17442b38c1881bf067c0cb86510ba2192c2e985d700e201bc0da863107f2037c36880dd095603841288c5114f509462e885d500e20eac2eb819f00de06d42e987c510962a1c12880971a0509462ed87c881bf01c42e985d100de175c0cf81b50cae192c06d80e301be4d04978884b04a2176c2138d6684a334242158d9081bf065c2e985d100de038c14c907f01aa036c06f8281033e172c6738a7b15da07fc3478cf71a0234546a485f504a235541c28ca30fbe109460c43f980e2174c2e8806f0c62323c03885d30ba201bc31881970ca2192c36880e11ac107ee2e885d303f60fe43184c519a02352c10f8d46984b001463a4c1f87fe1ed25d4c07100de1ed2543cd630bb635d2540c43b0755212e60f8c248f93087c68447c5950e184c54043278dd61bcc2e985d70622212c9134245a68a351a0cbc75b0ba2001464387c5193e1d6c0cf8005064e065c18c85d30cc21bec1228c8d0d061c4493a47c5990a1d6a3e0cd2309b635d22fdc1ef20fd13fe2e885d52711065e2e985d10c56065a193c5d31991065e64f819f0ba61d6c5d48cb7032e35f40028245851a293a0cbc19f0eb60014527875b000a067c14f824b0ba6327c12287c1175232dc6c48da3025a35ac0ef85ab0336065c27f8cf3064e1a0c96087c50f92210c3cf8813209206fc29683dd0bf513fe2e9875b000a32343ad8005193e09140cf86e517521bac37985d10ba64b044219049105a13fc0de90169753174451fc005190d1f063ad819f193e194432b85d10a3217142e085b7195e2ea423f87c1194231446cf8da508a6347a3e0c6510cae11fc2e98cb71b3e369468f845318aa28fc62d86fb0f812ea65d4829e9993328465bc61f0c2233ca650c5d10ba64ef467642458bae1744122819f037109162e885d7048a07c40cf81b497531bac379826304be0c3a122c6f30dca2ea41738ca10cb217443258cc9026e32dc80d8fed048933265d48d4e998f17442eb8231197707c40da4cb78dd61bcc18783130262194432c837d24f609e25d4c2df1942195c37885d10bae067c0da81f1196e1534039806f02fa2ea265bc75b193e16fc2dd8caf9ac248646a54ca186ae192c372873a993f2a0c3ad43af8cae174432585d507ea111c1d74c8f81be358263ec0f324b5315e9b68c4d87f612e2625c1a7014631fa256c3fb095a14f2616c3fb2195308630f9252981f028c0d344ff968a32345278c9109fe321a601c89f1392270c4ba86fd0f812f8e051897097b70a0c14688cc97b320ec7e54a0f97b2283c2c58bda97b32f8c5ec8a1497c7160c5edc00514212f667de8a1114261624002495f8dc61b9c4af4bc7892e11ea5bcc4c522a90a8e26282a28aab10542aa4b238d4a102c241475f8d360134023840b0ebd2bd63488ed494e3017c031853c931f0fc41fd84788f1f3cd42fa8f2a8d871a6c20a86c30da11b6e35181cf0db63dba217c2890f1e3d3a02dc42f14e2016c57a856b131e28045ed856917c5263e5e3835706b21ce43338b79029a053c1a38b23131e2d9c5ec9063094616243878a5918062b325f1c58918c9) (ReplayFast.packedGroup 6 0x13409f813712ce3f5420a840b135e252c2ae8982826f15ac9e1813f026d094602580490dea1bb418b41c38096011c32d865304fd04fe09f81c3048b16242c5895283870134024856b0e4a145c26281b58b06162c4ab413f809a060c0258047009215ac3548fd5082a102c3c391110c9a09fc140835f027e1c9428b91510ad6257c026804708f6160c2bc899d093e2afc4d389ab251a268209fc5890b06261a09bc04d009215ac2c08587135e0a8c4cc410d81aa0432075c3ed16d103661b58363156102568f0870926dd002e04a800b0b8e060404a400b812a002c00083990cae192c220819f23b1025600580c3012a067c16c4095801634ec06c80950531036600580c30042067c7f44095806e175c2ea8c8e801704dc06580eb027e09141278a87001635dc69880cb1af613a46a580c31ade032c0628d17018600041cc8d23036a057404a8d3d26be1134891400b864e03ac09b80c50186002c3e48fe71a29002e193824501b204fc1278a8701d6013c0298051018600041288fe71ab635249048d55071613a41e182dd0fea002c0e14251864e03ac0618fe71a5d093e37586f1049e144a122c0eb026e032c06680c31aae35e47f38326827f04dc09f80cd1aae032c6068d78827f03ac061910707f603ac09b80cb018a030c68a8d4b027e11b436784b8827f0b5406c87c9241235846aa80471a5e0fec061800107321bac37885d10ba6357c28b84eb194a2634122815703e2172c09d8c2c81d704dc06580c5019a00041cc86570c96174c0758251027e170c54385b51a5e34546a58d551abe03643e484eb085a48242248bfa827f033409f4251827e1bac37885c30b6a345416a8516827f17146ab40eb826e033437586f1027e144c288859301d616fc6ab413f826e032c0628001027e0a2c1f083e905f634bc2de84ff04a10fa600085d31ab6346c6bd85bd01b21f2427f8d6d085a2fea1f0c00107320efe32b864b08910bee2d580cb018a013c02980010ba2174c2e38d151a96355406c87c9071613a490483c317f632943f7839b101e149a145c13f026e033400083990cae192c2228d351b2a366c2748d9b0002094621684d717d104fe09b80c5019a00042e985d5150e4c2c1ea8d351a32366c6cf84751b3a139c0b58d41051634a426d8c60826f340409b8d0b027e0bec68680c904a233e217dc5c3077d094667e81371a1604fc17d8d010b8a00041cc8d1119fa1bac37885d30baa343c28884e72616344c0b58cff0516094463042fb9a02030c2de8d0d019233e499682fb19fd0efe543824f87de364a09fc1371a16174c2ea813f1a22093c54383bf07a9093e09b8d0b027e34441278d010ba6175484e83cf1b260efe23a8d0d019233e217dc0c302d2059c6838cf905aa11d468680bf019e098c682413f826e342c68080c30dd61bc42b5813f220e144209fc6eb0de6174c372909d072904de67e813719f6039c09f82fb077e05d467c43bf89d600041c5804f00a6030c891844d077e1fdc3c5811485f705ac67f413f826e00041c58cfd1a02013c1cc8d11027e34340678d0507c20bec2d585b904a2343c21384e90bc90f8609e832685f70bec680413f9a2234042de8180826f33f4680813f09d613a46888d0f0b72340409b82fb8186061209fc001071633f409f8d0d019233e41458cff05f605ac68842fb9a0204dc02780c300020f8487c8d0e827f340409b80c305f633e40638d05027e03646898cf907661bac32886570de217442e9856b08aa145c2418c37187218443678c3a85f7340467e828b19fe05ac4258d1085ab11a4075c5d30baa176206cc3fd0a11015663c861318ed000634780d900021a3c2e885d51a2a4e249978d6105aa351c0f08033008e00f46ab83e90a5a4cd46ad80551a9632bc5c780cf092a1e6474f8d2f01d6418c03f8c5105f6352460c91f0892b033c40193351ab616cc24a841d08564de468040558a5a355c023803d0bae175431780cd1a0201fc01680eb064e14b402385d50bae00f46ab862f019a340403f802d01d634bc99a8d5b05aa351c3e48d49031603546b083e903ee407c1f68d5509d20152317c2d50f9214b46a480431ac2355c1f48d4703c200cc317876f0f4a35246b081e10ba2462c904920c8c5f4cd46ad8127242514b66b08d5707d234842968d01019a18bc3998129025635346928d5a8e670b546a387c91a92062c6b081e1006643ec3e48d4901aa021c605462f8a5a358416a86510cb2174432585d3195e1b44628824314ee12ac53e452d9a4214b40958c348a5b011c01e8d211aae14b40678d4b233a098c3178c7d0e6518be3e486eb0de60c5a296d3791ac20b546a381e10066355c1f4862f218220443b58803083a4cd469083e90ba2174c6ad85b309b212548fb852c8c5f1744022862e986b4cd46ad4b8f9a9a35843938b8e85ab358416a8d4d265e4cd46ad8727171e331c6a74b8f8ca2192c65786d10ccd0b568bd82d51a9d2a0602e8186827f04fc688484b826e2a02317d18b1aa914262e885d30d9a18ba1d7cd811a410006054868f0ca2195c3788001075e34ec61a884b1aae154c0af8d4f1a42142423e8d5508a205140a38299171e0d5c7ec45098152194432b85d3205e3fbc23f8509053130d669d81611a010ebe34780d981b20eba540c5bd2215036634780d91ee24d02425c5d10baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c18f8527a1ea3252284c2fd0d2604dc1ad835721e6220410192290562142217ec1370a4e0b741ad88750a6a155c09b8037007a1a4445f875905fa231c2b388ba8aaf04dc29382b122720c641ab88b9040243cc91483828a6b149c09b82fb1196233429688750a6a0d5c45c836517b64a34468453585ba149a296c13700ca01a41ad82a52789149e09b8527119a230c09b87590aca231a293c13711861ab409b88b505f6232c0328039007600f403482a50a4e21d40cd828d1e7613747364527826e019403486ad054a00ec83688d1026e22e426988b48a1342dc89c44a79fa63e647fe449f85f6227a1e1c36b17a50b5634286b2858b084c1ba927c843f21ac7d882ca82b71a1483341378a12149c284821f094e127c17d83c305aa222c44f8137110a087c453888b09fe224c2ab8759181d04de0ad806700ca01a4035813705890f0e17d8509043e129c24f83c3063e01a4033832d007201ac48d8881121e43ac48e86350c3e040474743c382b6134c1e18974893f0bec0ad8037007623d443d88dd041243ac33f824305aa23ec140849f11b1129e17d821f0a120b741ab835b1102222c44284a7113d127e1b2928c843f142410f852700d2019c24f82c3065a066c01c803700760c7c73781631be9127e24f852792fe250c27f855f135113fe33d8037007a14b224fc49f05ba237427f8fad11b113fe0ad870f00ce0194034806b06ca04dc3a1886b1f62211c0a18fc7029223b224fc6fb02b61c3c033806500d201ac24f88dd06ae24241b2813705621d0c89c886d0632209439591330a4d127e29a85b5093e23648e084ff0aca2f8a27fc67b043a00f4863855f11d9127e1ab86fb02b61c3c0338065006e00f4034806b026e0ac427f913920320c6448e872d05fa1d6442a890b17c63e6424f45b591c60d5c4874535843a2bdc1e184a7856244e418c815b06ca129a27fc037007a1f0c22185bb09fd129e034806700ca01ac09b86fb02b61c3c3a192f510da2094395872d2266183c3e19255094e273210fc2fb0a12056c033806500d201ac4e4893b0e1e087c47a82dd06ae246c09b82b106ca44e43a1831921e9087e17d89c912ea019c03482c3063e0cb410e8065007200dc01d803d00d204046de8e6f043e39d43e084428a5b103c22445278c1e495449f45098ad214244bf43c38df6056c387806900ce0194035813705160d943a1886d104a1cac899860f07851426034806700ca01ac09b815b05163d8227fc039007a135c26c8ea289d723d430f88fa89b7010489544d5a3820ae484d81cf0e463e0224fc57515e912560b781671d7911b671f816b1c590fa676791cf1d690bae29a8f0282b7056c4c0800502b60bac4c04331863e39ea175c5651379056e0ad82eb002600440a842eb85d60cc43aa866700ce019401c803d00d201ac9e182fb0eae18d44e4853d136e49544e8861107d212e44b0848b1f0a3e2426d8ea687d326dc03380650b3a06144c9851b1e650f861de903c86631d540ad82eb00ce01ac1f0891d06f6001429e8be30f860bec39a86fd007200f4034806b0c6a271492a85cd139a1c4430990dd1d523e1c7748f8310ae1354198884c87c30bac5d7806900d60f840ad82eb07d2210c033806b0b5614f4290846d0c3e3ba401b8e1f00720574754446d8b56019401b803b007a01ac92a846d0cbe198c33285ef1276227c0cf927f0972110a236c521006e00ec17d89c31806185c34182090cfa2be435943e980ce01ac2d5853d05d6209423683e888eb0bec48d446d8e22185c86e43e98a420fa4307861f24aa0bec4e143e986f601a403583e90c66137c1b18f8287d301a4035925507c30bec31a43c3a4aa25e2175c37b12fe1a9c034806b05161d5417d897b12ea18d437d861f0cc249544bc87110d06430c93a8209051a222a145c319063e238c158913882b70a2c0ad42d586b20b52145c71f057247041bc806700d20a2c1888eab06590a2e0338013002246cc6ae815282b73eb41ab89dd1302019c0348905065a2b6c18f806700ca00e40be8e5c827f173441b87a9221d04de09f813700f215ac9e1815b05160bac1e192950ad224ac2c5894687870f0c2c58587132d0f0e4b2858912a10bae175856902b50bae09b8079027e056c14583c30ad64f0c4a3858905d624c21e1c037007a2b8a175cfbd027d0a2e1458579181d0a2e2b593c3051626f42b98fbd132d056e09b80790ad64f0c4c0813700f2056c2bc897085170a2c2c5857912b10a2e4b285771379056e09b80790ad64f0c0ad89810b1625320adc56b278604dc03c813f130216246c58968827f04dc03c937326e20a2c0ad813f05d600e401e856b2786160c494898102960d8c77084dd1ca50bee3838bc885d715ac9e189ad05d60cbc1b8815b02fa41ea175c9150517054c8e0413f826e01e42b593c306ea04fc1458915135a16242c5898512aa426c4d2872506be25b44d484d3210a23b443682b1233644e441290e1133d0b7638482b105d50a2e09b80790b060a2a16ac2090cfa4042145c56b27860b5209fc13700f215ac9e1813f05160b562b889bd054700144c0428b826e01e42c1813f8dce0dd401d803d0ad64f0c48a89ad0b12162c4c289552136269409f899f0cea17c209fc71512da0d7c380813f063247d44d4413f8dea12f489c862511d904de2b593c3008e) (ReplayFast.packedGroup 6 0x91408380ae803b13f417d8963078206d400e892707a2240a00ec6750e0e017400c801d003e018c1ac8fe9271a33c41d443d18aea0dc484c83cd90d63ec499142fb87820bec47083cd0f86253a1e6c70f079a15e4025801b0032007400f80471f32129c7f1884f121a2304873895c879b21547cf42fb878215d40da805f00ba0f342d3818505f50f3602f804d0092018c262853d08950f06607897286df0cc421e89191fae226a198c35709f90c0602e80191fd10b766e6842b1d8d06d62d282dd036a0c044ad82fb00be2a02180c1b500be01740c2855b12ae0bee02680471e5e38fc2288f2a85d316cc79742dd937e0b6e2ad89ae85474554974840f252a452c85e83ef07e2403422185c90cfe0b6a145c497223611ec0689264842f004410b8602847f0c0c37b41a188ee11cc32e41878e120ba20acc13326960bca09fc011206242a209bc02f018a1d9a05cc1270b5a1db205bcf57014208e4041409580e201bc319409180221dec366862c80d71c3c38a8cc480d304ec04a40678d0e20d43fe8489126d0196201868708ad00f61f1839c8077020476d923c8073085405b8090806f123c2448b90802f0d040798316802b3c3c71984511e19004e0b98eae8023004422282fb026e019c0328037007601a4035875505ba18d4152832d047e004c456849f10ea21ec453831f0512187c7a5401385f611143aa801105ba00ec09b806500d20a945ed80131392068447f4013802201a4222806b05f61d5431a813700ca0a9416e8bdb1eb2019c196907109d50046151806700ca00541ad81870022004c09b90e500721594461888b06c20a0c5c981431df1004e5f189b680230a8c0338065002a061c09b835b21ca0d5c01b8013002222e444082830a12378c0ac809709fe242200ac13f0a5a1114151806700d61ce429e8331002e00545f08816802b11140348067065a005409b81d109fe01943aa82a50e3e0a8c17d8037002600ec08f830d06260d7c3a882a90dea15342a7865b0286090c19b87cf104a00f446588c70172234201ec2a305f600f45f180b911ea3d7c4e240b98df60dbc2da904b0ac625a201ec9c911fe0f0445640178546019c035853d0a5a0cc4222875500ca00dc01e80170972110c1454017826e019403484450eaa0a9439c813f0a5a0a8c01b8011002e00ec03586a501720d74121865b13aa12ec23e847f0b3a0f4209fc52d088a0a8c17d813700ce019401b8011002e00ec034806b0d3e1d5439c8737054a452429e833106020f3405c853506ba090c4ea8557027e250c2b4897e827f11143aa813e8a6b1114151806500d613fc2cd8415097611fa180c2a300ce01ac29e8331088a01a417d87550c6a45a48a4869f00ca00dc01e83cb0972110c1458a0b0602336a145c4450eaa14d42ab813f827e3e94471897b0516459a2dad04b1261155e1518137118e23142ac88ba8a6b0a8c09b88d11246069c4b08791135114b60348067065a111439b813700ce0054034871f05720ddc188830f20fe07447df934b0f71142601c803721ed1116222813f0546019c0328187026e234c01c8037115e439414184759cb6058c6f14445827e1114482835b05b9111609f82c30546019c0328187007200dc03489dd065a0c7c202ce5d02c637921b7c61f0c262732151c13f0eae0a8a17ed229070904fe09f82fd080a1c3c22288730ec60da423a850906de14b47e888a68a1311d4202813700ca01a409f82a505fa00ec83688a710ca142447d4475880a04dc0328069027e0a9417d82fd007632b429a847520da227c432850911e914d617e8405195a0da4387844510e61d8c17d813f1ebe23d429693c7113d111664a82fc880b01a409f806b05f618d409b8065054a0bf401c866713920da4144840513a2174c2228c9517a61c5c4c991a912c215fc4d484ff084625fc4a184b511fe04042448e7c888b0bec4e4813700ca01a409f82a505fa00ec43790ff088a248c83688ad257e23fc284c35705b9111609f866705fa21cc3b1886b1f620da442988ff0a5a4f1c45644058cc20da43498fdf20b242121b7c70f027e0bf448e88fb044f0aac3f0413f85fa0da4113813f0e1e095209fc2fd044e0da409f8255992a21cc3b18fd0827f1c5433782fb027e0bf41b4822703fe08743498137002200544e489d111fe19a42e9869705ba0d5c491821b100a1b7209fc227043a04dc87282fd05060da40ff86930e6200ec43282550e2a0bec33789c913a219a41e0819b0ba61a5c09f89231e6e3ce4200833f0cb9095617e822710ca325443790ff257e0bec4e4422785fa142433782dd044e09549e290110502083449188d90e1e0da418f90c91929095628482fd05ba21ec456870f192a21b44128f9f0eb21f0c44542278a120bf416e822710f622b4155870f0fc1089e17e85090cde404432a93c5050200dc01d8227033e0dbc16e82fb0d2604dc01e853511ea23fc3878c9510de21b43db87ff04aa02a43ac86cb0d9e111446e8b19080a100c47688df0d8611fc47183b30ad6165c3e1903d11cd14d614082fd06de1a4c155901d10a60c7c3f087d10e1a1c543db89d1208e06f436590e28a13019c03585090a6a0d643ac853d0662155c478856511c5155e17e82ab0fc21c3c0d3856512fd0cc60348067065a00e401e892311b20cc44874535915a0bf41b4850910f6)) (q (ReplayFast.packedGroup 6 0x1bfc50183570fe91fbe53c87e514f60dac3fb89ef0fea0d5c501831f0fca29ec38782b907061f743ec88251f324d9c3f747f78fea0d5c501831f0fca29ec293c70f06d2149a3fac7e514f61c3c15c8fad25f60d3c4f78369192a21cc3b181dd1f52280a3f7d08514e91f962fb8a6b0e7a1f923f4d01b030d1f960028a468f930aac19a47c38c1e185c92a8a748f53160c2bc85890b1629845358a551b1628ea2fbc565148d138e3899049104a329c2fb84e30e511e5e37d87ed104a177c395819506320b920d1c3b303451e4620e821d1dde47646fb46dd8d0a080414683650e82045c36e883f27811356351821306ea073c8e084d520d6021c13f478b80ea45d205ac0b5052a2b2a3c1c36520a23ecc8e247338d161a148c343eb84160faa35cd2410f061ae430640f18aa603c408441998106066235dc04101d20f748944597898a165c0084483a702047a0c2c21323820dd40e18184882f0ac4172411784021a141468117273903ae075935b1bfe1432145cceb23160a2a055c7230d421e8c84183cb235207340f780110c5e105c8a9848307fa035c0448f9d0d7619dc0554011a352420c0f781cd07961c8c35087a30e661434572811d026a173400884828e070294053802123591c06040815087eb0fd425a43c58e020f122f0c86320ca4182166c0db054100ce019803110f2227443f870305560b342f043e3939e1e2c1f1893c8f1715a44bb43e38f2e274c387878b13461e444d98035252a262c3d484fd12ee27043ac851d07c6272a3d4c79713a61c3c01987a906b60d6447b84df055644841b287be8f531e2c4d1879113664a544c5879713a61ea426f835711ee1f0618f85891ec11ea6451878b13461e444d9929513161e5c1e889d28f2f1d5c4d987918aca25da3c5c55f12ed178601980350e0617823c3c7490f6500460088c2c895b0044256477b8022206a3aec01117b11cd600891048e670044724470b80222aaa1d2c01107491b6e00890768da7004441d4471802211c213ec01104f91b0e0088c46879300441e446b380224e2a347c0111fc919d600887e8856b004415a4605802218120abc01102ad19b6008908c8cd700443bd4669802247ea317c01122391896008900a872f00441cb4603802242fa2f7c011106117ae0088fae8bb300447ca45cd802242222e5c01120f1170e00890748b7b00447c845b980224012016c011005901e600880788b6b1a348328ae08aeb132c26283d48ac71a9c34f81d08ab31cf47d244eb8e1213aa2abc7230db515563398aba88ff1a6c23f4217811a085a032c48900c90bee37d82fa8073105c01c410d84be043226ac37509a9153e2cd855481fb0af407e45358e1245c2296c70922b90b9638482e485cf1c2417345098e12490a007c587001d0db61b689f689ff1c243cb44eb8562360a0eec7091b0d06c60ee81b0894f1dd4800449f8ca6294a23fc40b133511de338880888e7193c72244578df6385a225d341200d11163e18baa87c71bec44c43d18e2e1c2a1e0c66d0bd50eae37f8efe86df199495743018e1e486a17dc70f25e90036093800c85d700d48a240ff9f7e03fa16dc69b093219c42078fbd101611041cc80012502020c23e8fef23162d2404f84fc81ef0c5c18780f726d109461ab8fac836b19ec80441858022053c32984151ae10076023804d003a11ec2b5818505b6168c20a847d0fca1a6c35081b5119e2644943837310b221b44358873104a3ec43b18251153a247c1ac8fd11155094627e897d13ae19ac4e341b5803a061416d804d008e11ec2d1841508fa1a8434087e5036a15ac1758251119226d44c4875d10de437c38b82fb13620dbc27e88f3044e24641ac8f5511350bee30883c50732110449c8c9d12e5094600e82db009a011c23d85a3082a06d400f806305f6094422042fb8ace1112128c2510e0e0eb2175c01d05b60134023847b0b46105423e86a10df20bac4da82510ace2502175c01d030a0b6c026804708f6168c20a87e5036a0bac4c488c90eba21bc87f86d50da61be402e80190e761f8417d891912720d6496d42fb8daa1b4c37c873b0fc224641ac8a7311350bae0268047003a11ec2b5818505b6168c20a87e505d6159c77a88bc85d71be4128c01d009a011c23d82db0b4610540da84470fca006c00c8f5306020d640a8837d04a2154a16dc2eb05b600747de82fb0ace24d217dc55b05d70b6c00e8fbd133a158449c42db803a3ef416d899d0abe25ca16dc01d0816011c02681b5088e3ef40c2805d0032007c03191ef0e763fa41ac856512de0ed44884185803a26fc0c28fbd05b506164df83ab0b66007417d869b13b61aa446a805f00ba01840318185054a0a2417543ab85f6007434d89db0d52235402f805d00c2061415282891e010bee4df8047009a007423e840b082a252c2ac89ae836b1924326847c803b1d6c00e81b500ba006c00c866f0756252c20783e319e2113c17d84fc875700742b389be803b00740da83d10755005618f801487570eac1e084458aca24ba1f8c1731d710eae1e083f1003a007c031841d0756121c20e805f00ba333c222842d030a3c92222c05f00ba06146f643f1803a0f041f1856712590f8e0da83d1803e018c207867b23d90bee6b9912702a241b47f4401d803a17440da805d003210f47f4842300ba017c0bf801b0b4e) (ReplayFast.packedGroup 6 0x209c4498777086e2f421a2c1810e6e0d1439c936d17421d3443b816891f704d40b4443781062d7c4638ff1086e17c247cc6ad18ae0fec29e813526da06043ad87370e3a4e042ce86a50e72209c22d846c81ef1bd407b488183d641a22aec5790ab91b7633186dc8f9b1c643e646258e3e2202218c6630861094e344825286930d2431240b9808202e247bc70720dd181e39086068d670dd435948f5989e122460840139dfa004c71847a986e21ea21a2c34502a903661b380d8918f020c46348f386fe10123d4c7a9066d23c63a8816891db0d6c91f48e781ae3132471c55b0ace15945f548e19b96058c72548df9b56058c71148c7918e3fa240fc81f0bbd22661b48365153d22164428f128877226421d48dda45646749bc923f11b3102c53742d5a0a6416416a48d59abe4a0446840cf9e0a033c79748d19dae05846f848cd85120a344f448cb9196397a44fced702be39a23bbc7771ba2058c727477782c2057c6dc46af88ea218c357889f0eed224e44988ac9117198433281a2850b233414288d090d3008c0c888688877307460b43f588760fd2431c88b1cd520de41b81a288b7116c7ce412b8256218a469d1a502c646fa468c1a30c2229b2466cadf0c222b72465c15f1d9923262079178918f19fc117865c918b020c7f44299853234ea461c649165523061319036915b22b473248bf846a06ea45ecec91c62059c75748bb9d7238ec0b38ed288234c4c7e643d78886009420883d69173192c32b8440916b0dfc77d48939df21abc44948af85620b9a456c15f1da505ae75f8f3502d63b62453c12f08d9228e3ab8532872301dc1c848a180e201b429c439180e614e211bc3f707223e3a114c2370451227e0b18dec845b026c04e822c904f01641a08826913b08ac11c865c913708b405048998c3e185c60948938eee057c76c415d9cd637cc0ae8ed89117058c6f9413f857604fa442cf0506fe3c82426c28d109922061bb91c690ff0a3414489e090f71ab4603861f16d5203e40781a690f30d9c77e4035806200d40178dc290ef4d0c91c47d38d5a0bc424587d290b349749d948438c3e29fa23cc5cd08f10fa635685d30c5632ba0fac1f518a2068a0b4c3e902d238bc0b98eac8eef1ddc732474b9086216219ec74b067a1bda421c0cf10851dde72d86af1cd504de09b8777242921d67278e4b02ce388a431ce31018a378a1f8ce3b07e23c7242cd2111e7e390a42bc28d051227aa426c28913e9212e51984891479210e0638e3a907701341f68078906f187c3088a7e8257031c0658daa824704ac0918eba90630a3414488768baf175c32586f31c82061a40dc37f1d35205e38f82b1061d076e3388cb883af205c0ed81e503ae3d120edc8171e7a076c7a5481783b2079c0f18f4090233c4c0ec8ef68d870ae4361480f8cce123c2458be489eb1c8428944959c6a3b340b38eb282d30fa40b681691c5908fe27a823e88db203c24a846c901f38bc75681751dad14a62948fba90170a344f348098e12174c391924a8cf3174433c865c854f4f0c3ad423183e208c4153480583ce00c409492588fe3195c328847c896b038c36683fd0969120e12f87f084ff4a0c96c40179f5a470415c821306f61c7c353830f062e09dc13f80170266035424191228c7f1e5431f45e1a49e1abc2f047f5804e008410d47efa6463ecc4dc47e58fca37240af8dde8fcb05840b18e588f870124025830c8f533ecc5e944a18942126c03c40e78082039c895477b80e201dc1504037806e46bc5e24037806e2e0c2458b7e8bef051c50a44258c9e192421245b591f206cc483455d8aee15cc61f445b84d6446432e41a38b6a068c50c845b0682050c2fb8a6b06be1f9453d855d14061c243ac8f5314ee28b4331873b0c9229e4387931110de21c441a87930ef629843d4817b01520dd44f78f4f064212145dc8a3a8ef716d40d18a190aba280c22d83410e123d4c3fa8a2c8abb291c0d18a190b6a116c1a087e514f615a42af8a2d14c229e4500831f0ad63d82249c70905660d5c249445b948e116c2af8a6088b717dc53581a3143216d41af87e514f6228435b85d9258628ec1ab8a550b0a426450188730ec60e0c18f8a7884af1c5c2c487428347068c2fb8a6a83471d643f28a7b14f229dc0d18a550b121c5c3f788730ec621c43c9886b1f6221b44128685065e16d41af81452646280c158837d0f8613440bc83830daa043c18c872915e613a48fc8a74834729dc3f7877b10da209443787fd0f6e1f9453d86850b6a0d7c2ae851914f2291c38786fd0e52183c3e1861713de29d410191a9147602c48bf82570d5e06f40d1845a8abb1c9453b87ef0ef621bc3fe855d14c2163494a92d11b1628b41d980651475157653b87ef10d641f40a58a470aba44245168a3b0fef164c14547f58aba291a3f7c7e514f61a142da835f137229543f785830b1629847de8a3a8fdf16d41af87e517a629ea3bdc7e50f5229ea2daca790ef629543f78a190fca29ec1b2870f076a05142c48a6123763d847e7886d10d621c44398319063e27bc4128fb10f261d8c501833715a605e40bd838505621b540fe810f01520a049b39023061a4c3c53a86eb037a128c2da8a3a8ef717dc53587e514f61c3c3f78a1911421c941da814514c213146c5908705c228ec3bd86910f06280a3f7c7ef14f2))) (q (q (ReplayFast.packedGroup 6 0x113e3aa82e10e6e067c35c81810eee08bc42690b3089e00742d3841b0a8a1d72178c2f1101d1ae635c875b0ea21eaa35cc6b906ba05542a493b9030219bc39d880325320b644ec807123dd1eae3a487810d720d740c092cb0e020b6407980f91d151ae63c081550a9206044bc92cb0d721d6c2cc859b0ea21d340cf85331ede22744bf875b0ea20604934853f11691ae60aa818112f215240cf87550f561ae24bcc19f0cfa25e439b875b13031d243a68f5a92f3067c0aa85490a8e4ee43aa873713021c04040822f003613cc4bc498182aa15240cf87ab0eaa0df40c080d9220125fe78a85b3197925f639285a692f7042c0148436925b199c8db892c91f723ec2e18902889f40e4859844e92f31d742d349059cc6058c6f545afa66616ba47cc90511f23c42300c6d10c022d924bbc5d3082a474a034c06911451a6634c869b0b4925d6392831292e740341e7423d847a170c4648b5e89eb0f2c27a472d8e1e4aa439641d188a238f20c7c18f03a125c633d93a89293252463942f1863e0bc24b7c34106b925b6748815f1dbd25a6106915692cb1b9c37686f10f652136337884c92c73a140b18e0892c34494085806d2199257e70781631d21246674181631c0d213635e819981ba066241dc6bd120519a699392268c533c0c2d88f0483ab3bac77981d51dd9170e117823d0cb90fb64268666874b143c0268668871b1b8c3738510845b110c2e1822c85ff25641c141a5834a05840af8dbc834b37540b18e50820701349c183ed071a20ec81783ad074a18a40d28102806f00dc1b282fe90074b2c3c089088f333b3c0af8e60892319f433d929888d3035c234412381024db47f440438b623c0a020c1231232049c72540078922189c40180430082001c3cc8ec11c9a491c761446988d21f4a4aed1ab1635256e49d893d09121ad24accf9b20a121a67ee8881032502ae2e980aa8b5f462c289418f831e21a217fc2ff0b5d255e0d380a31585255630b861f15cd25161f3876c8233449408591e1023116e643f894485e316e417847d387de12e22dcc5ab0fa6464a2d6cf130b5a3c4209cc4b905d104169018fd9027204142dc4527863e149a20fc70f063e0aac1b2841f24bd1f0e030805f065a1f0a12ac36904a90f8638c83e092a3156c2b28c74929f159c2b28be8929b37bc0b18e668a3f1e0408584cd1f91146e28d851e8c47176c311481f8aca159c5fb44c38cc2207a25bc4c3096d25262b48c04858f0dfc16349479d1a058c706492392463a022bfc9470afe15ec61d49479886161464b494192820dfc76781611bd10c2e1858ec89283250476549439d96057c72e494182c237922dcc317062214fc2dc493f85062962417c9eb15ae2a4c56c83ab15a91e561b4833b206620ba23cc4a108f11ad60028bf682931a440a484070afe1e52200d2a50d6a024c2008c08927b1d6454147958f2a3f84494493b800a30c2056c0ad144924e68568ba2926f043c8f341ed83da0c5a49ac41b0832070c0164931837a3fda497c6450bc1019e3318066925b028c63d429d84260a72495c359049924a61b2933921411d7e3af8cce924f00fc09b492382c6381248fcc270a4230f242cc859096110de3e18436923b16b4782491ba40e19bc33e829e9233048c73349119222398248ac031005e36fa28fcc2f0a3e309a486c90d1229216642c8d7f24ad24565f4852117fd2446711816d1c9d243e13a930f009609f212cc25906f91b4632786550da1243628f851b17e922d678a88b51e11242e30f84fe9213379c0b08ecc920f3ddc26b84d91d2524160938904920703744818f56920b04b47584903a2ae0c5247fc67b19e123ee20784150961121e06e923c85ff0bfc24348f9824a3aea3bdc77b24d523d634e827c91831bec39544b78d0a12dc2a148938f024b2a43bccb318d2147c28d8c92904f0b6c2d345af85fe337a174c5af05d117a62f48f1a896701d425947538d9e3c12105c20b00591ae61be80d91e2918fe07686e085d30ba479845af8b5a16bc79645e98b5a3c622d9cf190b663c5a27cc57b0c7d11ee35e847a89e719cc84544879846121c62c442d800210b42138d0c88f71b1432e44478bd2063c35c440d808e013423d434586d63c8219ec36506d22ab211fc023129101a611f80690d5a067c206423f847e01a4356864327020dec223423f847e13e4321859909e61d441a2423f80d21ab497284470c861c7435387530e6e0cf411f44efa22a4d62223d1c31d8a14f2132c265088d08fe460916d0ea208fc236440d8c5a4db4851853c85ff13bc47a848b17cd099620682fe84b30964132865c8d5f05bc71b44ef891e23d21f4cff906b90e860d380a317d9059e71c8eb702ce3b42142c40b222905ae2628fc880d301a432b86ad02d60e843ad416b80d21ab43ad81810ba205ac9c083e882d701a4356819f0eb606043a8916d00020e642e986ad0ba218ac328865702d613bc4c7853d00e604ec0a085d682d7174c35685d10c56194432b835d06f213bc4c7853d026a4a5c0b582850ab6215a277c6ad0ba20fa662b83e880d301a4356833d898a1d6c39b83a3067a13ba21bc6d3062108fe38e823e80d3190c38e818111f201a421b882702aa21dc3579015028204d431248778102054c39b8058904f224c3bb9015250223ea21bc06926da1ab43a787370e72) (ReplayFast.packedGroup 6 0xc4c0e4901b0112093c2d385a308ee02140fa4089800201d41cc85d70ba20fec09d807901ba07d200ec181003900d644c8ab906c22e2a00ec0f100ea00d400e923f01121d240524089811203c400e923f006a01d41ab87390eee0b5c16982df00ea1d6c91f8777026e360495e41379b020862044c07501121d2401a80f1003a48fc052c7510eaa04da044c0f1003a48fc01a80750e121d6c39c8777008e168c2d382f1082a022405288f52401007603a835700ea0ac400e8751006a01d40b5870907b2140c0b441378e121ddc16b936f0c5a04da00ec07501e205ac39c875b043620ec01a81910e1200742d28699048e020c28083c7056906462628190848f169434c847f16a5086e39c816b006a01d43bb82d705a60b7c6c080750eb64af410cc70906fa108c39289750efe1694814804b04d21c2a0b5c07506ae05aa0c8cfc9010905ae0788739006a01d4384816b0e9a1d243a8875503220b5c9b7806d0c5a231409b419181e205ac3a887490e9a1ce401a80750e121ddc4818b53010615047f488c900ba01b4220865d26fa06442d087cb08fa0ad443086f7099e009c8da821a83230b8448782b50436064418b416b81e21ce401a80750eb6168c2d384150d360b6c2a98b53099a1ddc16b810700be23d41be933d026f2504185403580ea0d5c10c80f100ea1c2401a9281010e14cc1ab87391ed608fc4c0875b05e2086c13591010c7a25341b58876806b01d438483570e7226043ad816b00ea0d5c39c870913021d6c07880352532209c0aa403580ea0d5c39c80f10a6601d438489810eb6055411f93b90b4e0bc42a482db0d360234370821b01e601641258041006a04dc12c80ee826f2d94300930b0da100d622688df007e1b3c3648465093a04ac23a8863120a0ea40f283df006a04dc00485f501de403c6f0416b82d60bc211ec71f20450866211815483330ac43f48816814b196c052855282d71954327863e8217146c48f40f186b601d2052c6ed26dd01d603a80f1014a174c32585d10de61964328810b06a20d340b5879b05b22764038806f0c624d520b5c19f0149042e05286590de603c403a819f020a0d4c3a880a501e2067c082903900020e64328875b0b4a076c45f80a71eae2ea470e410580020e6494c89d911710296052810501e2042c03a8105095e0296052807506b203c439b87390e9a1d243a880831fd201b490182b9207e1892052c075020a03c41ac87370e721d6c41d801d014a05ac23f87690686180c28085a2814b02945a9819904321a6426282f083332d4c042869882d716940b585a6831f1d2402c4123831e0c4a082c0f10922060404080752502066411e875b0e761ba49a9874d1ef63f0c22782d9024601b408285b3082508f61ac92990cf61d6c39b874d0e920e8a0ccc0f100ea19bc3aa8199047a036c3cd86cf0d7e0a6c14e843f089508f60cc823d0eaa19bc39d86e909fa06040a180f100ea091c7e18fab13b2048c23b8494848f066411e87550302050c0788075069621343b485a5178611cc12381230b65091e0c0866f00ea03c427e873b013a41b421b85b2833308f43aa866f0e761ba437184fd0302050c07880752532121c91e915f048e036c9b682ed0332155434d84958b6611ce0d380a31896255c615870f064108f63aa80f100ea0d641a392990ed219bc178823d0b49113e4ec8487041a0c52225d0c5088215242d24437810245f498b802b004e4ccc047889a833319cc3eb84a7004e142402c410581e646cc2cc815281e301d40cc80f10de619643288353030243f47ec91c106ee04143ad819f20724bcc2d1824f224a4cf470e41058bf619a2078c4371fb2112c03a80f10eb61d240828624889703c49a94437833206043bb40f18eaa03c403a819905720d4432a864f238206048f18fd9224a01b47ce849481e3066403a81810cde1ddc39b84370b46169c178841501e110de4b291e485e3168c85785a681e3180c02f80f0833306040cc82f083db07b41884413853e1ef400942f18302224c03a82f10eb61d2439c87370e9a0e8e02c8f67011f023c2a4815285e31d54337807506820d1c0c082f121724a4c34c85a51ece06842e680f301da03ba178c0750cde15247b3869b0b4e08f639b870483331e04650413f8ed61de405940ef91be44040b988e080eb01d4077835d0d72042e0c08961119503be03a835d047901d60c0813f1a9e06647ec867d05e201d43ad87510e9a1d24041810512f501d6178867d03320e8c3aa86990b4616940419125021601d4036802901de02843b4840b24fe126423991ef0a010e8e0cc810b00424494036813f0d720bc47e380a085e304fc11ec6b9030224220ccc13f0d720604465413f833e1cdc11e87af047a0e8c39b867d033e1ae40c08777046a08ec11788dd08261d443a4874d0eaa4e040cc88ad086e012428181590dee250c09f82f0886f06040b444138cfa067c3ad85a50d321d7c426876909e6020c3eb8b5f082601c4037936d089617c43188721210610dc9418674886f420c27a81cd0c5d08f61d18737033e168c3c3819f0cfa1d340c086b90eee020c2e187490ea20e8c39b85a1047a104c036920326fa10da1d1c737033e1ae40c0844f0eb60e8c3a4874d0b361ecc3bb88fb047a22b404e920305e2250a227c737033e1ae43aa844f0f661bb42a9841512f9)) (q (ReplayFast.packedGroup 6 0x11743464395851a3f4c3ec8fa91465076e1468395141a076c227849b068a0ed4514449b8d0a27ec1558145076a13444948a290e2a15ac2c584c5145e00445114395851a076c227828913ca3eb4512855f145209e639b819083b709e41468a0d051a076c511906110d60d94439876310e21e4c7d885850d0a0a244f2814507062b4c494817906321914154810f15e617845174279851a076c511906110de191c146828913ca13545178b051465076e146849d0512279414084a3145228ac20a858f0d5213847dd86e70dea1bb426686b7094a0544043821503b609e47ea849b039e0e52252c889014d128e146828913ca1aa4140857b108213e44388a0d0f260dac0a3817b0152444a24ec28d0aca289224acb131f422fd2248c60f0c2e2c42227c4911802113c5ff870f0eb22ff47aa836b144e4c4443987631f5210f458a44918eae113e4a78bf88183456c22780c0890f47cc86e44839d8a49aa240c3190e590dbe1b7847f832a23da23ec8a7113d083e10784ab15de187c578420f95d62554574420b841e082a23dc4fd231510e621c8433049d11de2c0858318b511ce0a28147177d11965e38edd223508de11b85830b12325a0fac48103ea160c240445f8d42454c96783cb0dae13242e6445b90ae22c2227c08b049d112e144880a87831c1c39183c0888b432498844418e1e3d52033c58b00cd10fe1af913483e301bc0f88fb88377379c0dd8efa848f4ee412344378b162f920b8c58902e107d62c581f48103035c891400180020202044c001011110d60008f66885b00042e144238002246a209c00110b10ffe0008e8687b3000444e43c78002240a1dfc00108f50ebe00087b08747000437043a18002231a1b8c00126f90d860008b5e86a7000422d4229800208a213fc00104fd0d3600084828697000421f40b7800202da0d0c00103410d260008cb485e7000417940ff800203fa1a2c00108450d0e000845e864f0004291431780023d4204cc00101310c560008774859f0004167430b8002128a182c00121250bc6000930c8107000404142eb80024d8216fc00126b10166000805885b3000497642d78002142a169c00106090ad60008fbe854f0004931429d80023da214dc00106290a66000834884db00047ce426b800217aa134c001206109660009056849f000432e424980021bda123c025005610642de41c983923c5211bcccb0afa32c210dc7110646187439542198b06051c8b741f58b1230ca0f3d37922b640dc12441e18e22078206ad0370002035427741e18d06225a0e4c1c91e35076e20a8ad0839305dc71a419f972e12245c441718b1630f20b6c19f02da05c40bb8e2e82db067c76b816d1c7d067e79086af1d9d06460008704831f00042e18b5282d715ec25b415983c2188a0a0c6930f2904ee2d58876826b15e41a240a78dda029a093c75712790156344805481ef1bb407b41058dce08da004c03f001102e627380b881bf049c35d40a7899a1aca02ac3612069002e1b887ee800300040c0800a8003015400580010732171c45c40558016171400585d10ba6067c3ac85c723b218ac0b5800b1a26058c0b08d2d246e3512005c0010732029c45c805507f6037c6cc8001020a358402a8399014e22e41fd841d01be195c32585d30baa348429e84dd0242050409a813b1a9a002c0ed81e705d625cc6aa410580020e6408280a781be029c2e885d302b1029e02a80df22fa307c6b0405581be17442e980a700aa15940008399031e0efc06f85d30ba2029c02a88fd0c961754372813b094a076c1e7819f0e76276481c934901be1bac378801d0ab614342228d5a831f037c2e985d1014e056602a85670aca063a053cd6100020e640538105a6a222e2053d35101be23f41d0842d1752029a06fc0010732195c37885d10c96174c0cf87590eae18ac06f81c90b7617042a68d6102b204ec26b81051b4207d40c8929b077e12a42f1857f16f60a343168d4a83eb15a409d41c98eb24cfc09d8001073222e42b4819082d700041cc88b90276064426b816a8323174c2e8843b182a12ac60d418f8ba2174c66b416b884e366a0abc2a7053d038e07183fb02ad05662e885d3034612ac4218a7c827717442e98a1b0ba2174c52f41379b0211b2082c00109ae137469540f189ae435a053c19f014d0296031805d0975022600e808100ea1c246c08159115d0216079870081030294042928111e201d400e80810e121d243a880590a5a151c044408181021c240c7815080ab069c051805481bb006c02f8106814b007421a8074810b007448480750e1200744dd92cb010a359411e408982aa48ec8134085803a01d43848751137500760c0801d010a022430a8d3b02be0eba044c01d010a3604650408580ea021416b801d033e328447681050531021603a801d010a1bac9a99022810b1d5400e80010732195c3258075010a022416b86cf088222fc6504089803a0c9c042c01d00020e6432886570ba2192c2e98075033e021416b8ca101123874220930300e2029a044c10520721bac32b86f10c96174c2ea8f5701ba12644b98fe90b3e0064289917d028212b2042c075003a0d5c32880851c3a1bac37886f30ba2408c189837d04da42ec0f787f10f6a169c1ff8512810b007403a819f06ae4d443758075204600041cc86eb0de21bcc2e8837d1202) (q (ReplayFast.packedGroup 6 0x23a21b9c5bb04890b3e12285910432006400d8153008e01244788245848a0dcc02f805d008e01240bf82ce848b0dcc122840d080210242e383ba88132c24122440180320914206801b008e01240a985c708d90dce122804d008e012402f805d003600641b9854f08450dce00c805d009a09141b98465009210042878409126615a44b54409809a0064122805d06e611942c4894b0ad2260a1b9c245009a0124200850f00020dcc20485890ae626fa204c9890af22662122c0470092091410c82cf877611b2122c04d009210042878245059e012400c801b00be01740238151081110960a38145122d10065388401084a017c03192950a71109602f805d0036006402380490847054c204c17d08d9100610c805f0036041c00c8049008e017405088d2848b09144b3858713310eee00d801902a2011c0248f1b06824bba000c01b077600640a8805d00be05f402380490eb2000423643bb8cde1f543e1805f00360424337804b0092018419682b906261b8c1dd83410e750eee02e805f02fa1ddc02f805d00c2018c0cb896906b20d421dcc67b022d0de641888ab0506233a0e1c37903850b3e38f83770771070e0e18425059d04563c2879f24ce04521dcc2b921a90ede427870f090d059e02680470092059a0f7c68716c502ae38792c9262100468d4908303de1c8435087a323aa004405584c90a6211e209fd1a9210607bc09f811b0942117a1cac93f15990e4e48e8f0286e7011c026840d164602920f2c6631e524ac4377400f89122d845e0806503ca0eec00741a79686069c2af8b5c83a31f444378c88834f2d0c28a85690aca2c840d392950eae1d645a88b7d0cce1c5c2c4836b0d0a3d5439f8373141221c43ec879303a245549748a010dea1bb4266814306b20e8c0bc8ef50706043c54d8319062209bc18941d1968615940d3875716fa1d6433386850ad22c8494a8b510b121c5c39f886d0ffe147c28a85bf0b6e16ec2c790b511fe2ccc8a588dd2206136481e81d11e59045e3428665051a08043a08117107e10021b9cf991fa60dcc7f98b0c86e7468484b8a9b09aa2dd21b7cccd188a0dac8ed886b10e63ec43b18385051a299c1ac843d177a0b2c5ae433f81920334717922b1ba10c160a287a8856f005c82e42a78ea23c7201cc083007107fe0ff8110853310d41d1426384c6108a143c8d508f909ee1ab87c70cfa45048ac90b9053102ae84d80aa84ef0f9c096876e84d700941c9889a84af4de4153923e818b031471f421f8cde026210cc05f00ba05f20f3c6a90d4640ba051c0a3034d077630b8611179d028e05180c083b70c941c141cb86ca1c3c47588ef13fe05145c28a9311b22ca434882870b16201c82e886f10e23d8415482af03c6191c3c98319064a05e40bd810f018e2bcc5ac81cb05262c1426d41cb876e186c8fc418f8b124b7c292414b87f6491209fc049221903060608c7f027e2e7c0a58ac30396291414183770eaa0a7c0c741cb818231fc09f903b173d063e0a58ac3030221e2060c18f018231ac0a58ac306e606040ed418f831e31ec09f8b9f037719bc3ea41a186620774249418f818231ac2c1814b1dea2b0a060d0db018204fc5cf867105b61f546158b3b034e162c7b240c1827e2e7c060841521b61a6c1828bed148a025c0a58ac306e604fc5cf8181050606ec337818f049e0cfc6f440c197da052c56186931856162c0588403018231ec24484590ffa320a060cc2b0b16030459d813f173e0acc0a58ac3185602c41ab934f0302022471f40c197da30ac201814b158602c42c58731027e2e7c31b82c3034221bc0608c790b9e3fd4522835903ce01d472340c18cde0b0c615814b158604fc5cf86370d2e01d40608d1d1fea29141ac8e468343052c56191a30e1e069a0a5c1cb18f619bc09f8b9f0132052c0d08c7f06d606040c28c6b03b701d410c41cb827e2e7c0e58359148a068463f8f550e2a135463c41cb827e3eb45cf41a1829601d49e1414b827e09445cf413f827e052c3ad413f827e2cec21e81a102964d4c522814b18f606841468363003a3d34316902d1e2906869e18ac3029602ec63d414b8c7204fc59d818101120ed4635834518be16241e88f1b06b6291209fc363027e1d5463d81a71ebe1bfc18f8ac305961f3c7e988250fb2068209fc363029631fc10f813e829731ac0a58363076a471463f87cf1fa620943ec875518f6069c7af86ff063e2b0c0d0c7bb070231e4140828d148a08241bd927c827f42147a18c791856165c12b8c5e8223199414690ff106a0dba043c6630ddd005e146828913ca076c51a86a711120a049e18111141a084c8898017056e470426a8087037a28bc09f844f034228a439c826a83430adc3e68a230e72068209fc0170396084c15b871f111218bc39b82b482230a3414489e503b628d41bd81111aba15645124111851a0a244f281db146a0d8c13b89fb028a0a7425e93c30ad60dec441888705220a3c22780f7037a073c517868304f611342ca859b145628a41ca83b9022220cc4168a32822320643c9854302f205ec2048111027d0e5638c85fd146620cc406856c84f728bc51183bd0f9a28a42a385751dc509de1b1828d03b628d414489e5278615ac1bd871f0d4e0a041ca91c50f92052c0fe86410c8a28a493e827b04ee35746ac8a2f015206f42278a23077a) (ReplayFast.packedGroup 6 0x4214436882503762c4c18f8865226628948a78bee83772fdc05681bb1701080e1b98be904062c4c167827d06f22fdc2bd8f6517e90b3e5f982cf04062c4c1b98be906762fc45f9868b00162e040c2821e837706ec5f94397815a2fda1b9cbf306e62e0405682ce86e72fcc3ac872501820dcc1598709064e238a1b9c37317ee0de63aa8bf286e72c4c19d8bf106d62fd419fc31f21ea421219dcbf304061d545fb80ad17020cec26a8ab286771d545fb8bf50e1e0cec5898c9510da2094794860f17ea1c3c8d4860717bd0cee1678b1317d21f045fa420397e6080c167c75517ed080e33780ad0faa2e02056c0ad04062fc2056c33b059e2fd4309861717de02b45f9420397ea0d9419d82cf0c1e1c3c92a8ab304061a4c113922916263f441bc433b97ea1c3c1b2886d06760dcc55942cf97ea209438783651e522c4c1cb80ad17de230418c86fb067e1c8c15887ed087a289494285df059e06545598187126205021cbcbf50e1e2fcc829886f106a0e5a19fcbf50e1e20947948b1306ca2fc4842886f106a0cfc5f9839782b60de621e8a24867f2fd4412870f015a2fbc460831920922fc434585f9037a1cf41978f2916260ac4167833f0e4a43421b9cbf50e1e0d943e7886d1fe642148288bf10d22073c5ef90830b122fa2167cbf5015a2fbc37d870f104a1cac18c87ff06ca107c58982cf0dbe0ac41b98bf11012060c57983b30a0a043c5f4858909e10dce5fa8825083e2c4c1b2908510d63ec419f8345102a09f219fcbf5015a2fbc37d870f0e5224343ac80c0859f1bec38787310982177425e83af10121c945f88be90d16184c27140ad86ca02b443582ce815b3ec405682cb162502b61e08bf106ca42144358fb101590b3e1e0908517e102b61b280ad17e61a1421e8259144902b654e8fc5015a2aca13ecc73048b08b413e8b3906b6290c12282a104322e748748ac085434f0c3ab801c84fb08645ce8247863e0d8c93082ca848b31d41228a430e1e08645ce836504aa2b048158246848b08b410c8b9d06b6107c59c422d84322e7427e8c6d04fa290c126843d0cfa1be459c8c7305560c7c1168c7506ca1c3c17d87e1048a31c45608195052e1b62116c27d148631cc21e8b39063e08645ce84fd18da1d5c3aa80c118e2198430f8f5f158208b41b183830fbe1f6c41a8fb10d6219043e4427d84fa31d463982a10eaa31c2150c2a10cf62fac1468219173a080427e8c6d08ae0eac214819516721f7c20b83190bd90a8627e8c6d0e7631cc38483ab167109f610c8b9d06ca09f463886dd07722faa13ec4fd18da08645ce866f18e61cec631870916710966100828d05f9091e38791bb20a242143488c6f1852426c62e421998e6086463a870f048e2b0464a88730ec60da412c8fd11485096613e870912550866164827d04b2091c10c8755053e116c77d427d84b2091c560827d18ea0d9c15082c98eae0602150c3771e2909f659c824704fa2b0212cc2471582096463a8357167209f62938c7284b31d5c060824715820d64521801d050606043aa836718e20a7c03486650c5210ba123c24718ea1d5c1238c7504b209f4353801d211d09f6853827b8eae01d212cc2471d5631d2123c36b09aa31bc38a868b04a22ce463989591f51091615583650f7e0b22116c48f09162fac46c8c2884331c2413d413f8796164c10c813f0a1d08662c9801187960042065cf05019637c210bc3591f59082e1a285a683ab14cc17441c38cf60e8c97440018002082a0cbc001048d05fe000845e81c700040714167800208b2084c0011471041e00082168123000404840dd80021cd2053c0010db5029600086d2811f00042384079800209f2031c0010d85018600080a680bf0004347405d80021812026c00121a5012e000866c80930004335404780020e5a016c0010c05007e00085ee803700042ec40198002172a00ac0010b79004e000802c800f01e4000c00100be0174026801b0032011c024806100c60914003817f009603740e18013097211ac23080a50a9e09640a982a106f222f2009c04b01ba070c02f805d000e05fc00080470092018400a82a1003e0de4009401581ba09143a8804b041a037402f805d000e05fc122801b0032011c02481692282023c08480151136333c3a6834a81bb001c000875a8097006c00c815100be0174003817f008e01240b4801f848a001c0009352800f091402f801b0032011c0248219000e16dc00f81510096041c43a404b809a01240af9130803f086402f805d0036006402582450b76086402f801b011e037402f805d003e01840318ccf032e47bc49540dd820e005600d80190eee054402380490eee4b2c1a080ee800f086402f805d003600641b98015000e012e15f84931fd204243bb400786e600541dd841d0432059c024804711760f6c0b4835f059e16ac122805f00ba012c00c806100c60fc42c68593084a03743bb88751196065c018809f1fe2087421e8ead1c5e0cfc0ea832d142e114400343f1848a15ac00089991322265448986850e1e213c7eb886b111e3ec421e932311d10eee10c805f00ba006c00c80a1020e1dda00ac219048a000400d8019008e01240a890b90b1a163c4a98991002a24cc24483f106823c5a00ac2452172163c2c68953003600640a8821900be013402380610cf61f544ca832d002a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab42398123273201cc06c817d1d9d00d624b8971087a1ab433e85291ea602d401a4123984a0df40aa828b028e036489f40b58dd21b8c04d809d081623641068351036a3f340a991ef01e601dc29f8ec5024500d67a986e90dc613f433e8529087a055414585bf11964cec7ec8138804710f40f7867d00460d6410682b906a22dc40f980350f8e4c5c495403580460d6433e85290c85008e0f786ad0cfa4cec09e86e30dd21c1c29f9203258a3fec0118035041243b4185843b02aa057201ac37d006a4402011d2031ff6237491e80a106c202d401180210d420df40f6816d0266047c2c98074827b07bc33e813d11ba02d41be9203247a3fec0b4813302d205b49a582f2816b1aa41b0829519ca02d209ec1ef267619f410182090d520c2c0aa813d0eed02d635480b4827b04f47fd8d6901a63394565420386fa00d49b2910083ff27b412641ef8d5a1d6c0f781ff087a0dac33e81a70e1e4c444358fb104062bec0a283b5170a3e4c58b8a8b03fa0c2a101c67d06b208348a7895c83ff0b0c33e81ff06b2083429482c100860404741831f0abe30120ffc1ef0d0a052c5c483b50016113c6c58c0483df07bc35a8c1083df1ab47d341bb85ea105a0d5d1c310d24104440876525fe0c4c1e4811e83331a1c26141879682107c5d1413986260c44176837d04120974120411783060df2060c725075d01a605686ad0086045c0c38199027240ec225829f0eae030403a8181071e01a41c94139833206ac3ed8fb103762a7409c8ba483772a8c1658a8e827306640d587db1f621f744128a9d15fe0c7c37f87bb09be1d5c34f8aff063e1ab4060807503023e847c6814917363a8417a92030a7e420c09c41ab83562a8c5d28aff06ce3ea20d5c36310460e0c547831f158d066613d93c2830f324c8fe8b45063e091c5d38187191a1a0c30b87bb10ba217c41a876320ce3ea421f8a4e830f324c39184d515921a2414488230fbe061c52781570e0e321c3308c20830f1edc1b3883d176e1a84618415786b23d4a0a4cf0900d216b208bc0ad008610f4384811706ae3d4a08bc67b022e2e9c5d28a110eae199414680c102921f7c87f883503de277c5c684df0d4a1c6c80481fd044606540ab8aa305620a8418b415786ce094a0a4ca11051a4f1c1c3835f06321c7c15884eb102e08f400e82a11b021ee40d58198822f1c2408b87570fe6293a08bc6ad0cf603043ad855b04fa40942078f5311460074974854d099a060414c82e90d4a1a9c209844b072502b6356873d0eb6010c0568157022e1c3c2208187087a2bfc1b2931110d63ec40dd8a8f11b22c94342814904fa41740a2929516aa3e4c59b892f167d06ee387905e830f1c3c342867b14220d94988886b1f62061c1da905d028a09f47c9840f252a07f4322824f14820c2c3518a370bc229220c3c70f0d0a112c82e41178cf6069c5d2843d022e29320abc0430cf60dac0a58ba5022e29340ab8ac7044e214c38a93870e8a322c54a929510e630bc5eb827c82af055c64583cd2109055e46c8c2f16aa052413e40ad8d0a02b405880ad0d0a0dac82e838509f64e1c3ec8c8b152a3e648ed8c2e815b02b4144828d02ae293410b8ac682af19ec3ea828d05120dac98888730ec63ea44fe8a8f167a08241ac91aa815b19ec3ea914f015a0a344fe8a4d02970dac98881119f363ea2056c4fd229e1a140a580ad022221bc73c8ac709aa322c38a8f54822319ec3ea84fd0d0a453c0a580ad0cca1c1c87f88350222056c82788f703fa183c242819503d244ec110809312e249941eb8157158e0dd483541578d0a02c2056c68503fe02b20a5ca4d01631c3c82e40ad8fbe208a021c1bb00862fdc0568ab302962e040588a2517ea32b44328bef06622c4a058c04317ee02b45598369037602c49888bf48163052c5c08359041a19f40218bf7015a2acc1b481bb01622fbc8d58bf4816321cc3b1814b1702010c5fb80ad15660da40dd828906aa2c4c7a38bf4815b010c5fb8157037602b40588665042e2892056c1bb00862fdc42480ad0ec62e047d68359002e0dac1c24157815a2e02058c14b01622e020a5c043072d02c60dd804317ee1a1410982b906ea3f0c95982b70e2a2fc2021c7570406010c060890d17ea2fa40dd88a30d5a15cc0a5831f1626061c9a9837b156602c414481571ec5061e15887090e3e08f4097827f06e222bc0c38d8500da08c20a5c1bb0d5a010c45180c1121a080c788814b22ee3d7400b8f4884071c7c18c8043018224340dd86ad17d2228c2b9814b002e080c384832b06520dc40c08f311e064d4c9c99116840720e42838f02829703040218be920762e041b180b10f5a1252058c0c100862434451835b03023c62021c0430eae0302021c1bb0b561ab40218bdf0962122c2bb81811e5e16642ad827c8087010c3fd8ab28087010c0588bdf17ea052c26288e282974e041bb829d17022a14589404383760a2412586ad04062f7c9c0859d0d4a16ac02182cf0f16052c88584830725098e06b8352808716ac13181810b563c147188571008609f49b684c5226e3eda131c5ab23863b1481682630a7a38f42d88e3e859f16ac16791c3205a098c71d42cf8b56060478042038b561ab4226848b0962080c78091d71c85080e8e1902d206e38ea0ddc37904062acc5fb836906762fc45fa80ad1702) (ReplayFast.packedGroup 6 0x135494981af00e64204998830d228e0c3a020c61f051a198422b819505ca0c641c087df106a2884214403b88160d22015c6fd0dfe1bec59e40298ae62e6a011c05b1775007e0118aaf003e2a943898757087a1d6455889e31eaa2ab2011c0230eae2ac2011c01f154a2abc544831f031e2a8a00fc01f1562008c3ab8aa88047007c5588755155a2a8c55785210b56007c558871d00462a2403a831f0202060408c81491d42399a011c3450ab62a9a00fc02315521d6400f40238b561cf41be8181011204d200fc029003e00ac437802280572abc55684df0c2e20d4557870f0e7a056c4f1843d151207940008a9e80531cf43ad8029154e157c55140298e42008c437801f155a4a548438a9f0ca6019a011d1db003f007c5508aa31b16157c553401f955e2ab4554801f0c2e2a8c2bc83b6803f2aa45508aaf155a138426f87710b2e183c553856f076e2a8a003c14f00b9000620e81370c8610f400080070e4a4a5400f8359041a0afc0ab914f0f8e0b047e685b70dce488c04e803b023a16bc48380ac803f10743218007252a00042b5843d026e007c0da821d02b9007e0d3836b015a2f4c4358fb12646157c5de4007800e00042b5841d026e007c38787150e2e32ac5aa8ef5159d007e00380010c8619f400f85bb19e1007e321800700821ab420e80230056007c000856b026e1a1433e805f029a00a439184df0b76077439f90b510de21b41cc90df0c8e209442880ad190a14ac1e28bac8053001c2078643000200ac356841d0046017c014801f029a0af4079807b0e6e016203dc43d0cfa3d4c37185bb027214fc8f7405f8136027400f843d0cfa05441ac820d226a0ae47d6815705e21aac2dd86e3216a06ac23d906d2482048a00fc40f0cfa3f247e3801f099a132c09e8b34808300ac0008643000e103c2b5843d083a04dc01186ad0cfa0cbc1708b3506ca01040a18fc91f8e007c266813c80831a1420e874710da21ac4128fb1238a069c020861f10f62d543978a96808302b42958695169500ae0008643000e103c2b5843d083a04dc34280230d5a19f4383914f09fa0b8428f85bf0b6e16ec47f90b50102024c04d823b013e237421683a7014a41343a5813d02d6183c2ff80e5099a154c07f8143010a1c3439180410e7e1aac9cc886b04ea074c3c6835f0056069c056810102c900ae342873f10da20940158f29015a14ac580402b8d0a1cfc438879310d63ec4436882510de20d419c83370c761b541558b610e520f9c015852b00d100ae47284db02f1001e000841d004616a2000c41d0046054c0008a01000e07d478d40078c86000400385c109523d4c37386e309fa28040a9843d0a22046408e88cb00764a4c91d9222800f107409b864302a600045008f530dd21be42e48519087a4784015867d09fa14bc132809d0a62001c21e8685004605a44658155007644d441580f306be12044ba402ba3c213f401186ad0cfa22841c888cb00f64a4c7d681b7054a4c1a000c643083a008c0a980010056017a040c22f24e5017e1ac843d02aa017c03d81f511a208bc14d91e10b91017e39281190eee03f404e823b045e0a6c1a585c902ce14bc29882bb0326071c003402b80020d640a98643087a107401186ad00be1c940aa81190eee03f404e809b01a204f42638777013e03f43928737049200ac181811b05a61e6413a80d88057131c01583a50a2e14c42e0810304d501ee0aa81f5113d017e0008153083a008c02f81f5050d017e000835902a900061ac8153087a103c2a687370a3e1bb40008b5501b20df405a4001881e190c2a684cd262619f435687370dea000420e8023261204f459a816b002601ec0a9810525d2020422486ed087a147c1518b790d564e5c1258243088e06b402f812101de09bc469812b0842075c057890511be218c20283df08aa02cc4938779100a36e2077c0ef084211d4479910082d706a41f58c49038e4e6209ec00102790416207854d099a4c4c0008b7925d219f447f90b50b924eec11d83f70722004c0828c490c65054e321867d02a6103c0ff92e90a9a0d642e393bb219d054e32181530b8a171c21e8b6f09fa3d4c20e8137004605a40b681f502d606d62af80ac82d708b40b58b57168e147480c416d8dce1b8c1c6850d0236462c0be809d088505ae0808e9882d3069c05681010abe31142c58e9882a70d64321843d02aa107409b8023043a054c0ae814b0e1e16ac34283b511ae2bf446d8583028e41742af8f61080e0a3c148832502d6171c2e28ee5128a3b9a0aec14b03962c0a0a9c1a706de0dac0a384770abe171c2e28ee51dce0f9c5e9886b10e63ec43b1931f124a24845cb8383070a101c24681e3063a05ac8dc413d813608ec009877f18921aaa09bc643000a01a2099c8d5026e227a091c2ed0c1500d678f84d91cc1008e01a8022816b0b84880809b014a092426681510f3100d6321840b0cfa25c404e809b006a0e8435080b5024623641ac80d912e223740aa837d0cfa102c04e83a10d4208ec21e86ad0e6e04cc9cc807302fa4494767815f122104ce4b883590cfa102c04e83a10d4223641be86ad0c5604cc145856b01b23c8c77a820e826716fc14540b58cfa25c4205809d006a0e84350809b016a048e675858f1b163fbc23240b5806a0d640aa88d906fa1cdc33e8971081602741d086a10476)) (q (ReplayFast.packedGroup 6 0x31c782803d004a012429d8f1a8093015c71f80c70ea5009602b8e3f018e3c1401e80250d8e1b0414b808300fd00960278f13004a092c02b8e3f018e3c14242803d00a2030c03b86a907ea3c9c0e287a7103a012479890ab1899012601e80491e6a1c9c06f8fdd1de1013e02b8e3f018e3c1401e809d00ae38fc0638f0503ee092c01e80491e6a030c32486a90d3a013c79583f51e4e014c0e0818903163bc41198e4080a71e843f3838b01c63cc401e80491e6a014c26b87c5073e08cc2ed8ef0809f1a8c34e86a90caa19240718f31009e030c1f781e7079e0f4c3e9834302123c9c1c484e10b56107473492510bc9009602b80490be61e3c1f7807708ce0f3c0128e3f018e3c1401e80c900ff00f40618fe880ef015c71f80c71e0a027401e4057807a467402b803d00fe030c0508057007a196c12b405781a200f602b80cb1be20314045810d1dee033479781fb1e260a7c12580510ec23bc40c581bf0f4e204c12d8267272601dc01e85ab00923cd4027916b0e4e03c48268f2708720ec2045cdf1018a10f4057878111a900f66f880c5019a3cbc01e80570196022c231846f04523c6a045c4b10cfe035201ecdf1019a3cbc06586cf1be2031401e808b018603347978463017a092c32680cb0ca60d3477b804900a6014423484b111ce3cac3c7841d08663cc4793838b09ae0e7491687ea807b37c40668f2f018a032c01e8091053e126404d4091807a37c40668f2f01961dec02bc0cb1be203343678f2e807b37c40668f2f018a032c125825f04ce096c16f8ef705b242946f880c5019a3cbc2348f2b0196012479a841d087219dc793838b00ae0fec79884d7007a1fac3d281c10312062c65d8ef080af37c406280cd1e5e11a479580490f1e032c79a8051262a113402b924c809301240488f050196031c91f8e3e8123012404880be819f098404e4049809203146f88e3f018e3c14064c2351e35012602480cb233a030c05f80490196032410480cf053609cc44240cf8092032c061931c8193082403f80c901430a6c05040c98d463faa024c0bf019219fc02482eb01a9012605f86cd26d60122064c0bf0d9a01249b584b508c611bc36681f907fa19e431a40bf9e5e03346f880bf0192033c05c826707b208d411c823304b601fc06182852511032605c8f2f019a48fc6f840bf9e5e03346f880cf03f2410436580ce81733cbc0648e3e80fb0d1429940738c1e0774588406f887a232c381890880c7018c50081011ea5018e00e818125d5011e03180470b760222023c0630d8a011c0378535025e3db488c80d7013202fa037c6c50d7a0acc031806f069e098c17b846c80df018c02384211eda446410f84ec80c70acc2e380e115da3f9c173404785661c2403180c103221f1c1a88047077d013633e82bf06b2453c039403f839e0b141f4402fa24a06042df82c902fa03840698f8b00de01340828d69005e00fc6e28e0b1c02057c6ed812102460dfc70c403f82c2058c74a8e551cfa3a24091881a805f04740c085bf0b8a0b240be80e101a6030c7c5806f009a04146b4812b017205840b1842b01fa16ac0178e571d2e39fc091837f1d3900be0178453007e04b41f387e30c4e20040f181d903be1dcc7398e6d00fa08740f440b9823a35a40828f8b00de01340be80c301a60384164812b030216fc2e280b91b7a04a40b78db68253371c0968dbb03c6114c01f85ab0252138409a81771b82048c48a413587ce189c2b48944825346cc0ba8db4817335a40828f8b00de01340be80d301c20b2408e812b030216fc05c80fd834a2464091817712c502e60af8031023a35a40828f8b00de01340be80c301a60384164812b08a600fc0c085c50b5604a405c8dd31bba078c26c83e70eda189c272841d01fa48d46ec40b99ad23e2c037804d02fa034c07082c9030216fc2e280b909b2384c701812306fe386a05ccd69020a3e2c037804d02fa034c07082c9023a04ac0c085bf0172078c6fd812302ee37f205cc1810b7e10440948031023a35a40828f8b00de01340be80c301a60384164812b08a600fc2e285ab026a46cc09b83e70172189c20e842707520b7209bc1810b8a05d46e74135807e16ac27089451c26048c0bb8e1a825706042df806f1f1604ac6d78da71b5a057c6d48db102460dfc6d9412b830216fc0378f8b02c2058c7148e211c4e3894091837f1c5504760c085bf059205f407080d31f1601bc02681051ad244944a389230fca04741638123882245b41a0896f0e6e1d6439c88ff06fa08fc1d4820904860b4431986a320e5048670881631d29047674c81631c29046e2c1845a820b01bc196410380b608da06ec64f0caa040c06e83470391040e3fa83a282031c2403a40ff81fe160c2c48a5081ff29a42be8a5c81fb375c2138dda81e702d45de836304022ad442340ef8e2e417205fc0bf0d3609b206dc8cd0729027606d809c81d31d5c05140078032001a01cc315007103961b1917281bf0f940ac40b78eae256a05ac147268d000e06f80e900061e22059c147028a2eea056c1450bed01be03783f8813f0bac629409d878e02dc115829a813748bc16c409385c24a8a008c01102fd02168ed9033176d004e266801281031bfc1b2831f060101ee3e381a080e708345b887c703e206da033c41d00d1017e13e856100d1017615c91c106ea) (ReplayFast.packedGroup 6 0x1eec10d852b111a45cc0a2905d055a0ce4148863b00b901e640486a3254613341d1841500f100261b2931110e61d8c43688250e1e076c438879310d63ec43ff868514ae0f8c8b9814520ba14ac2c490ad1bf20ab419c8291051e18840bd820702260022013c0ff0abe009c307861724aa298a036c365262221cc3b186fd04960ac44358fb10d0a1c3c0608345097a02b42ee8339055a18ec2af8895112241741c18291051e0c6402e8a6303060b5c579405da62221bc41a86470c2e20b403d80aa807301741b2931110de20d400687390faa10f401180690ac2021c13e8a3700271aa401c801280bb003421e80230c1e185c92a8a48801b0174006800f8eb2020c01e806d1ec9003602e800d06d6003a03fc60f0c2e01fa007c6ff063e111418082890c1e185c20f807e801b0dac98888730ec621bc41a808b0eae000402e87390eb20144411800d003e2bec104830b15fa1244043400da62221cc3b1808b07060c9418c86850e1e4174147829110461d6402888710f2621ac7d8886f106a191c3fe87570002017439c873701ca051436a82a9055a0abc19c804f03fa18ec32280950616155c2da800d001e113c5a68617010d003e2c588350ffa17841f1800f1639003698888710f2621bc3238b27165e162430b81e102f2003405540958eae0df454588b3116e2a442c48179001e043c5468d8d0621022e02e835c8067068c44586fb0c3e00cc1b59311251a33443be82fb10de21ac148828f063e437c7d889f910fa177c13b879d040a06740c6833480bb1cdc011875912560dac197808b0e1e4c4443987630136068c0a586850e721cdc411905d13c20a041ba82132382135402e904d27360254783409ba62221cc3b1886d104a21bc32390df0e1e1bec330861f251a33443be81db1e52177c140829107ce06c443f82c5105a2812045ca0700b73d9402d858314c901b602d85831775008e3878759088201b4011833d0116026c815905081371a4c3998691157a04fc1e88acc811701b4011870f04aa007a011c06d08821c3c3ac802306d6022c04f8b95108a476c43688730ffe1d8c1c18319013a2ec404d84df0eb20ef449c409f88821d6401e408b88821d6401e802300da11043ac808b013b0d145d1855f1775022e03684410eb21aa41b580230e1e1d5c5d88103237621b443888730ffe1e4c3b183830632022c39c8039013602740bd80a900262eec2b08b8719d63fbc199401385c20ffc0098fba813b050c35b80b281370ac4404818315e612f449b408b85621c2427e873b05ce2f3432f8d8109fe2bcc25584de8047008c03684410eb20dac19f8082804701b42208759010600f41b5870f09be49543078f2910aa3e648dd93850045020e01e8b0a80db11043ac806d0106094419784d516e63d9402d85831985020e197808b01062a6418f836b21ea023a041c08b043a1c3c43286930105022e15c832f043a1c3c19887d506ae13dc324865f0cf60d7c045808f10de13fc87f860f0122306c5bb8aee81231c8c30483f30375023e3878c952376016c2c18ad6811708745748ce302821c8c0de83f30c1a18249bb82e480db0ae4220821d0e1e1d64345806d053e022c19887d506ae13dc32f867b06be414443790ff0be618ac04784ab041e2ddc60a408f9eb213fc1418ae881170874345832f0e1e020c7b2905d00b6046a041c5b920b901b63458441043a1c3c3ac82511f5a1cdc39c80830c1e01b4603831f06d60bfa036cfad0e721cdc1288759209a01760f491c104260dd47d6805d0322053403682311e0d01b603692031041020e8e0814304260dd4197821d01060a04045805d00b60dac84b885b10e206f43c9853704e9022e2f9862b06d6216c0de82751e0e034c79140838d1602c2030c061030a153203fcb11003d01ee5b081bf0f4a09da03bc35700f5016603b83ab1779009e427886f10da20d4412815b10510086013802100b2005203bc3632575015e37a82bb01f2023a028c053076a014c3ab856100a2000457d40518eae0142029c75716b6000458b856904f90146000804c80931d5c541403d824e012421e83b5007a29941b183d11f8a325c3a28873210a476c661813f188500f6093870f009210f4028870906c60d1401e873b00a60f447e2874510e642148dd905119522d9c3408809082a1adc266829880a71c3c1b188a5115229642c4818f028a1d0c1918325170a21b443888730ffe20943c98763215a14ac0bd838507be031c149403d8eae19ec0248345024e10f402885690079014652583b5048a0d141e88c648093049c197804909a6061a024c757024e2d0402486e30dce1ba4383873700a20ed45ad405196da2d041b2832f1f762cc47a1858b10de21b432387ff00a22d3c94a858d163e03ac1cd8f7880a3162c0c79045215a37e418c8b730766043c08b831080931bf43878365065e05141da8b8516b62a6417080490552013c5a783d10a3a162450387430cfa0824436830b0ffe2cc495183e116e5013e3928326809312fc4038b4f1b162cc201ec44f14620f446114025807a009446e80b8804b013c02480251dee00f406180770c92195404f8e3f018e3c140f582a4809f013c0128ef7007a08240288e3f018e033c782405184e20a6c9bc404f8092009477b803d009e38fc0638f0503d6033c166404fa47e00f2012c0571c7e))) (q (q (ReplayFast.packedGroup 6 0xe1c3ef883521fe199404b82250442190423f400b80020024002875709fa002c033800d087a13dc159835f190e010c0208a4e801b1d5c00080050016019c27e8009190e2d14015805f0c3e0eac00d8a4f0cfa08342948b71127602dc0ca819880171d6400080488013000400287571925000600587590012199c000828d06d63f048ed400b86d61d64004866700020a34006800b0e721cdc3428f550e1a1c5438b83850fbe1f6441a8f99209e2f4c9bf84850ad60044013856b056a064426681711956012c4bb40118e2e311464c801100d50006006800b0e721cdc00087590012199c3428a1f002628f400b83ed13ea41740178ef4802f00ec1098a3306161584533401386d6162c8ed8ef510de21c443989f50c8e1e4c3b191c106ea0ae426a83850706050c53f8281063205ec0bc80a9021e09d418881bd0e4a1a3452d400d80161cdc00087590012199c1b2801f0066004c006909f20a5004e01987590012000401183ed0cce002c00f873903fa19141858a3d0026103c94a824f14b61a8c2f08a7e802700243ac86670016004c00f800100460fb4019873903fa0c2c51e864506ca1cdc3428a331096162c0e887f9106a005c21840338eb200240008667003e0ed453340238eb20024333800b003e0d9439b800100463e648298bd3005f00342c18a6680470d9482d401f86ca1a1412c401386ca1d6400486670d0a004c00f820105f9007e0008009076a299c00987590cce222c1b2800b0e6e003482982d510e6183c41b876324aa0db44fa4013876a0d94197800b0e721cdc00087590012199c14683ed0346299c006905310de007c009828d14b6191c51e8bcb012629fa00fd2c30b1a003e02b804e801b1c5438b8a7f14b6282c961858d00ad002e3ac80010012199c005800d0a521adc2c78d8b0cf64a6400780171c2a15a42c48c66802f15a4992400f8d0a005c077844e801b00043ac80090cce00340d387091ea6003c5338c05051a01dc079400d80161d6427e80010012199c161800d00ce003c65f8a67180a01640cd87c703721e42007c36b0d0a4dfc43987630ac2005c1c2400d80021d6400486670abe252453387f717aa3d52005c75909fa00040048667001610747a980690e12069c2af800d197e31145338059010a3eb4417400d9ea61c24500851f0bcd002e00587590002002433387f3146615a4526400b8eb20024000800b0cce0dac1c287d91f322f4c00784368017199c14683ed1f5a287a000c7590012199c3ab843d0cfa069c000800d001614a400f800f086e2e2477a8fad156d003e011858b001d008e77a8569158e3eb45d2401f8556008c182400b86b21cdc00687570eb200243338001087a069c33e868506d6002c5c4802707863bd4437887110e6007c3fc87fd106a1e4c3b1820907060e14185831b05222e5c0cf808708060194039843102c22e5c1408925124216ac0bc817b024a02a401f84df0c3232142f080f501ce1c942c6811922d63a92013c58b0b122e5c6c58bb2801700243ac8667087a00343ab8001034e1a14155800b017605144948023082a362c5378ace8047162c21b800f8ad230ba006c7570eb200243338001087a069c342800d06b202d40078bbd0556002c3c18929193201ac2c5813f1889003e1da8561171100360048759049a1ba437184fd0eae199c000843d0cfa013405a81551d9a4d940178131027100260118009004e1d6412686e9001a10f4007832f1f863eb41af8111011d009e3ac8009004619f421e800d0e1e2d0404182bf02863eb454c83210abe2cc42948052804700343ac800909fa008c38781a3004e287401989f3192a21b401a8a070faa13dc15986490cbe1e5c30780911efd00d6011800d0eb2009c02d40339f5a2872013c759007a003600484fd004600340138365262221bc86f81a30c3e1bec44585df032a0bec18c832f082e00ca013c00d06ca4c4443788350eae1d6400484fd087a19f40008027041246ac01a8081163601440438529165900d6307861724aa2dac2698c80804f00240068365262221cc3b184fd0e1e009c30f803509a6089c5624035887a208c54b40278eae002427e800d087a19f4000824d0df21ba43718365065e0c0418c813906fa36044af896d05c63c52006c009001a0934374867d087a13f43ab8001004e3eb41068fc306be01348d593110a5221bc41a814b152e2cb47ba8b1a804f009c0a58b06804f32b400f820906d646aa006c00909fa008c0d1800d06d6026c019400d801213f401181a311161c2439d864f0e1e0ac4485884f26224aac507400980461d6439c800d087a1f540048a1d141e213c4368ef5104a01fc0138a15068a284c2958a10804f1d6439c800d0faa008c21e8009143a15840da40098eb200f4006843d004600240138365262221cc3b1836d13cd009e1b2931110e61d8c85b87590eae003421e83650d0a4c4443787b710e61d8c004870f0e721f5401382b10e6e008c01c81bd00aa27c43918365076a41741be845b204609a41a28d8104fe326c01a403986fa0c3c391882313e1009e37e82b1262221b4412886f0c8e185c41687bb0a5602ac0de83190a320a7c1be830f061a1c946c080db1e1500261b2931110d63ec4436882510de191c3428757001a1ce43ea843d0e6e008c387824b00721bf4036802705c201e400486170366) (ReplayFast.packedGroup 5 0x42c8ed88710f26000c1ab804705d1000e002800103023c843378709002e065c1be869d25460f547958003075e00442a5813280073cc41ee80451e420df4125802505f20c1c184881111f23bdc75e800309d23b5c0bd8115074602a43b380ed006246fa005c5330aba002a008c69d0042093c1d1821504220052003c5670aca010a002c007000a000400e4007800e1c2400280010022151c14e89ba802300040c080070e123d4c037400f802e00041054007800a000403a4005800e003c053835f25f644d47da8017000a19bc00c8099225e00040c080dc801f00040c0800501461d5400b800f00220d14299855d06d6002e09d8f30800b0004002800b002e001c50080370026006c011c0010145006e0008181002e2804258855d1e5d004e002800b068a004a005c001002e001c500835f0016060400d8d5d00463a849b6917d054a22d2011c001002e280425880a303020ba200dc0010302028c25881d4801700040c0800100fa001c00080a3002e280425882e8800b001c1c78004800f0d7c00b800b0dce1bb400380230ca6006c7c680d8804700040c0835f0016001c26280f70aa2007e2628001014614cc2668017047e0544174808d0e720efc14c875b24ba158a003c4c50002028c29980f709961b9c00b835721620d641a38007030207a42a582e9039a1ce44ec83bf086a4e6c258849f118601c41d6400b8a9a000400f835f004603640518017216244bc0c0814d04f2005c2ae8737081e005c0008e3f02e63af4005811f09660ba2011d0911f19007e9e18061002e0004007801110120d140c0819701460f542ae836b1e560d8c5cc84df077a2ed200dc65b0ca6106c20c82ef014a24d42668248802f005c00280010302006c20a866f0d3602248b0401b8002060400d8415000219bc34d824f011200b498981068037001400bc59b20263dcc2668fbd000214cc05184150b361544352818107461ce42f44013801e00461b58363161d003e004836b06c62f72005c00f1935002600080a3000206041618075001215942ad8567001604cc006800100ea08640218781204a2804057853306b22764174400d80020604099815500861e0420780af0a9a03ec380400b801215dc2b9800b0ace156c2b2827d0086409412380288017159c2ad856500020b0c03a82190086409450092e9184e0d0443340098586000400480750002207c4a8875b05b62de409d855d00c500262bc8f64800b1d6c000c759000201240058009000200143ab800d149e2e9c21e824716890036000800b000a1d5c3f98ba68017002400080050eb21d5c005835906ae32445a28069149e0c7c1d5828d147e)) (q (ReplayFast.packedGroup 2 0x2c00080170006447c00884b1000206040ea80e880230a7426680010302103c50092e90386007c3a780f6801f0004001875a8017005c000820b000206043a880030e12001400080a30b32005c00085331e3e042c496848b003a0a9c7a984b080071d54007834500021d540c0801701461574299800b1e62) (q (ReplayFast.packedGroup 1 0x1d2002c00500462de400340058046000c00b80050ae615dc59380091879001600180010302008c78d80051e420a1c1a085670aca0032001c345001e) (ReplayFast.packedGroup 0 0x10146000c2ad856504f9000e00280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31152 : (runProg 6 (evenMask 217) (s31152,get4 s31152 0) p31152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h91 h96 h106 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s31152 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1032 53),Z5081,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z5679,Z1871,Z1871⟩,⟨Z2647,Z6823,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z206 65),Z4134,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5186,Z1182,Z1182⟩,⟨Z2028,(R Z5774 u106 106),Z2028,Z2028⟩,⟨Z2806,Z7115,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z459 14),(R Z4303 u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1378 91),Z5331,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2226,(R Z5970 u16 16),Z2226,Z2226⟩,⟨(R u57 Z2954 57),(R Z7428 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4586 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5522 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u15 Z2416 15),Z6506,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3418,Z7788,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1097 u30 30),Z5114,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u46 Z1926 46),(R Z5702 u124 124),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2683,Z6885,Z2683,Z2683⟩⟩,⟨⟨(R Z276 u78 78),Z4168,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1231,Z5224,Z1231,Z1231⟩,⟨Z2065,(R Z5799 u124 124),Z2065,Z2065⟩,⟨(R u117 Z2844 117),Z7143,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z546,(R Z4409 u124 124),Z546,Z546⟩,⟨Z1409,(R Z5360 u124 124),Z1409,Z1409⟩,⟨Z2254,(R Z6110 u16 16),Z2254,Z2254⟩,⟨(R u121 Z3039 121),(R Z7458 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z888,Z4628,Z888,Z888⟩,⟨Z1738,(R Z5546 u106 106),Z1738,Z1738⟩,⟨(R Z2449 u79 79),Z6678,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1124,(R Z5148 u106 106),Z1124,Z1124⟩,⟨(R Z1971 u110 110),Z5725,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2729 53),(R Z6972 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z333 u79 79),Z4212,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5269 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5827,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2895,Z7202,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z592 68),Z4496,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,(R Z5378 u106 106),Z1476,Z1476⟩,⟨(R u46 Z2304 46),Z6270,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3233 u64 64),Z7576,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z940,Z4673,Z940,Z940⟩,⟨Z1788,Z5566,Z1788,Z1788⟩,⟨(R u128 Z2497 128),Z6739,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1162,Z5166,Z1162,Z1162⟩,⟨Z2005,(R Z5755 u106 106),Z2005,Z2005⟩,⟨(R u53 Z2754 53),(R Z7073 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4272,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1334,Z5294,Z1334,Z1334⟩,⟨Z2189,(R Z5851 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2929 57),Z7362,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4542 u124 124),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u32 Z1555 32),Z5397,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z6342 u16 16),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3337,Z7673,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z986 4),Z5057,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z5656,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2585,(R Z6780 u16 16),Z2585,Z2585⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R Z5085 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1891 53),Z5687,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2661,Z6830,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z213 65),Z4144,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1191 32),Z5194,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2033,(R Z5779 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2810 53),Z7122,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4374,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1386 91),Z5335,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2233,Z5998,Z2233,Z2233⟩,⟨(R u126 (R u121 Z2979 121) 126),(R (R Z7434 u16 16) u30 30),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨Z811,Z4596,Z811,Z811⟩,⟨Z1659,(R Z5529 u124 124),Z1659,Z1659⟩,⟨(R u15 Z2420 15),Z6526,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3427,Z7835,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,Z5130,Z1104,Z1104⟩,⟨Z1937,(R Z5709 u106 106),Z1937,Z1937⟩,⟨Z2696,(R Z6891 u30 30),Z2696,Z2696⟩⟩,⟨⟨Z281,Z4175,Z281,Z281⟩,⟨Z1235,Z5228,Z1235,Z1235⟩,⟨Z2071,Z5807,Z2071,Z2071⟩,⟨(R u117 Z2848 117),Z7165,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4418,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1422 91),Z5365,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2266,Z6146,Z2266,Z2266⟩,⟨(R Z3073 u64 64),(R Z7469 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z897,(R Z4638 u124 124),Z897,Z897⟩,⟨(R Z1760 u106 106),Z5551,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2453 u79 79),Z6715,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3832,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1128,(R Z5152 u106 106),Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z5732,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2737 117),Z7028,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4228,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1310 u30 30),(R Z5276 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 Z2125 121),(R Z5832 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2902 128),(R Z7295 u16 16),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4511,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1485,Z5383,Z1485,Z1485⟩,⟨Z2336,(R Z6298 u16 16),Z2336,Z2336⟩,⟨(R u128 Z3243 128),Z7638,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4682 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1805,Z5571,Z1805,Z1805⟩,⟨(R Z2502 u110 110),Z6745,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3881,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1166,Z5171,Z1166,Z1166⟩,⟨Z2010,(R Z5760 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2760 53),(R Z7079 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4280,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z5299,Z1338,Z1338⟩,⟨Z2198,(R Z5857 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z7390,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4554 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1562 32),Z5402,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6382,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3352,(R Z7692 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z999 68),Z5064,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z5663 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,(R Z6784 u16 16),Z2602,Z2602⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R Z5105 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),Z5692,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2667,(R Z6842 u30 30),Z2667,Z2667⟩⟩,⟨⟨Z225,Z4157,Z225,Z225⟩,⟨(R u32 Z1202 32),Z5199,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2052,(R Z5785 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2820 53),(R Z7128 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4384 u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1390 91),Z5352,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2238,Z6018,Z2238,Z2238⟩,⟨(R u57 Z3001 57),(R Z7439 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4608,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5535,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,Z6606,Z2430,Z2430⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3789,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,Z5134,Z1113,Z1113⟩,⟨Z1947,(R Z5716 u106 106),Z1947,Z1947⟩,⟨(R Z2716 u124 124),(R Z6934 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u15 Z301 15),Z4188,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5234,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2077,Z5813,Z2077,Z2077⟩,⟨(R Z2880 u64 64),(R Z7191 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4478,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1459,Z5369,Z1459,Z1459⟩,⟨Z2275,Z6186,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7480 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z908,Z4652,Z908,Z908⟩,⟨(R Z1764 u106 106),Z5555,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2459,(R Z6721 u30 30),Z2459,Z2459⟩,Z3533⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,Z5157,Z1146,Z1146⟩,⟨Z1984,Z5742,Z1984,Z1984⟩,⟨(R u117 Z2742 117),Z7057,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4242 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,Z5284,Z1316,Z1316⟩,⟨Z2138,Z5839,Z2138,Z2138⟩,⟨Z2908,(R Z7300 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4518,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1498 u125 125),(R Z5387 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6314 u16 16),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u128 Z3247 128),(R Z7645 u30 30),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z966,(R Z4698 u124 124),Z966,Z966⟩,⟨Z1815,Z5576,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6764 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1174,(R Z5175 u124 124),Z1174,Z1174⟩,⟨Z2014,(R Z5764 u106 106),Z2014,Z2014⟩,⟨(R u117 Z2782 117),Z7086,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4286,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1369 91),(R Z5304 u124 124),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2215,Z5865,Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R Z7408 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4562 u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1569 15),Z5407,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2405 15),(R Z6453 u30 30),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3359,Z7725,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z1008 68),Z5068,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R Z5667 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2611,(R Z6790 u16 16),Z2611,Z2611⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),Z5109,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z5697,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2672,Z6850,Z2672,Z2672⟩⟩,⟨⟨Z251,Z4163,Z251,Z251⟩,⟨Z1218,Z5204,Z1218,Z1218⟩,⟨Z2059,(R Z5793 u124 124),Z2059,Z2059⟩,⟨(R u117 Z2834 117),(R Z7134 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z523,Z4396,Z523,Z523⟩,⟨Z1394,Z5356,Z1394,Z1394⟩,⟨Z2242,Z6078,Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R (R Z7448 u16 16) u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z879,Z4620,Z879,Z879⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨Z2439,Z6642,Z2439,Z2439⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1118,Z5141,Z1118,Z1118⟩,⟨Z1962,Z5720,Z1962,Z1962⟩,⟨(R u53 Z2724 53),(R Z6939 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4198,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5257,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2081,Z5819,Z2081,Z2081⟩,⟨(R u128 Z2890 128),(R Z7196 u16 16),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4488,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1471 u30 30),(R Z5374 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6222,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u128 (R u126 Z3199 126) 128),Z7503,(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨Z915,(R Z4664 u124 124),Z915,Z915⟩,⟨Z1773,Z5561,Z1773,Z1773⟩,⟨Z2487,(R Z6733 u16 16),Z2487,Z2487⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1157,Z5161,Z1157,Z1157⟩,⟨Z2001,Z5749,Z2001,Z2001⟩,⟨(R u117 Z2748 117),Z7065,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4258,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R Z5289 u124 124),Z1328,Z1328⟩,⟨(R u46 Z2149 46),(R Z5844 u124 124),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2921 57),(R Z7305 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4526,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 Z1535 126),Z5392,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2350 46),(R Z6329 u16 16),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7650 u30 30),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u4 Z978 4),Z4718,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R Z5581 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2560,Z6772,Z2560,Z2560⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4125,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1178,(R Z5180 u124 124),Z1178,Z1178⟩,⟨Z2024,(R Z5769 u106 106),Z2024,Z2024⟩,⟨(R u117 Z2786 117),Z7109,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4295,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1374 91),(R Z5311 u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2221,Z5954,Z2221,Z2221⟩,⟨Z2946,(R Z7423 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z4570 u106 106),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1594,(R Z5412 u124 124),Z1594,Z1594⟩,⟨(R u15 Z2411 15),Z6470,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3385,(R Z7745 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1015 68),Z5074,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z5673,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2635,Z6818,Z2635,Z2635⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u53 Z1038 53),Z5082,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),Z5680,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2648,Z6824,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z207 65),Z4141,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1184 32),(R Z5187 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2029,(R Z5775 u106 106),Z2029,Z2029⟩,⟨(R u53 Z2807 53),(R Z7118 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z464,(R Z4304 u124 124),Z464,Z464⟩,⟨(R u91 Z1379 91),Z5332,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2228,Z5974,Z2228,Z2228⟩,⟨(R u57 Z2955 57),(R Z7429 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4588 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5525,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u15 Z2417 15),Z6510,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3420,Z7789,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),Z5127,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,Z5704,Z1928,Z1928⟩,⟨Z2690,(R Z6886 u16 16),Z2690,Z2690⟩⟩,⟨⟨Z277,Z4169,Z277,Z277⟩,⟨(R Z1232 u96 96),(R Z5225 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2067,Z5801,Z2067,Z2067⟩,⟨(R u117 Z2845 117),Z7149,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4410 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1412 32),Z5362,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2256,Z6122,Z2256,Z2256⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7459 u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z890,Z4629,Z890,Z890⟩,⟨Z1741,(R Z5547 u106 106),Z1741,Z1741⟩,⟨(R Z2450 u79 79),Z6682,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R Z5149 u106 106),Z1125,Z1125⟩,⟨(R Z1972 u110 110),Z5728,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2732 53),Z6976,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,(R Z4214 u106 106),Z334,Z334⟩,⟨Z1288,(R Z5270 u106 106),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z5828,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,Z7216,Z2897,Z2897⟩⟩,⟨⟨Z599,(R Z4502 u124 124),Z599,Z599⟩,⟨Z1478,(R (R Z5379 u106 106) u124 124),Z1478,Z1478⟩,⟨Z2321,Z6274,Z2321,Z2321⟩,⟨(R Z3234 u64 64),Z7580,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z941 u27 27),Z4674,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨Z2498,Z6740,Z2498,Z2498⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1163,Z5167,Z1163,Z1163⟩,⟨Z2007,(R Z5756 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2756 53),(R Z7075 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4274 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1335,(R Z5295 u124 124),Z1335,Z1335⟩,⟨Z2191,Z5853,Z2191,Z2191⟩,⟨(R u121 Z2930 121),Z7363,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4544 u124 124),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5398,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u46 Z2359 46),Z6354,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3339,Z7679,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z987 4),Z5059,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z5659,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2599,(R Z6781 u16 16),Z2599,Z2599⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z5087,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),Z5688,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2663,Z6833,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z214 65),(R Z4150 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1196 32),Z5196,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2038,(R (R Z5780 u106 106) u124 124),Z2038,Z2038⟩,⟨(R u53 Z2817 53),Z7123,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4378,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1387 91),Z5336,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨(R u121 Z2981 121),(R Z7435 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4601,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5531,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2421 15),(R Z6538 u30 30),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3430,Z7846,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5131,Z1105,Z1105⟩,⟨(R u46 Z1939 46),(R Z5710 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2713 u124 124),Z6892,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u15 Z289 15),Z4176,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1242 57),Z5230,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,(R Z5808 u124 124),Z2072,Z2072⟩,⟨Z2857,Z7170,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z561 4),Z4470,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1423 91),Z5366,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2267,Z6150,Z2267,Z2267⟩,⟨(R Z3074 u64 64),(R Z7471 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z899,(R Z4640 u124 124),Z899,Z899⟩,⟨Z1761,Z5552,Z1761,Z1761⟩,⟨Z2454,(R Z6716 u16 16),Z2454,Z2454⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z5153 u106 106),Z1129,Z1129⟩,⟨(R Z1976 u110 110),Z5734,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2738 117),(R Z7038 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4230,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),Z5278,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 Z2126 121),Z5834,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2903 128),(R Z7296 u16 16),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4512,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1487,Z5384,Z1487,Z1487⟩,⟨Z2339,(R Z6302 u16 16),Z2339,Z2339⟩,⟨(R u128 Z3244 128),Z7641,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u91 Z954 91),Z4693,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1808,Z5572,Z1808,Z1808⟩,⟨Z2507,(R Z6749 u16 16),Z2507,Z2507⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1169,Z5172,Z1169,Z1169⟩,⟨Z2011,(R Z5761 u106 106),Z2011,Z2011⟩,⟨(R u53 Z2763 53),(R Z7080 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4281,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R Z5300 u124 124),Z1339,Z1339⟩,⟨Z2207,Z5859,Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R Z7398 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4556 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5403,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,⟨Z3353,Z7700,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z1002 68),Z5065,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R Z5664 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2607,(R Z6786 u16 16),Z2607,Z2607⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z5106,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),Z5693,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2668,(R Z6843 u30 30),Z2668,Z2668⟩⟩,⟨⟨Z228,Z4158,Z228,Z228⟩,⟨Z1205,Z5200,Z1205,Z1205⟩,⟨Z2053,(R (R Z5787 u106 106) u124 124),Z2053,Z2053⟩,⟨(R u53 Z2821 53),(R Z7129 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z506 15),Z4388,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1391 91),(R Z5353 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,Z6022,Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R Z7441 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z859,(R Z4610 u124 124),Z859,Z859⟩,⟨(R u65 Z1698 65),Z5537,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,Z6610,Z2432,Z2432⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3791,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R Z5135 u124 124),Z1114,Z1114⟩,⟨Z1951,Z5717,Z1951,Z1951⟩,⟨(R Z2717 u124 124),(R Z6935 u16 16),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z304,Z4189,Z304,Z304⟩,⟨(R u121 Z1268 121),(R Z5248 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,(R Z5815 u124 124),Z2078,Z2078⟩,⟨(R Z2881 u64 64),(R (R Z7192 u16 16) u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4480,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1464,(R Z5370 u124 124),Z1464,Z1464⟩,⟨(R (R Z2289 u106 106) u124 124),Z6206,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7481 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z911,Z4653,Z911,Z911⟩,⟨Z1765,(R Z5556 u124 124),Z1765,Z1765⟩,⟨(R u46 Z2465 46),Z6722,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,Z5158,Z1151,Z1151⟩,⟨Z1986,Z5743,Z1986,Z1986⟩,⟨(R u117 Z2744 117),Z7059,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4250,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1320,Z5285,Z1320,Z1320⟩,⟨Z2140,(R Z5840 u124 124),Z2140,Z2140⟩,⟨(R u57 Z2914 57),(R Z7301 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4520,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1499 u125 125),Z5389,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6318 u16 16),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3263 u125 125),(R Z7646 u30 30),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z970,Z4705,Z970,Z970⟩,⟨Z1816,Z5577,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6767,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1175,Z5177,Z1175,Z1175⟩,⟨Z2018,(R (R Z5765 u106 106) u124 124),Z2018,Z2018⟩,⟨(R u117 Z2783 117),Z7095,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4288,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1370 91),Z5306,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2216,(R Z5867 u124 124),Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R Z7411 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4564 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1573 15),Z5408,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2408 15),(R Z6454 u30 30),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3373,(R Z7735 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1010 68),Z5069,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z5668 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2613,(R Z6791 u16 16),Z2613,Z2613⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,Z5110,Z1070,Z1070⟩,⟨(R u117 Z1917 117),Z5698,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2674,Z6851,Z2674,Z2674⟩⟩,⟨⟨Z264,Z4164,Z264,Z264⟩,⟨Z1221,(R Z5205 u124 124),Z1221,Z1221⟩,⟨Z2061,Z5795,Z2061,Z2061⟩,⟨(R u117 Z2835 117),Z7139,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4398,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1405 32),Z5357,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2243,Z6082,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R (R Z7450 u16 16) u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z882,Z4622,Z882,Z882⟩,⟨Z1729,(R Z5542 u106 106),Z1729,Z1729⟩,⟨Z2441,Z6654,Z2441,Z2441⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,Z5142,Z1119,Z1119⟩,⟨Z1963,Z5721,Z1963,Z1963⟩,⟨(R u53 Z2725 53),(R Z6940 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4206,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5261,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2082,(R Z5820 u124 124),Z2082,Z2082⟩,⟨Z2891,(R Z7197 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z587 68),Z4490,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,(R Z5375 u106 106),Z1473,Z1473⟩,⟨(R Z2293 u124 124),(R Z6234 u16 16),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7504,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z916,Z4669,Z916,Z916⟩,⟨Z1776,Z5562,Z1776,Z1776⟩,⟨(R u128 Z2488 128),Z6736,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,(R Z5162 u124 124),Z1158,Z1158⟩,⟨Z2002,(R Z5751 u124 124),Z2002,Z2002⟩,⟨(R u117 Z2751 117),(R Z7070 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4259,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1329,Z5291,Z1329,Z1329⟩,⟨Z2151,Z5846,Z2151,Z2151⟩,⟨(R u57 Z2922 57),Z7332,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4528,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u126 Z1544 126),Z5393,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z6330 u16 16),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7655,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u4 Z980 4),Z4720,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z5583,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2576,Z6773,Z2576,Z2576⟩,Z3615⟩⟩,⟨⟨⟨Z175,Z4126,Z175,Z175⟩,⟨Z1179,Z5182,Z1179,Z1179⟩,⟨Z2025,(R Z5770 u106 106),Z2025,Z2025⟩,⟨(R u126 (R u117 Z2787 117) 126),Z7110,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4298,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1375 91),Z5328,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2222,Z5958,Z2222,Z2222⟩,⟨(R u57 Z2948 57),(R (R Z7424 u16 16) u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4574 u106 106),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R u91 Z1597 91),Z5414,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2413,Z6474,Z2413,Z2413⟩,⟨Z3412,(R Z7754 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1016 68),Z5076,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z5675,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2636,(R Z6819 u30 30),Z2636,Z2636⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1041 53),Z5083,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),(R Z5684 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2649,Z6826,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z208 65),Z4142,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,Z5189,Z1186,Z1186⟩,⟨Z2030,(R (R Z5776 u106 106) u124 124),Z2030,Z2030⟩,⟨(R u53 Z2808 53),Z7119,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4310,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1381 91),Z5333,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,Z5982,Z2230,Z2230⟩,⟨(R u57 Z2956 57),(R Z7431 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4590,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5527,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2418,Z6514,Z2418,Z2418⟩,⟨Z3422,Z7806,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1100 u30 30),(R Z5128 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u46 Z1933 46),(R Z5706 u124 124),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2693,Z6889,Z2693,Z2693⟩⟩,⟨⟨(R Z279 u78 78),Z4173,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1233 u96 96),Z5226,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2068,Z5802,Z2068,Z2068⟩,⟨(R u117 Z2846 117),Z7160,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4411 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1413 32),(R Z5363 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2258,Z6126,Z2258,Z2258⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7462 u16 16),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z894,Z4630,Z894,Z894⟩,⟨Z1744,(R (R Z5548 u106 106) u124 124),Z1744,Z1744⟩,⟨(R Z2451 u79 79),Z6702,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1126,(R Z5150 u106 106),Z1126,Z1126⟩,⟨Z1973,(R Z5729 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2735 53),Z6980,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4222,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1290,(R Z5271 u106 106),Z1290,Z1290⟩,⟨(R u121 Z2121 121),(R Z5829 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2899 128),(R Z7228 u30 30),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4509,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1479,(R Z5381 u106 106),Z1479,Z1479⟩,⟨Z2332,Z6286,Z2332,Z2332⟩,⟨(R Z3235 u64 64),Z7586,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z942 u27 27),Z4678,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1790,Z5568,Z1790,Z1790⟩,⟨(R u128 Z2499 128),Z6742,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3875,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1164,Z5168,Z1164,Z1164⟩,⟨Z2008,(R Z5757 u106 106),Z2008,Z2008⟩,⟨(R u53 Z2757 53),(R Z7076 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z387,Z4277,Z387,Z387⟩,⟨Z1336,Z5297,Z1336,Z1336⟩,⟨Z2194,(R Z5854 u124 124),Z2194,Z2194⟩,⟨(R u121 Z2932 121),Z7385,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4550,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u32 Z1557 32),Z5399,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6358,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨Z3341,Z7680,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z989 4),Z5061,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5660 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2600,(R Z6782 u16 16),Z2600,Z2600⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),Z5103,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z5689,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,Z6836,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z218 65),Z4153,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1197 32),Z5197,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2040,(R Z5782 u106 106),Z2040,Z2040⟩,⟨(R u53 Z2818 53),Z7125,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4380,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1388 91),(R Z5337 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2236,Z6006,Z2236,Z2236⟩,⟨Z2999,(R Z7437 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z819 1),Z4602,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1689 65),(R Z5532 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2428,(R Z6550 u30 30),Z2428,Z2428⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z5132,Z1108,Z1108⟩,⟨(R u46 Z1942 46),(R Z5713 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2714 u124 124),(R Z6902 u16 16),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4178 u124 124),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u57 Z1253 57),Z5231,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2073,Z5810,Z2073,Z2073⟩,⟨Z2859,(R Z7173 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z566 4),Z4472,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5367,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2268,Z6162,Z2268,Z2268⟩,⟨(R Z3075 u64 64),(R Z7474 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z903,Z4646,Z903,Z903⟩,⟨(R Z1762 u106 106),Z5553,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 Z2455 46),Z6719,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R (R Z5154 u106 106) u124 124),Z1132,Z1132⟩,⟨Z1977,(R Z5735 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2740 117),Z7040,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4238,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1313 u30 30),Z5281,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5836 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,(R (R Z7297 u16 16) u30 30),Z2904,Z2904⟩⟩,⟨⟨Z644,(R Z4514 u106 106),Z644,Z644⟩,⟨(R Z1495 u125 125),Z5385,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6306 u16 16),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u128 Z3245 128),(R Z7643 u30 30),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u91 Z958 91),Z4694,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,Z5573,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6756,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,Z5173,Z1172,Z1172⟩,⟨Z2012,(R Z5762 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2780 117),Z7083,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4282,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,Z5302,Z1340,Z1340⟩,⟨Z2210,(R Z5861 u124 124),Z2210,Z2210⟩,⟨(R u121 Z2937 121),(R Z7399 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4558 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1567 15),Z5404,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2402,Z6430,Z2402,Z2402⟩,⟨Z3355,Z7707,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1004 68),Z5066,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R Z5665 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2608,(R Z6787 u16 16),Z2608,Z2608⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),Z5107,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1911 117),Z5694,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2670,(R Z6845 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u14 Z243 14),Z4159,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1211,Z5201,Z1211,Z1211⟩,⟨Z2056,Z5789,Z2056,Z2056⟩,⟨(R u53 Z2822 53),(R Z7131 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4390,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1392 91),Z5354,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2240,(R Z6042 u16 16),Z2240,Z2240⟩,⟨(R u57 Z3010 57),(R (R Z7444 u16 16) u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z864,(R Z4612 u124 124),Z864,Z864⟩,⟨(R u65 Z1700 65),Z5538,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2435,Z6630,Z2435,Z2435⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3800,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,Z5137,Z1116,Z1116⟩,⟨Z1954,Z5718,Z1954,Z1954⟩,⟨(R Z2718 u124 124),(R (R Z6936 u16 16) u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z317,Z4190,Z317,Z317⟩,⟨(R u121 Z1270 121),Z5251,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,Z5817,Z2079,Z2079⟩,⟨(R Z2883 u64 64),(R Z7193 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4484,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1469 u30 30),Z5372,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2290 u106 106),Z6210,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7486 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z913,Z4656,Z913,Z913⟩,⟨Z1770,Z5558,Z1770,Z1770⟩,⟨Z2485,Z6731,Z2485,Z2485⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3858,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1153,Z5159,Z1153,Z1153⟩,⟨Z1995,Z5746,Z1995,Z1995⟩,⟨(R u117 Z2745 117),Z7062,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4252,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,Z5286,Z1325,Z1325⟩,⟨Z2145,Z5842,Z2145,Z2145⟩,⟨(R u57 Z2918 57),(R Z7302 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4522,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1531,Z5390,Z1531,Z1531⟩,⟨(R Z2347 u125 125),(R Z6322 u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7647 u30 30),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4710 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R Z5578 u124 124),Z1817,Z1817⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6768,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4122,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1176,Z5178,Z1176,Z1176⟩,⟨Z2021,(R Z5767 u106 106),Z2021,Z2021⟩,⟨(R u126 (R u117 Z2784 117) 126),Z7107,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4290,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1372 91),(R Z5307 u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2219,(R Z5870 u124 124),Z2219,Z2219⟩,⟨(R u121 Z2944 121),(R Z7418 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4566 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u91 Z1590 91),(R Z5409 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2409,Z6462,Z2409,Z2409⟩,⟨Z3375,(R Z7736 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5070 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R (R Z5669 u106 106) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2623,Z6795,Z2623,Z2623⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5111,Z1076,Z1076⟩,⟨Z1924,(R Z5699 u124 124),Z1924,Z1924⟩,⟨Z2675,Z6853,Z2675,Z2675⟩⟩,⟨⟨Z270,Z4165,Z270,Z270⟩,⟨(R Z1229 u96 96),Z5207,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2062,Z5797,Z2062,Z2062⟩,⟨(R u117 Z2836 117),Z7140,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4406,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1406 32),Z5358,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2245,Z6089,Z2245,Z2245⟩,⟨(R u121 Z3037 121),(R Z7455 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z885,Z4624,Z885,Z885⟩,⟨Z1734,(R Z5543 u106 106),Z1734,Z1734⟩,⟨Z2444,Z6662,Z2444,Z2444⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1122,(R Z5145 u124 124),Z1122,Z1122⟩,⟨Z1966,(R Z5722 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2726 53),(R Z6941 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z330,Z4208,Z330,Z330⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5264,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,⟨(R u128 Z2893 128),(R Z7199 u16 16),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4493,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1474,(R Z5376 u106 106),Z1474,Z1474⟩,⟨(R (R Z2294 u106 106) u124 124),Z6246,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3211,Z7567,Z3211,Z3211⟩⟩,⟨⟨Z917,Z4670,Z917,Z917⟩,⟨Z1782,(R Z5563 u124 124),Z1782,Z1782⟩,⟨Z2489,Z6737,Z2489,Z2489⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3862,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1160,Z5164,Z1160,Z1160⟩,⟨Z2003,(R Z5753 u106 106),Z2003,Z2003⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7071 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z373 68),Z4266,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1330,Z5292,Z1330,Z1330⟩,⟨(R u46 Z2154 46),(R Z5847 u124 124),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2927 57),(R Z7333 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4538,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5394 u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2353 46),(R Z6331 u16 16),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3317,Z7662,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z982 4),(R Z4726 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R Z5585 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2581,Z6774,Z2581,Z2581⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4127,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1180,Z5183,Z1180,Z1180⟩,⟨Z2026,(R (R Z5771 u106 106) u124 124),Z2026,Z2026⟩,⟨(R u126 (R u117 Z2788 117) 126),Z7112,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨Z436,(R Z4301 u124 124),Z436,Z436⟩,⟨(R u91 Z1376 91),Z5329,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2223,Z5962,Z2223,Z2223⟩,⟨(R u57 Z2949 57),(R Z7425 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4576 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5416 u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u15 Z2414 15),Z6486,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3413,(R Z7756 u30 30),Z3413,Z3413⟩⟩,⟨⟨Z1023,(R Z5078 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z5676,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2639,Z6820,Z2639,Z2639⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1043 53),Z5084,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),Z5686,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2660,(R Z6829 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z212 65),Z4143,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1190 32),(R Z5191 u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2032,(R Z5778 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2809 53),Z7120,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4311,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1385 91),Z5334,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2232,Z5994,Z2232,Z2232⟩,⟨(R u126 (R u121 Z2977 121) 126),(R Z7432 u16 16),(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4592,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5528,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u15 Z2419 15),Z6522,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3424,Z7810,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),Z5129,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u46 Z1935 46),(R Z5708 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2695,Z6890,Z2695,Z2695⟩⟩,⟨⟨(R Z280 u78 78),Z4174,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1234 u96 96),Z5227,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2070,Z5806,Z2070,Z2070⟩,⟨(R u117 Z2847 117),Z7161,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4412 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u27 27),Z5364,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2264,Z6138,Z2264,Z2264⟩,⟨Z3072,(R Z7465 u16 16),Z3072,Z3072⟩⟩,⟨⟨Z895,Z4636,Z895,Z895⟩,⟨Z1750,(R Z5550 u106 106),Z1750,Z1750⟩,⟨(R Z2452 u79 79),Z6713,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1127,(R Z5151 u106 106),Z1127,Z1127⟩,⟨(R Z1974 u110 110),Z5731,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2736 53),(R Z6998 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4226,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R (R Z5274 u106 106) u124 124),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z5831,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2901,Z7266,Z2901,Z2901⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4510,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1481,Z5382,Z1481,Z1481⟩,⟨Z2334,(R Z6294 u16 16),Z2334,Z2334⟩,⟨Z3237,(R Z7633 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z945 91),Z4680,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1802,(R Z5569 u124 124),Z1802,Z1802⟩,⟨(R u128 Z2500 128),Z6743,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1165,(R Z5169 u124 124),Z1165,Z1165⟩,⟨Z2009,(R (R Z5758 u106 106) u124 124),Z2009,Z2009⟩,⟨(R u53 Z2759 53),(R Z7077 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4278,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,Z5298,Z1337,Z1337⟩,⟨Z2196,Z5856,Z2196,Z2196⟩,⟨(R u121 Z2933 121),Z7389,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4552,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5400 u124 124),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6378,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3351,(R Z7689 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z990 4),(R Z5063 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z5662,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2601,(R (R Z6783 u16 16) u30 30),Z2601,Z2601⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),Z5104,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R Z5690 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,(R Z6839 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z219 65),Z4156,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1200 32),(R Z5198 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2044,(R (R Z5783 u106 106) u124 124),Z2044,Z2044⟩,⟨(R u53 Z2819 53),Z7126,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,(R Z4382 u106 106),Z493,Z493⟩,⟨(R u91 Z1389 91),Z5339,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2237,Z6010,Z2237,Z2237⟩,⟨(R u57 Z3000 57),(R Z7438 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4606,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5534,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,(R Z6557 u30 30),Z2429,Z2429⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3787,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,Z5133,Z1110,Z1110⟩,⟨(R u46 Z1944 46),(R (R Z5714 u106 106) u124 124),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨Z2715,(R Z6917 u16 16),Z2715,Z2715⟩⟩,⟨⟨(R u15 Z296 15),Z4186,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u57 Z1254 57),(R Z5232 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2076,(R Z5811 u124 124),Z2076,Z2076⟩,⟨Z2878,(R Z7190 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z574 68),(R Z4476 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,Z5368,Z1447,Z1447⟩,⟨Z2273,(R Z6174 u16 16),Z2273,Z2273⟩,⟨(R Z3078 u64 64),(R Z7476 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z905,Z4648,Z905,Z905⟩,⟨(R Z1763 u106 106),Z5554,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u46 Z2456 46),Z6720,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,(R Z5156 u106 106),Z1134,Z1134⟩,⟨Z1982,Z5737,Z1982,Z1982⟩,⟨(R u117 Z2741 117),(R Z7053 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4240,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1314 u30 30),(R Z5282 u124 124),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2131 u106 106),Z5838,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z2905 128),(R Z7298 u16 16),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z645,(R Z4516 u106 106),Z645,Z645⟩,⟨(R Z1496 u125 125),Z5386,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6310 u16 16) u30 30),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u128 Z3246 128),(R Z7644 u30 30),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4697 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,(R Z5574 u124 124),Z1814,Z1814⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6759,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1173,Z5174,Z1173,Z1173⟩,⟨Z2013,(R Z5763 u106 106),Z2013,Z2013⟩,⟨(R u126 (R u117 Z2781 117) 126),Z7084,(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4283,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1368 91),Z5303,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2212,(R Z5863 u124 124),Z2212,Z2212⟩,⟨(R u121 Z2938 121),(R (R Z7401 u16 16) u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4560 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1568,(R Z5405 u124 124),Z1568,Z1568⟩,⟨Z2404,Z6450,Z2404,Z2404⟩,⟨Z3357,Z7718,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z1006 68),Z5067,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R Z5666 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2609,(R Z6788 u16 16),Z2609,Z2609⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),Z5108,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R Z5695 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2671,(R Z6846 u30 30),Z2671,Z2671⟩⟩,⟨⟨(R u14 Z248 14),Z4161,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1212,Z5202,Z1212,Z1212⟩,⟨Z2058,Z5792,Z2058,Z2058⟩,⟨(R u117 Z2833 117),(R Z7132 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u91 Z522 91),Z4392,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1393 91),Z5355,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨(R u57 Z3011 57),(R (R Z7447 u16 16) u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z871,Z4618,Z871,Z871⟩,⟨(R u65 Z1703 65),(R Z5539 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,Z6634,Z2438,Z2438⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1117,(R Z5138 u106 106),Z1117,Z1117⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨(R u53 Z2721 53),(R Z6937 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z323,Z4191,Z323,Z323⟩,⟨(R u121 Z1271 121),(R Z5255 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z5818,Z2080,Z2080⟩,⟨(R Z2885 u64 64),(R Z7195 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4486,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1470 u30 30),(R Z5373 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6214,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u128 (R u126 Z3197 126) 128),(R Z7502 u30 30),(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨Z914,(R Z4662 u124 124),Z914,Z914⟩,⟨Z1771,Z5559,Z1771,Z1771⟩,⟨(R u128 Z2486 128),Z6732,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1155,Z5160,Z1155,Z1155⟩,⟨Z1998,(R Z5747 u124 124),Z1998,Z1998⟩,⟨(R u117 Z2747 117),Z7063,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4257,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,Z5288,Z1326,Z1326⟩,⟨(R u46 Z2147 46),Z5843,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2920 57),(R Z7304 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4524,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u126 Z1533 126),Z5391,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u46 Z2349 46),(R Z6326 u16 16),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7649 u30 30),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4712 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z5580,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6771,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4124,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1177,Z5179,Z1177,Z1177⟩,⟨Z2023,(R Z5768 u106 106),Z2023,Z2023⟩,⟨(R u117 Z2785 117),(R Z7108 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4293,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1373 91),Z5309,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2220,(R Z5895 u16 16),Z2220,Z2220⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7420 u16 16),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4569 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u91 Z1592 91),Z5411,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u15 Z2410 15),Z6466,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3382,(R Z7743 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1013 68),Z5072,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z5671 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2634,(R Z6796 u30 30),Z2634,Z2634⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5112 u124 124),Z1088,Z1088⟩,⟨Z1925,Z5701,Z1925,Z1925⟩,⟨Z2677,Z6876,Z2677,Z2677⟩⟩,⟨⟨(R Z275 u78 78),Z4166,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1230 u96 96),Z5223,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2064,Z5798,Z2064,Z2064⟩,⟨(R u117 Z2843 117),Z7142,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4408,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1407 32),Z5359,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2248,Z6094,Z2248,Z2248⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7456 u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z887,Z4626,Z887,Z887⟩,⟨Z1736,(R Z5544 u106 106),Z1736,Z1736⟩,⟨Z2448,Z6666,Z2448,Z2448⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1123,Z5147,Z1123,Z1123⟩,⟨Z1969,Z5724,Z1969,Z1969⟩,⟨(R u53 Z2728 53),(R Z6943 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4210,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1279 121),Z5267,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z5825 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2894 128),(R Z7200 u16 16),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4494,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1475,(R Z5377 u106 106),Z1475,Z1475⟩,⟨(R u46 Z2299 46),Z6262,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3232 u64 64),(R Z7568 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),Z4672,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1787,Z5565,Z1787,Z1787⟩,⟨(R u128 Z2490 128),(R Z6738 u30 30),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3864,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1161,Z5165,Z1161,Z1161⟩,⟨Z2004,(R Z5754 u106 106),Z2004,Z2004⟩,⟨Z2753,(R (R Z7072 u16 16) u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z377 68),Z4270,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,Z5293,Z1331,Z1331⟩,⟨Z2160,Z5849,Z2160,Z2160⟩,⟨(R u57 Z2928 57),(R Z7353 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4540,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1553,Z5396,Z1553,Z1553⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z6338 u16 16),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z3331,Z7671,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z984 4),(R Z4728 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R Z5653 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2582,Z6776,Z2582,Z2582⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4133,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R Z5184 u124 124),Z1181,Z1181⟩,⟨Z2027,(R Z5773 u106 106),Z2027,Z2027⟩,⟨(R u117 Z2789 117),Z7113,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z440,(R Z4302 u124 124),Z440,Z440⟩,⟨(R u91 Z1377 91),(R Z5330 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R Z7426 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4578 u106 106) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1611 32),Z5521,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2415,Z6502,Z2415,Z2415⟩,⟨Z3417,(R Z7757 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u53 Z1027 53),Z5080,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R Z5677 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2646,Z6821,Z2646,Z2646⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31152 ok31152)
