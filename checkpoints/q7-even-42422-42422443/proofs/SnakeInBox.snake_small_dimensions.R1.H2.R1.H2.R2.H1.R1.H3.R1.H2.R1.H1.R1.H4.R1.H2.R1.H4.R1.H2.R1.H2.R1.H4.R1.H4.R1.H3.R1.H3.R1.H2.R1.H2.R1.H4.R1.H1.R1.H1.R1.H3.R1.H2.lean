import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s17856 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026933971449659436) (lf 155653) (lf 155653)) (node (lf 97318524510351) (lf 118753161560084) (lf 97318524510351) (lf 97318524510351)) (lf 135804653068487) (lf 115457101795695841518534718)) (node (node (lf 7453250302387237781643) (lf 138553095848026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840811) (lf 1153030367398641702) (lf 3959840811) (lf 3959840811)) (lf 1144036915261587614) (lf 3522875)) (node (node (lf 3825475609) (lf 124808529051670) (lf 3825475609) (lf 3825475609)) (lf 98531217821735768226848774) (lf 7315497005) (lf 3408255)) (node (node (lf 88521290481808) (lf 1022425980218163268) (lf 88521290481808) (lf 88521290481808)) (lf 44535523106831) (lf 7852564533) (lf 1035940073541779532))) (node (node (node (lf 106501) (lf 9371972905825460846638) (lf 106501) (lf 106501)) (node (lf 11879702673) (lf 990879885126008854) (lf 11879702673) (lf 11879702673)) (lf 104576584825608357357961290) (lf 3211529)) (node (node (lf 113810124955787) (lf 1022418279878557708) (lf 113810124955787) (lf 113810124955787)) (node (lf 1024045) (lf 1153049059767681072) (lf 1024045) (lf 1024045)) (lf 1892455) (lf 3457359)) (node (node (lf 14698111123) (lf 1022424878290599968) (lf 14698111123) (lf 14698111123)) (lf 5973352521) (lf 1958063) (lf 1116979578067157022)) (node (node (lf 10846892702916925472774) (lf 1044959923018727518) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8781587041621250719886) (lf 17114800375) (lf 1026940570868416602))) (node (node (node (lf 335889) (lf 9371972909123995729972) (lf 335889) (lf 335889)) (node (lf 31339638464533) (lf 140753058463766) (lf 31339638464533) (lf 31339638464533)) (lf 1810651) (lf 3293461)) (node (node (lf 5436088337) (lf 1022418280012775438) (lf 5436088337) (lf 5436088337)) (node (lf 140200551866527) (lf 8191345275000580702288) (lf 140200551866527) (lf 140200551866527)) (lf 15638257893) (lf 3539291)) (node (node (lf 18144022454295) (lf 1044959919126413348) (lf 18144022454295) (lf 18144022454295)) (lf 6107553867) (lf 17248886961) (lf 139647037456428)) (node (node (lf 11342766245) (lf 999877188910235662) (lf 11342766245) (lf 11342766245)) (lf 6107619411) (lf 13872496542763149099064) (lf 1117019160485757030))) (node (node (node (lf 1646745) (lf 126457528238156) (lf 1646745) (lf 1646745)) (node (lf 135252279705766) (lf 1153030366995988512) (lf 135252279705766) (lf 135252279705766)) (lf 69825364418591) (lf 3195173)) (node (node (lf 1812127763) (lf 124807320944660) (lf 1812127763) (lf 1812127763)) (lf 14161600707) (lf 1941707) (lf 3391859)) (node (node (lf 52231030431767) (lf 1022431476434206768) (lf 52231030431767) (lf 52231030431767)) (lf 121510062301387) (lf 2007267) (lf 1144013270459334708)) (node (node (lf 12550791339) (lf 1153018271159943182) (lf 12550791339) (lf 12550791339)) (lf 120960776290500) (lf 2089211) (lf 113260301500446)))) (node (node (node (node (lf 286731) (lf 15301640236) (lf 286731) (lf 286731)) (node (lf 131404458762415) (lf 990896377800671252) (lf 131404458762415) (lf 131404458762415)) (lf 1108007568621101254) (lf 9445881521099734106334)) (node (node (lf 9887797121270128132100) (lf 138553766936676) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1126004372998078634) (lf 1153042462026727462) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1892579) (lf 3178821)) (node (node (lf 14563942553) (lf 17181728790) (lf 14563942553) (lf 14563942553)) (lf 127008023109831) (lf 16980484325) (lf 3539327)) (node (node (lf 11476967587) (lf 140752723673156) (lf 11476967587) (lf 11476967587)) (lf 100949364644900102929465414) (lf 16980549861) (lf 963883579015348302))) (node (node (node (lf 1155205) (lf 8412553066105004310580) (lf 1155205) (lf 1155205)) (node (lf 11289668610479358230546) (lf 140748628738070) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 104576584825607806998102042) (lf 3195149)) (node (node (lf 7600842263877932630150) (lf 1022435872064864268) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8523341883) (lf 1153030369009254462) (lf 8523341883) (lf 8523341883)) (lf 108203214782563297027211302) (lf 3260753)) (node (node (lf 102815008776339) (lf 1022438072430329888) (lf 102815008776339) (lf 102815008776339)) (lf 14027399367) (lf 17114718415) (lf 98959536521223)) (node (node (lf 15503581351) (lf 1152999579327774732) (lf 15503581351) (lf 15503581351)) (lf 1712209) (lf 17114783975) (lf 15301910628))) (node (node (node (lf 598057) (lf 8043708259921224646714) (lf 598057) (lf 598057)) (node (lf 101167217918116) (lf 8191075029336124031002) (lf 101167217918116) (lf 101167217918116)) (lf 1810637) (lf 3227927)) (node (node (lf 11879456911) (lf 1022438071222370318) (lf 11879456911) (lf 11879456911)) (node (lf 516129) (lf 1153043564893814872) (lf 516129) (lf 516129)) (lf 15638241449) (lf 3391845)) (node (node (lf 18144022421519) (lf 1022424878693253158) (lf 18144022421519) (lf 18144022421519)) (lf 13893198019) (lf 1153052362330144944) (lf 11678048302)) (node (node (lf 11879653541) (lf 7010456380421731205134) (lf 11879653541) (lf 11879653541)) (lf 1728659) (lf 141303956185273) (lf 1144050653854679160))) (node (node (node (lf 1006739467) (lf 8486466157483194499150) (lf 1006739467) (lf 1006739467)) (node (lf 8120639541) (lf 8191345248612301635616) (lf 8120639541) (lf 8120639541)) (lf 122610245099679) (lf 3211559)) (node (node (lf 1243022085866012676) (lf 124809065988116) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 97926681079912863791333380) (lf 1958091) (lf 3424633)) (node (node (lf 122606352326811) (lf 140752723509296) (lf 122606352326811) (lf 122606352326811)) (lf 121510062301325) (lf 2023635) (lf 981886982408585274)) (node (node (lf 837765199679471754) (lf 1153029266276384782) (lf 837765199679471754) (lf 837765199679471754)) (lf 134155184308420) (lf 14020088513050675347548) (lf 138549069316126)))) (node (node (node (node (lf 1204357) (lf 1144039658134208556) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651750) (lf 792718200033984534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12691900403601495359512) (lf 17249067257)) (node (node (lf 1171471) (lf 1022395190134030348) (lf 1171471) (lf 1171471)) (node (lf 483381) (lf 7674728336952530599984) (lf 483381) (lf 483381)) (lf 59930430971973) (lf 3342661)) (node (node (lf 50031738740763) (lf 1022425977399590938) (lf 50031738740763) (lf 50031738740763)) (lf 8486466157489704943750) (lf 7449927759) (lf 837756401169678366)) (node (node (lf 88253503491431971867082756) (lf 1044959921408114758) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 114912858300559) (lf 16443547829) (lf 1135020364855738446))) (node (node (node (lf 122887) (lf 117659824472116) (lf 122887) (lf 122887)) (node (lf 1532083) (lf 990900775847247894) (lf 1532083) (lf 1532083)) (lf 9224371956933029675162) (lf 3162383)) (node (node (lf 1140973581) (lf 140752723214348) (lf 1140973581) (lf 1140973581)) (node (lf 34638576082975) (lf 1153035866970128452) (lf 34638576082975) (lf 34638576082975)) (lf 9076843046387410583718) (lf 3211609)) (node (node (lf 14832378011) (lf 1022408385884373028) (lf 14832378011) (lf 14832378011)) (lf 14564270277) (lf 16040927409) (lf 113258757996588)) (node (node (lf 3288670247) (lf 8117423153333391573004) (lf 3288670247) (lf 3288670247)) (lf 1513254010252525584) (lf 2023655) (lf 16912449541))) (node (node (node (lf 1384583) (lf 119859250413626) (lf 1384583) (lf 1384583)) (node (lf 134152566751396) (lf 1153042461221421082) (lf 134152566751396) (lf 134152566751396)) (lf 52232909938767) (lf 3195163)) (node (node (lf 14026940557) (lf 140754333843470) (lf 14026940557) (lf 14026940557)) (lf 466977) (lf 909421) (lf 3457383)) (node (node (lf 52229017165839) (lf 1022439172344627238) (lf 52229017165839) (lf 52229017165839)) (lf 14698504331) (lf 1153051262549885104) (lf 1144009971790233646)) (node (node (lf 15637815465) (lf 6493974567954688507918) (lf 15637815465) (lf 15637815465)) (lf 14698569923) (lf 9445854497302812360888) (lf 10603560990))) (node (node (node (lf 9597722763) (lf 9298185947122674466894) (lf 9597722763) (lf 9597722763)) (node (lf 16711622837) (lf 1153012775078117412) (lf 16711622837) (lf 16711622837)) (lf 140202699579599) (lf 3244331)) (node (node (lf 10256777027746147745798) (lf 17181728788) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 15369609413) (lf 2056363) (lf 3375485)) (node (node (lf 105014032031887) (lf 1022425979412856888) (lf 105014032031887) (lf 105014032031887)) (lf 8117504253868195217548) (lf 1859763) (lf 1035930177937129530)) (node (node (lf 3288702989) (lf 8191291195521168441358) (lf 3288702989) (lf 3288702989)) (lf 48934106488855) (lf 1153060609606910172) (lf 927840484519739436)))) (node (node (node (node (lf 1597575) (lf 117659421818926) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 140747823333398) (lf 1450033) (lf 1450033)) (lf 16711884953) (lf 3514795)) (node (node (lf 81605370723237347941498886) (lf 1022405085738827788) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8389091381) (lf 1153040263674527792) (lf 8389091381) (lf 8389091381)) (lf 128108474179749) (lf 3260743)) (node (node (lf 10671579275) (lf 1022408385615937568) (lf 10671579275) (lf 10671579275)) (lf 5973286983) (lf 7449731119) (lf 981871589245796382)) (node (node (lf 1026913085091496068) (lf 1022439175163199568) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 122609439695047) (lf 8121147495) (lf 1135024762902249558))) (node (node (node (lf 1171591) (lf 136351522422836) (lf 1171591) (lf 1171591)) (node (lf 12550824083) (lf 140751447654422) (lf 12550824083) (lf 12550824083)) (lf 68725718605901) (lf 3178773)) (node (node (lf 2214731789) (lf 1022405085873045518) (lf 2214731789) (lf 2214731789)) (node (lf 12819325087) (lf 8191345269503022563398) (lf 12819325087) (lf 12819325087)) (lf 57731273498665) (lf 3359067)) (node (node (lf 14765260954) (lf 1022425978070679588) (lf 14765260954) (lf 14765260954)) (lf 15638143177) (lf 15906709681) (lf 126452897726508)) (node (node (lf 7046766629) (lf 720654007852515342) (lf 7046766629) (lf 7046766629)) (lf 14027448465) (lf 13872496543863466164312) (lf 1035953267547095140))) (node (node (node (lf 1253521) (lf 9372080998813587701818) (lf 1253521) (lf 1253521)) (node (lf 16577454265) (lf 8191183119025716002848) (lf 16577454265) (lf 16577454265)) (lf 52232909873183) (lf 3211553)) (node (node (lf 7674638256168252850316) (lf 124805575901204) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4765294659) (lf 109412288176133264657432618) (lf 3539307)) (node (node (lf 34636696870927) (lf 1022418282294476848) (lf 34636696870927) (lf 34636696870927)) (lf 51132727140365) (lf 974899) (lf 12080685108)) (node (node (lf 3154485291) (lf 1153009475066789902) (lf 3154485291) (lf 3154485291)) (lf 14832787653) (lf 1040507) (lf 9297969747952281223198))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (node (lf 136901614280857) (lf 1153049058962374692) (lf 136901614280857) (lf 136901614280857)) (lf 1144036915530088654) (lf 3178809)) (node (node (lf 5972893719) (lf 124806381305878) (lf 5972893719) (lf 5972893719)) (lf 56630687948871) (lf 7315693645) (lf 3473789)) (node (node (lf 999903581552459918) (lf 140752723574840) (lf 999903581552459918) (lf 999903581552459918)) (lf 8707854109071898083468) (lf 8121131109) (lf 981896878013235276)) (node (node (lf 25841409253391) (lf 1153042460416114702) (lf 25841409253391) (lf 25841409253391)) (lf 119311441748167) (lf 14093884496544902529118) (lf 1144013269854748716))))) (node (node (node (node (node (lf 548869) (lf 1035941170838618156) (lf 548869) (lf 548869)) (node (lf 105015240155303) (lf 972865486348091412) (lf 105015240155303) (lf 105015240155303)) (lf 999917878962176198) (lf 141304358953183)) (node (node (lf 9887652990688889487364) (lf 139652607492186) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 94905178124557991190806554) (lf 1153035864956862502) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 827491) (lf 3350935)) (node (node (lf 5972959257) (lf 124809065988118) (lf 5972959257) (lf 5972959257)) (lf 118211393151171) (lf 1941733) (lf 3441023)) (node (node (lf 2617548835) (lf 1022431477776384068) (lf 2617548835) (lf 2617548835)) (lf 52232238784527) (lf 16712114405) (lf 1117004866834595916))) (node (node (node (lf 172037) (lf 9372080992216517935150) (lf 172037) (lf 172037)) (node (lf 97318457376912) (lf 999887084514967574) (lf 97318457376912) (lf 97318457376912)) (lf 104576584825608357357961242) (lf 3227913)) (node (node (lf 113811198828687) (lf 1022421578413490188) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389042221) (lf 1153030368606601272) (lf 8389042221) (lf 8389042221)) (lf 57731273252903) (lf 3178833)) (node (node (lf 12550627467) (lf 1022425977802244128) (lf 12550627467) (lf 12550627467)) (lf 7047094345) (lf 17114718439) (lf 1134993976576671774)) (node (node (lf 88859811084653856798556166) (lf 140753059471464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8781650092566125297806) (lf 16712130791) (lf 1117012563415990362))) (node (node (node (lf 598033) (lf 9371981916323250487348) (lf 598033) (lf 598033)) (node (lf 3557072917) (lf 6493974574551758274586) (lf 3557072917) (lf 3557072917)) (lf 139103053766861) (lf 3326229)) (node (node (lf 5436219409) (lf 1022424877082640398) (lf 5436219409) (lf 5436219409)) (node (lf 12819226783) (lf 1153043564356943952) (lf 12819226783) (lf 12819226783)) (lf 16712016103) (lf 3195229)) (node (node (lf 18144022454287) (lf 140752723410980) (lf 18144022454287) (lf 18144022454287)) (lf 13893214411) (lf 15638077617) (lf 837765197128482862)) (node (node (lf 11879653543) (lf 140747017994254) (lf 11879653543) (lf 11879653543)) (lf 1761491) (lf 136905775456473) (lf 1135033558995271782))) (node (node (node (lf 1646761) (lf 138552156323916) (lf 1646761) (lf 1646761)) (node (lf 135252682408102) (lf 8191291205416773091360) (lf 135252682408102) (lf 135252682408102)) (lf 69825364353055) (lf 3260709)) (node (node (lf 115460667555987) (lf 124807723646996) (lf 115460667555987) (lf 115460667555987)) (lf 8338874188302428700867) (lf 1941675) (lf 3252619)) (node (node (lf 86441664369572614550798350) (lf 1022435874480783408) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 112713566560397) (lf 2007251) (lf 918836587625283642)) (node (node (lf 11745452171) (lf 8117396132835138928654) (lf 11745452171) (lf 11745452171)) (lf 134155184308434) (lf 2056411) (lf 9298086841542593069086)))) (node (node (node (node (lf 548875) (lf 16643981356) (lf 548875) (lf 548875)) (node (lf 131403519221903) (lf 140750239547412) (lf 131403519221903) (lf 131403519221903)) (lf 1108007568553951430) (lf 9445881521099734106302)) (node (node (lf 9887797121270329483268) (lf 138553901154406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1126004372998078618) (lf 8191183127821809025072) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1859779) (lf 3195205)) (node (node (lf 14564139161) (lf 1022405086678351898) (lf 14564139161) (lf 14564139161)) (lf 7896134315035445444742) (lf 15906676941) (lf 98965106622469)) (node (node (lf 12013838499) (lf 1022431477910601798) (lf 12013838499) (lf 12013838499)) (lf 100949364644899552838074382) (lf 2072821) (lf 981897977524863054))) (node (node (node (lf 1351813) (lf 112162266251316) (lf 1351813) (lf 1351813)) (node (lf 1482931) (lf 140749299908630) (lf 1482931) (lf 1482931)) (lf 122610379350171) (lf 3244301)) (node (node (lf 7600842271574581174406) (lf 1022438071088152588) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228243487) (lf 8117504245614475083838) (lf 4228243487) (lf 4228243487)) (lf 128108608413863) (lf 3342673)) (node (node (lf 102815008776331) (lf 1022439171941974048) (lf 102815008776331) (lf 102815008776331)) (lf 14564270279) (lf 17114718383) (lf 98965106622508)) (node (node (lf 8486285992611741450374) (lf 1153009474932572172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1513254010252525640) (lf 17114783959) (lf 15301927012))) (node (node (node (lf 79791760605869320014184452) (lf 113262180548666) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1098979476296319140) (lf 1153009475872096282) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 2072797) (lf 3277079)) (node (node (lf 14026940559) (lf 1022439170734014478) (lf 14026940559) (lf 14026940559)) (node (lf 4228325425) (lf 1153049062452035672) (lf 4228325425) (lf 4228325425)) (lf 16712016073) (lf 3424613)) (node (node (lf 34636831121431) (lf 1022425978204897318) (lf 34636831121431) (lf 34636831121431)) (lf 14698537163) (lf 1071986469257216176) (lf 1035923580867362862)) (node (node (lf 12416524453) (lf 8117261024846317568014) (lf 12416524453) (lf 12416524453)) (lf 14698602707) (lf 141303956054201) (lf 1144052852877934716))) (node (node (node (lf 1812045835) (lf 119860592590926) (lf 1812045835) (lf 1812045835)) (node (lf 11511308765289616048152) (lf 1153042461624074272) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 140202699612367) (lf 3227943)) (node (node (lf 1243022086067363844) (lf 124809334456340) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 11953940559313576148996) (lf 1958059) (lf 3449251)) (node (node (lf 105014166282383) (lf 140754334122032) (lf 105014166282383) (lf 105014166282383)) (lf 121509793800333) (lf 2023603) (lf 12482723845)) (node (node (lf 3020251173) (lf 8117459183229922230286) (lf 3020251173) (lf 3020251173)) (lf 1761367) (lf 9445872513900345131228) (lf 139648580960286)))) (node (node (node (node (lf 1138823) (lf 1144050653250650156) (lf 1138823) (lf 1138823)) (node (lf 8781442908838841073806) (lf 855768595756695574) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1549304248486395928) (lf 17249050873)) (node (node (lf 43433863667727) (lf 124803965157388) (lf 43433863667727) (lf 43433863667727)) (node (lf 483373) (lf 1153029268558086192) (lf 483373) (lf 483373)) (lf 57731139018789) (lf 3162439)) (node (node (lf 10404224882845061103626) (lf 1022435873004388378) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 1646665) (lf 7449927727) (lf 918821194462494750)) (node (node (lf 88255274414891845003001860) (lf 140752723689542) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 122609573945543) (lf 2007221) (lf 1144027564110495822))) (node (node (node (lf 188423) (lf 119858847760436) (lf 188423) (lf 188423)) (node (lf 1466531) (lf 999907975236206614) (lf 1466531) (lf 1466531)) (lf 9224362949183415074970) (lf 3211535)) (node (node (lf 2214731791) (lf 124804099375118) (lf 2214731791) (lf 2214731791)) (node (lf 69823216705567) (lf 8117504250012521594950) (lf 69823216705567) (lf 69823216705567)) (lf 9076870067985174806694) (lf 3227993)) (node (node (lf 14832328845) (lf 1022413883442593828) (lf 14832328845) (lf 14832328845)) (lf 15638012101) (lf 17248936145) (lf 119855827861548)) (node (node (lf 3825541159) (lf 1153035863212032012) (lf 3825541159) (lf 3825541159)) (lf 1513254010252492816) (lf 2023639) (lf 16912523388))) (node (node (node (lf 1646727) (lf 126456320278586) (lf 1646727) (lf 1646727)) (node (lf 134152768102564) (lf 8191093047033168429088) (lf 134152768102564) (lf 134152768102564)) (lf 69825364451415) (lf 3244315)) (node (node (lf 11879587985) (lf 15233892372) (lf 11879587985) (lf 11879587985)) (lf 401441) (lf 893003) (lf 3260777)) (node (node (lf 17044242358287) (lf 1044959919260631078) (lf 17044242358287) (lf 17044242358287)) (lf 8043708269824413548682) (lf 974965) (lf 1144009971924451374)) (node (node (lf 15637881001) (lf 7010483402019495477262) (lf 15637881001) (lf 15637881001)) (lf 14698569875) (lf 9445854497302812229816) (lf 1134993975837818910))) (node (node (node (lf 10403029131) (lf 9298194954321929224270) (lf 10403029131) (lf 10403029131)) (node (lf 16711622825) (lf 1153018272636338212) (lf 16711622825) (lf 16711622825)) (lf 122609976598687) (lf 3457327)) (node (node (lf 1677910037) (lf 124804904730646) (lf 1677910037) (lf 1677910037)) (lf 8412634141899923931268) (lf 1663147) (lf 3391869)) (node (node (lf 122606218076303) (lf 1022431476971077688) (lf 122606218076303) (lf 122606218076303)) (lf 8707800064226900869260) (lf 1728691) (lf 1116994971229945914)) (node (node (lf 3020201997) (lf 1153035863346249742) (lf 3020201997) (lf 3020201997)) (lf 47834326425623) (lf 1139548161054703836) (lf 12080021548)))) (node (node (node (node (lf 1597579) (lf 119858445107246) (lf 1597579) (lf 1597579)) (node (lf 3288719405) (lf 792721498568917014) (lf 3288719405) (lf 3288719405)) (lf 1117012018962432152) (lf 3547567)) (node (node (lf 81605370723245044590043142) (lf 1022407284762116108) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8389091373) (lf 8191345257408394657840) (lf 8389091373) (lf 8389091373)) (lf 9003074085041039229124) (lf 3342663)) (node (node (lf 12550660251) (lf 1022413883174158368) (lf 12550660251) (lf 12550660251)) (lf 7047028807) (lf 1958119) (lf 10604306462)) (node (node (lf 8412526037914533249156) (lf 1044959922079203408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 122609439662223) (lf 8523800679) (lf 1144031962157006934))) (node (node (node (lf 1368199) (lf 138550545711156) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 999920069864292374) (lf 1482805) (lf 1482805)) (lf 191321265094732) (lf 3195157)) (node (node (lf 3288473613) (lf 1022407284896333838) (lf 3288473613) (lf 3288473613)) (node (lf 17114325179) (lf 1153042464174211142) (lf 17114325179) (lf 17114325179)) (lf 66527500755017) (lf 3391835)) (node (node (lf 14765211788) (lf 1022431475628900388) (lf 14765211788) (lf 14765211788)) (lf 1663051) (lf 17248919761) (lf 136348502523948)) (node (node (lf 3825606697) (lf 792711602964185102) (lf 3825606697) (lf 3825606697)) (lf 14027432081) (lf 13872496543863466164280) (lf 1035953267681312868))) (node (node (node (lf 1384593) (lf 117661435084876) (lf 1384593) (lf 1384593)) (node (lf 104465954128038) (lf 1153022670414479392) (lf 104465954128038) (lf 104465954128038)) (lf 69825364451359) (lf 3244321)) (node (node (lf 1204243) (lf 124805710135316) (lf 1204243) (lf 1204243)) (lf 13356277955) (lf 1958125) (lf 3285391)) (node (node (lf 52228882915343) (lf 1022421580829409328) (lf 52228882915343) (lf 52228882915343)) (lf 51132458639373) (lf 679987) (lf 12080701492)) (node (node (lf 3959791659) (lf 8191093037137563779086) (lf 3959791659) (lf 3959791659)) (lf 14832836805) (lf 1007707) (lf 102265185058846))) (node (node (node (lf 11476787339) (lf 139652339056726) (lf 11476787339) (lf 11476787339)) (node (lf 1116994424494424216) (lf 1153018272770555942) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1004422578034032798) (lf 3277113)) (node (node (lf 2214797333) (lf 124806918242326) (lf 2214797333) (lf 2214797333)) (lf 98530627489893313900199942) (lf 7315693613) (lf 3506557)) (node (node (lf 1318945) (lf 1022424880303865918) (lf 1318945) (lf 1318945)) (lf 1695823) (lf 8121131061) (lf 13691314252)) (node (node (lf 34637770711055) (lf 1153043559927758862) (lf 34637770711055) (lf 34637770711055)) (lf 122610110881991) (lf 14093884496544902529086) (lf 12482723884))))) (node (node (node (node (node (lf 90119) (lf 14362001452) (lf 90119) (lf 90119)) (node (lf 97318524477583) (lf 140748226035732) (lf 97318524477583) (lf 97318524477583)) (lf 1108007568621101266) (lf 141304358756543)) (node (node (lf 9887797105876965343236) (lf 9372081016405773746266) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015911276715) (lf 1153040263003439142) (lf 105015911276715) (lf 105015911276715)) (lf 843875) (lf 3522881)) (node (node (lf 5973155865) (lf 124809468690454) (lf 5973155865) (lf 5973155865)) (lf 127007486173379) (lf 2072813) (lf 3473791)) (node (node (lf 2886000675) (lf 1022435875822960708) (lf 2886000675) (lf 2886000675)) (lf 43435743043599) (lf 2040053) (lf 1135019265344110668))) (node (node (node (lf 303109) (lf 7600896326860307644468) (lf 303109) (lf 303109)) (node (lf 1466419) (lf 140748226035734) (lf 1466419) (lf 1466419)) (lf 104576584825608357357895706) (lf 3260681)) (node (node (lf 6420178585566483398790) (lf 1022425976460066828) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564735) (lf 1153035866164822072) (lf 1564735) (lf 1564735)) (lf 108203214782563847118798918) (lf 3211601)) (node (node (lf 14698111115) (lf 1022431475360464928) (lf 14698111115) (lf 14698111115)) (lf 7047159881) (lf 16040911055) (lf 1144001175697211422)) (node (node (lf 10847144907794660253702) (lf 140754334580840) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 8781650092566125265038) (lf 16712130775) (lf 1144034161180262490))) (node (node (node (lf 335897) (lf 9372062981116543303732) (lf 335897) (lf 335897)) (node (lf 101716973740197) (lf 7010483408616565243930) (lf 101716973740197) (lf 101716973740197)) (lf 14832853197) (lf 3162391)) (node (node (lf 9731956877) (lf 1022425976594284558) (lf 9731956877) (lf 9731956877)) (node (lf 17114325167) (lf 1153049061915164752) (lf 17114325167) (lf 17114325167)) (lf 16712016101) (lf 3342685)) (node (node (lf 34636831121435) (lf 1022413883576811558) (lf 34636831121435) (lf 34636831121435)) (lf 14698520779) (lf 17248690353) (lf 837765197262700590)) (node (node (lf 12416524455) (lf 5903651735997144842254) (lf 12416524455) (lf 12416524455)) (lf 1794259) (lf 136905775325369) (lf 1144040758250029158))) (node (node (node (lf 7379454317793767374980) (lf 117661569302606) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 135252682358950) (lf 1153035864554209312) (lf 135252682358950) (lf 135252682358950)) (lf 122610245099727) (lf 3309861)) (node (node (lf 1243006692703223812) (lf 124807857881108) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1613893) (lf 1958115) (lf 3375481)) (node (node (lf 88521357615247) (lf 1022439173015715888) (lf 88521357615247) (lf 88521357615247)) (lf 121510062301381) (lf 2007219) (lf 927843786880041018)) (node (node (lf 12550758563) (lf 1153022669206519822) (lf 12550758563) (lf 12550758563)) (lf 134154915823812) (lf 2056379) (lf 117658348077086)))) (node (node (node (node (lf 286739) (lf 16912449580) (lf 286739) (lf 286739)) (node (lf 105015105904783) (lf 140752387293204) (lf 105015105904783) (lf 105015105904783)) (lf 1777753) (lf 9408965512754617893054)) (node (node (lf 13758472331) (lf 138555109113976) (lf 13758472331) (lf 13758472331)) (node (lf 1126002723126591642) (lf 1153022671488221232) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1859747) (lf 3260741)) (node (node (lf 118759605141657) (lf 1022407285701640218) (lf 118759605141657) (lf 118759605141657)) (lf 8486430125394151096454) (lf 16980484301) (lf 86870478651422)) (node (node (lf 1351717) (lf 1022435875957178438) (lf 1351717) (lf 1351717)) (lf 114912858300615) (lf 16980549813) (lf 13825531982))) (node (node (node (lf 1613957) (lf 8486430114392524308532) (lf 1613957) (lf 1613957)) (node (lf 12550840499) (lf 990896377800671254) (lf 12550840499) (lf 12550840499)) (lf 121510733373595) (lf 3260685)) (node (node (lf 7600842271574514024582) (lf 1022439170599796748) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8523341871) (lf 1153035866567475262) (lf 8523341871) (lf 8523341871)) (lf 9076870068535266394310) (lf 3424599)) (node (node (lf 8043618172539877081226) (lf 1044959918857977888) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 15638012103) (lf 16040714415) (lf 102263641554988)) (node (node (lf 1384489) (lf 1153011673955860492) (lf 1384489) (lf 1384489)) (lf 12396576851988690042896) (lf 2089207) (lf 15435874309))) (node (node (node (lf 1187975) (lf 8412643141396086767674) (lf 1187975) (lf 1187975)) (node (lf 134152768102578) (lf 1153018271965249562) (lf 134152768102578) (lf 134152768102578)) (lf 16980353229) (lf 3326231)) (node (node (lf 10805715085) (lf 1044959917650018318) (lf 10805715085) (lf 10805715085)) (node (lf 4228325409) (lf 1153043565162250332) (lf 4228325409) (lf 4228325409)) (lf 16712016041) (lf 3457381)) (node (node (lf 52229017165847) (lf 1022431475763118118) (lf 52229017165847) (lf 52229017165847)) (lf 13893197963) (lf 1153052362329948336) (lf 1116988374160179246)) (node (node (lf 15637749925) (lf 8191048001141289992206) (lf 15637749925) (lf 15637749925)) (lf 14430134467) (lf 136904835801273) (lf 810734797835304990))) (node (node (node (lf 1812062219) (lf 138552290541646) (lf 1812062219) (lf 1812062219)) (node (lf 12416622761) (lf 1153043561135718432) (lf 12416622761) (lf 12416622761)) (lf 122610245034143) (lf 3260711)) (node (node (lf 10256524826167014998022) (lf 124809468690452) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 125907840311491) (lf 1859787) (lf 3187075)) (node (node (lf 122606352326799) (lf 1022421581366280248) (lf 122606352326799) (lf 122606352326799)) (lf 130305886822541) (lf 2056419) (lf 12483354682)) (node (node (lf 3288703013) (lf 8191246159524894654478) (lf 3288703013) (lf 3288703013)) (lf 52232775721031) (lf 1153060609606975724) (lf 1116988373152940076)))) (node (node (node (node (lf 1204359) (lf 1144052852273938476) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651726) (lf 990876586591076374) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16711885015) (lf 141304291885304)) (node (node (lf 81604190059559036492267526) (lf 124803965173772) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1024059) (lf 1153030368069730352) (lf 1024059) (lf 1024059)) (lf 107598678076773038304280644) (lf 3211591)) (node (node (lf 10404368998033136959498) (lf 1044959918455324698) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 4899528773) (lf 8523735119) (lf 927828393717252126)) (node (node (lf 125906229436579) (lf 140754334302278) (lf 125906229436579) (lf 125906229436579)) (lf 114912858267791) (lf 2023543) (lf 14362402902))) (node (node (node (lf 319495) (lf 125356405981236) (lf 319495) (lf 319495)) (node (lf 1466515) (lf 140750776483862) (lf 1466515) (lf 1466515)) (lf 9224371956382669815962) (lf 3244303)) (node (node (lf 3288473615) (lf 124804099391502) (lf 3288473615) (lf 3288473615)) (node (lf 69823216607263) (lf 1153035867104346182) (lf 69823216607263) (lf 69823216607263)) (lf 1908841) (lf 3277145)) (node (node (lf 14832377997) (lf 1022418281489170468) (lf 14832377997) (lf 14832377997)) (lf 14564335817) (lf 16040730801) (lf 1089580)) (node (node (lf 7046766631) (lf 140747017977870) (lf 7046766631) (lf 7046766631)) (lf 1513254010118275088) (lf 2039929) (lf 16912539772))) (node (node (node (lf 1187973) (lf 136351925076026) (lf 1187973) (lf 1187973)) (node (lf 12819308723) (lf 8191147090228696973344) (lf 12819308723) (lf 12819308723)) (lf 52232909938719) (lf 3277083)) (node (node (lf 14027071633) (lf 124804904730644) (lf 14027071633) (lf 14027071633)) (lf 3825606689) (lf 909387) (lf 3391851)) (node (node (lf 34636696870935) (lf 140752723427366) (lf 34636696870935) (lf 34636696870935)) (lf 1679437) (lf 958547) (lf 927840488345157684)) (node (node (lf 8560118009301034123428) (lf 8117288046444081840142) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14832836819) (lf 9187586568371679461560) (lf 6862999530218191224862))) (node (node (node (lf 11476770955) (lf 119861129461846) (lf 11476770955) (lf 11476770955)) (node (lf 16711622809) (lf 1153030367264423972) (lf 16711622809) (lf 16711622809)) (lf 140202699579551) (lf 3522863)) (node (node (lf 2214797335) (lf 124805307432982) (lf 2214797335) (lf 2214797335)) (lf 1630279) (lf 9224444023323630321834) (lf 3416479)) (node (node (lf 122608365592731) (lf 1022435875017654328) (lf 122608365592731) (lf 122608365592731)) (lf 8707854109071898132620) (lf 9224480056518695862450) (lf 1135009369739460666)) (node (node (lf 1433647) (lf 1153040261392826382) (lf 1433647) (lf 1433647)) (lf 52232641372183) (lf 2089087) (lf 1026919677798285356)))) (node (node (node (node (lf 1597603) (lf 126455514972206) (lf 1597603) (lf 1597603)) (node (lf 3288719377) (lf 855771894291628054) (lf 3288719377) (lf 3288719377)) (lf 1794139) (lf 3383707)) (node (node (lf 81605370723245044522893318) (lf 1022408384273760268) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 434221) (lf 1153042462697816112) (lf 434221) (lf 434221)) (lf 9003074085041039229092) (lf 3375437)) (node (node (lf 14698143899) (lf 1022418281220735008) (lf 14698143899) (lf 14698143899)) (lf 5436416069) (lf 2089199) (lf 1026907585519583262)) (node (node (lf 1026919682161262724) (lf 1022439175700070488) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8781650092566125297862) (lf 8523800663) (lf 14630838362))) (node (node (node (lf 1630343) (lf 139650057355316) (lf 1630343) (lf 1630343)) (node (lf 3825639461) (lf 140752253059094) (lf 3825639461) (lf 3825639461)) (lf 191323345494092) (lf 3227925)) (node (node (lf 5435957261) (lf 1022408384407977998) (lf 5435957261) (lf 5435957261)) (node (lf 105015911243935) (lf 1153043563685855302) (lf 105015911243935) (lf 105015911243935)) (lf 66527500738633) (lf 3473755)) (node (node (lf 14765260940) (lf 1022435873675477028) (lf 14765260940) (lf 14765260940)) (lf 5302231115) (lf 15906513073) (lf 138547525812268)) (node (node (lf 7046832169) (lf 855761998686896142) (lf 7046832169) (lf 7046832169)) (lf 941365585509941392) (lf 13872496543863466033208) (lf 1135032459483644004))) (node (node (node (lf 1646737) (lf 119860458373196) (lf 1646737) (lf 1646737)) (node (lf 1107989974287270054) (lf 8117423164328507850784) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 69825364418639) (lf 3326241)) (node (node (lf 1543675923) (lf 124806381305876) (lf 1543675923) (lf 1543675923)) (lf 13624713411) (lf 1941731) (lf 3482023)) (node (node (lf 34636696838159) (lf 1022424879364341808) (lf 34636696838159) (lf 34636696838159)) (lf 100344827939109294114947084) (lf 111830139851395718072385586) (lf 1035926879402246196)) (node (node (lf 3959808043) (lf 1153011674090078222) (lf 3959808043) (lf 3959808043)) (lf 16443449541) (lf 1007675) (lf 9297996769550045495326))) (node (node (node (lf 13624270987) (lf 125358956118106) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 1153022670817132582) (lf 1531963) (lf 1531963)) (lf 1144036915530088606) (lf 3309881)) (node (node (lf 3825410069) (lf 124807723646998) (lf 3825410069) (lf 3825410069)) (lf 98531217785703672605851654) (lf 8389501005) (lf 3359103)) (node (node (lf 1297054836638023696) (lf 1022431477373730878) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 44535523139599) (lf 8389566565) (lf 1026932874287022156)) (node (node (lf 91277957943850287122169870) (lf 1153049057485979662) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 135804250415303) (lf 14093884496544902398014) (lf 13690830892))))) (node (node (node (node (node (lf 155659) (lf 14630469676) (lf 155659) (lf 155659)) (node (lf 105015240155279) (lf 140749299908628) (lf 105015240155279) (lf 105015240155279)) (lf 1108004270019068102) (lf 140203773386943)) (node (node (lf 81000834017446539126980612) (lf 126459138850916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015911211163) (lf 8191345251910836518950) (lf 105015911211163) (lf 105015911211163)) (lf 1876195) (lf 3547567)) (node (node (lf 12416458905) (lf 127558583386134) (lf 12416458905) (lf 12416458905)) (lf 127008023044291) (lf 1941709) (lf 3506559)) (node (node (lf 11208532131) (lf 1022439174357893188) (lf 11208532131) (lf 11208532131)) (lf 52232104501263) (lf 16712114357) (lf 1144026464598868044))) (node (node (node (lf 565253) (lf 102266661453876) (lf 565253) (lf 565253)) (node (lf 3959857203) (lf 999889283538255894) (lf 3959857203) (lf 3959857203)) (lf 104576584816600607743361050) (lf 3326217)) (node (node (lf 7600770206283894702214) (lf 1022431474018287628) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228341791) (lf 8117459209618201296958) (lf 4228341791) (lf 4228341791)) (lf 108203214782563847118798886) (lf 3244369)) (node (node (lf 14698373275) (lf 1022435873407041568) (lf 14698373275) (lf 14698373275)) (lf 13490512069) (lf 16040911023) (lf 1144001175831429150)) (node (node (lf 11745435815) (lf 8190993956846249820172) (lf 11745435815) (lf 11745435815)) (lf 8781650092016033906830) (lf 2040055) (lf 15301640197))) (node (node (node (lf 598041) (lf 9372080995515052818484) (lf 598041) (lf 598041)) (node (lf 134702591025317) (lf 8117288053041151606810) (lf 134702591025317) (lf 134702591025317)) (lf 16980353229) (lf 3211543)) (node (node (lf 10805715087) (lf 1022431474152505358) (lf 10805715087) (lf 10805715087)) (node (lf 17114325151) (lf 1153042465382170712) (lf 17114325151) (lf 17114325151)) (lf 15638241481) (lf 3318163)) (node (node (lf 52229017165851) (lf 1022418281623388198) (lf 52229017165851) (lf 52229017165851)) (lf 13758980235) (lf 1153052362330144976) (lf 927837189810274350)) (node (node (lf 15637749927) (lf 6493947546356924235790) (lf 15637749927) (lf 15637749927)) (lf 1728707) (lf 141303956185305) (lf 1135043454599921784))) (node (node (node (lf 1138699) (lf 8412679181188222074958) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 1153040262600785952) (lf 1515577) (lf 1515577)) (lf 140202699612375) (lf 3162407)) (node (node (lf 10182836929063844724740) (lf 124808529051668) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 11953832472922519257092) (lf 2056431) (lf 3408249)) (node (node (lf 105014166282395) (lf 1044959919931719728) (lf 105014166282395) (lf 105014166282395)) (lf 114912724033677) (lf 2023651) (lf 963872583899070522)) (node (node (lf 12550758539) (lf 8117423154432903200782) (lf 12550758539) (lf 12550758539)) (lf 134155184259268) (lf 2072701) (lf 119857371365406)))) (node (node (node (node (lf 1138821) (lf 17046683692) (lf 1138821) (lf 1138821)) (node (lf 105015105872015) (lf 720660604922314774) (lf 105015105872015) (lf 105015105872015)) (lf 1549287205854838808) (lf 17249067261)) (node (node (lf 918813498284261508) (lf 139654889193596) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9224227823600260169882) (lf 1153025970023153712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1876069) (lf 3293509)) (node (node (lf 1269787) (lf 1022424877887946778) (lf 1269787) (lf 1269787)) (lf 8486466154191170060422) (lf 8523735143) (lf 783713205641134110)) (node (node (lf 55528894341157) (lf 1022439174492110918) (lf 55528894341157) (lf 55528894341157)) (lf 122609573945547) (lf 2007269) (lf 1035941173053407310))) (node (node (node (lf 1105927) (lf 9298086853637220974644) (lf 1105927) (lf 1105927)) (node (lf 12148170915) (lf 140750239547414) (lf 12148170915) (lf 12148170915)) (lf 9224371956933029675210) (lf 3293453)) (node (node (lf 1187857) (lf 1044959917515800588) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 8191345265104976052286) (lf 8523341855) (lf 8523341855)) (lf 9076870068535266394278) (lf 3178841)) (node (node (lf 10805797005) (lf 140752723378208) (lf 10805797005) (lf 10805797005)) (lf 14027399365) (lf 16040927441) (lf 112159246352428)) (node (node (lf 2751782949) (lf 1153018271025725452) (lf 2751782949) (lf 2751782949)) (lf 12396576851988690042896) (lf 16577781975) (lf 15436144742))) (node (node (node (lf 1253511) (lf 117660227125306) (lf 1253511) (lf 1253511)) (node (lf 1098979476296319140) (lf 8117459189826991996954) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1826911) (lf 3162395)) (node (node (lf 11879456909) (lf 140752723230734) (lf 11879456909) (lf 11879456909)) (node (lf 466993) (lf 1153049062720471132) (lf 466993) (lf 466993)) (lf 9150634525732254580904) (lf 3424615)) (node (node (lf 34636831121423) (lf 1022435873809694758) (lf 34636831121423) (lf 34636831121423)) (lf 14698504387) (lf 1153052362061512880) (lf 1135002772669693998)) (node (node (lf 12416589993) (lf 1153006176531857422) (lf 12416589993) (lf 12416589993)) (lf 14430134419) (lf 9445854497302812360920) (lf 837756396002181150))) (node (node (node (lf 2885804043) (lf 139651802185806) (lf 2885804043) (lf 2885804043)) (node (lf 12416622745) (lf 1153049058693939232) (lf 12416622745) (lf 12416622745)) (lf 140202699612319) (lf 3309863)) (node (node (lf 84023517438318590189256710) (lf 127558583386132) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 15369543875) (lf 1859755) (lf 3219847)) (node (node (lf 122608365609119) (lf 1022424879901212728) (lf 122608365609119) (lf 122608365609119)) (lf 8707854109071898132676) (lf 1859795) (lf 1026922978682372154)) (node (node (lf 26941055082509) (lf 1153030365788028942) (lf 26941055082509) (lf 26941055082509)) (lf 52232775720983) (lf 1153060609606975708) (lf 837768490630152236)))) (node (node (node (node (lf 1335431) (lf 9371756733043346669614) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 999883785980035094) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16711885001) (lf 3416479)) (node (node (lf 81605370651179753903570950) (lf 1022401787203895308) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959857197) (lf 1153035865627951152) (lf 3959857197) (lf 3959857197)) (lf 107598678076773038304280612) (lf 3227975)) (node (node (lf 10671579283) (lf 1022407286104293408) (lf 10671579283) (lf 10671579283)) (lf 5436416071) (lf 8523735087) (lf 963857190736281630)) (node (node (lf 810740302977712260) (lf 1022435876628267088) (lf 810740302977712260) (lf 810740302977712260)) (lf 122609573945487) (lf 8523817079) (lf 1035945571099918422))) (node (node (node (lf 581639) (lf 126455917625396) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 999913472794427414) (lf 12550824099) (lf 12550824099)) (lf 1810525) (lf 3260687)) (node (node (lf 5435957263) (lf 1022401787338113038) (lf 5435957263) (lf 5435957263)) (node (lf 12819325103) (lf 1153040265150922822) (lf 12819325103) (lf 12819325103)) (lf 66527500755045) (lf 3342681)) (node (node (lf 10738679948) (lf 1022421580024102948) (lf 10738679948) (lf 10738679948)) (lf 15638077641) (lf 15906709713) (lf 1105964)) (node (node (lf 3825541157) (lf 693632409685639182) (lf 3825541157) (lf 3825541157)) (lf 14027448525) (lf 66527500640313) (lf 17046757502))) (node (node (node (lf 1646725) (lf 138550948364346) (lf 1646725) (lf 1646725)) (node (lf 12819308711) (lf 1153018272367902752) (lf 12819308711) (lf 12819308711)) (lf 69825364451407) (lf 3408159)) (node (node (lf 14027202705) (lf 124805307432980) (lf 14027202705) (lf 14027202705)) (lf 1441185969377509408) (lf 909355) (lf 3457387)) (node (node (lf 52228882915351) (lf 140754334040102) (lf 52228882915351) (lf 52228882915351)) (lf 44535388872717) (lf 974931) (lf 981883683873701940)) (node (node (lf 1400875) (lf 8191075022739054264334) (lf 1400875) (lf 1400875)) (lf 14564352197) (lf 1024123) (lf 98966650126366))) (node (node (node (lf 13624254603) (lf 125358687682646) (lf 13624254603) (lf 13624254603)) (node (lf 136901614280873) (lf 1153035864822644772) (lf 136901614280873) (lf 136901614280873)) (lf 140202699514015) (lf 3227955)) (node (node (lf 3825410071) (lf 124805575901206) (lf 3825410071) (lf 3825410071)) (lf 56630687899719) (lf 8389501029) (lf 3441021)) (node (node (lf 855771900802187406) (lf 1044959920468590648) (lf 855771900802187406) (lf 855771900802187406)) (lf 8707854107422429315212) (lf 8389599349) (lf 1144016568994218042)) (node (node (lf 26941189316623) (lf 8191345238716696985614) (lf 26941189316623) (lf 26941189316623)) (lf 103367511432038939215151174) (lf 69826975227999) (lf 1135006070465789996)))) (node (node (node (node (lf 7158066364012550996100) (lf 138550143057966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702697) (lf 972865486348091414) (lf 11879702697) (lf 11879702697)) (lf 52233044189211) (lf 3178761)) (node (node (lf 96217938911371) (lf 1022413881831981068) (lf 96217938911371) (lf 96217938911371)) (node (lf 1024053) (lf 1153043562209460272) (lf 1024053) (lf 1024053)) (lf 9003074083391570215076) (lf 3440975)) (node (node (lf 12550627475) (lf 1022421579755667488) (lf 12550627475) (lf 12550627475)) (lf 7047028805) (lf 1958095) (lf 1035914784774340638)) (node (node (lf 1026919682362613892) (lf 1044959922616074328) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 8191291231262545068174) (lf 7986798679) (lf 1026940570734198874))) (node (node (node (lf 204817) (lf 9298185932829023305780) (lf 204817) (lf 204817)) (node (lf 3825639445) (lf 140752387293206) (lf 3825639445) (lf 3825639445)) (lf 14832853197) (lf 3277077)) (node (node (lf 3288604689) (lf 1022413881966198798) (lf 3288604689) (lf 3288604689)) (node (lf 140200551866543) (lf 1153049061244076102) (lf 140200551866543) (lf 140200551866543)) (lf 13282128667113555558440) (lf 3490139)) (node (node (lf 1302559) (lf 1022438072698765348) (lf 1302559) (lf 1302559)) (lf 6107537483) (lf 17248886993) (lf 139646903238700)) (node (node (lf 7046897705) (lf 990869989521276942) (lf 7046897705) (lf 7046897705)) (lf 1728595) (lf 13872496543862660726840) (lf 1144039658738401380))) (node (node (node (lf 1384601) (lf 125358016593996) (lf 1384601) (lf 1384601)) (node (lf 135252682408114) (lf 8191246169420499304480) (lf 135252682408114) (lf 135252682408114)) (lf 52232641437727) (lf 3178789)) (node (node (lf 1812111379) (lf 124806918242324) (lf 1812111379) (lf 1812111379)) (lf 13624729795) (lf 2056429) (lf 3359091)) (node (node (lf 52228882882575) (lf 1022425978875985968) (lf 52228882882575) (lf 52228882882575)) (lf 114912724082885) (lf 2023669) (lf 1135006071204577332)) (node (node (lf 90067113590792198824411146) (lf 1153012773601722382) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1098999269854691524) (lf 2072827) (lf 112160789856286))) (node (node (node (lf 13624369291) (lf 126458467762266) (lf 13624369291) (lf 13624369291)) (node (lf 4228341787) (lf 8117459196424061763622) (lf 4228341787) (lf 4228341787)) (lf 1144036915530023070) (lf 3391803)) (node (node (lf 5972893717) (lf 124807857881110) (lf 5972893717) (lf 5972893717)) (lf 98531217821732469624815622) (lf 8389500973) (lf 3383707)) (node (node (lf 10805829777) (lf 1044959920871243838) (lf 10805829777) (lf 10805829777)) (lf 52232238784583) (lf 8389566517) (lf 1035940071326973957)) (node (node (lf 105015240155307) (lf 87963077885972) (lf 105015240155307) (lf 105015240155307)) (lf 122609976631495) (lf 14093884496544365527102) (lf 13825065004))))))
set_option maxRecDepth 524288 in
private def p17856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0a333c6ef0d15194637786508c4f1bb4333455d8dbe157226cc6d909b108a633b822883bf19c40ef404b8c4e012a310c6210095187e30f804a8c3b176430e42838bba0a0a2f4c5d70bd118062ec8600884b176c21244298bb610a2210c5db0841108e2ed8422884f176c21344978906125a592c5e116b52c7e2f08b4695ab178458f46f38bc21bca2efc5df15a9094e01e8252961b14545864af98bca2be216fc03d05bd2bde0e08af6835700ec0d5430f807a0c3a188c03d06210c3601e830c861700f4185460b8bc2182a304c5e10c1118362f0860c95a31784568419980560662218c5e308610a3e2f2828e886b178c21a442f8bc610ba219c5e3086517be2ef85ee85c7122c17140a9807202a2056c039015912ce24484b2815700e405540a580720292053c039014d023e014808e893b121c24e44b1891212c2257c489095d12b624484ac832f00ac0cb419f8056067a0cdc02b03350676015819c85e700b417942898bca0a22145c5e505150a362f2828c893f121c24f45f38bbe17ca2f8c5df0be117b62ef85ec872300e41c848858bae22121a7c5e3069d26b60158b5e8937140c24d46bf8bc62c921e7c03b0d7d0e66016839883db07c40f689ac80f7029403d807d80fa13d2170c30f09160b842ba40818aea038c04043cd89de079c0f28575079a0f3c00f408189de13b40408b0e96cb04f409c8073011d129e28784a68723032c1c8807d014d2d1624481a916892d8e2c184c50b9d22162ed85d91109144e289859b0c0110662c2841884e709d41394b6190da115c440434d869a0284040427384e601925afc051002e066a523ca471442054c4ea43b98a3e0ee42a64b5d89122d125adc5a1168d2d3617c898e8f671ecc5a68758968b130c2d18b448f670a7c3d94b598b0a17425abc3c108a6108a350c6dd0d411d0e15682a90e852d5622985f896a710ac09643f987f215d25a8c5cd07c92d362c38b4c969f13ac2a64b4d805608ac138824e969706bc4a94b3f80962cfc0454b498a42078415b8216968f14743054b458a3612ba595c475163d126e2438583098a126a366c6dd0d99129628784a48c471b8c311804a8cbb1aac0be86830cb91bde595804a8cc3012c33081908d971b2c37586f68407080c0d54b438d5e19163768644932b041c4ca46e18dea1b842ae478987020fc43c446258c4a012a5a0c6b10c771bbc31d4b3f934a188259ec4390ef52cee06e80ee90cb2194437845110f52196229845710c92bee435845d10e918a657d8628967300ec132485990b20a4442346b38dc61aca318c6ed0c612cde2cd850f080e101422782f50c021b3c2524b3585260a443fb4b338d4a26963778628932b034c0324771852a1dc24abc9a512ae128c4ca4b3185420a543964829866a173a3d0c29f052a20a220cc4190ba51e7e3d0879f00c91ea63d487ab00c9198633086208c4b189407286db0c7d2cbe2098aff80962bfc35a4b2b9656188a596c6b316571b8c3534b29819601921f4c10b00c90f861f0856307d117ae2ef858b0bd51ab606981808d0f1bac35646818d0e1a02368c6dd0da12c162428b04964f166c28785f8964b13b42b7843287a70be425243d1876e0e821a7c345078a10fc21942398bca0f4414683d3046e08e41a74b238bca112c2828ad48c9f1bb43274b2195fe012a1e8c5e509e607940f383d08cfb1b1c33e46d78dae136258fc51d0c112c5e1a58b168de716ac30446178c2e1bca584c5db067e13f45844b1b83c213d237ec0a307451aee08d8b1a8d731bfc35c45ff8bb217fa30ec5150bfd15562eb86fd0e02187430b86f10d76109421184d30aaa17a258ec2b916231794588469d8bca08c434e4b1b8bca08c415c828a87930f1c1e4801e9633074411144098b660992201c4090ad2100a58bc51f09e92c561a68349003d2c4e2ec85e9160217ee2ec859b0a1e17ea254c48509510c262448525061216bc2594aed858a182a35fc489091a06aa30cc6190d7d2b8e27e843908ae176457685e90de2187435c86fd15c52bb622b83410a2a17642a985550bf22bb421043518dea1aea1a7c351069e007a576caed0d751b3e3678702962308c41474b0f8916123400f4b0d8b3a11742fc4b0b8786101a584c7010c2e1aec37e861d0de210e42f4855508412c1e2ec85fa96032c0437e46758ae6102a30dc61b0ce91b3e37586ce8dab1b5426c4b0585f212a234ec2b9051117e62ec85f886bb10841ae86b90dfe1a72581c6b916031bfc37846738dba19ca57fc6db0c49094e16d830c849309242b2825295fb18ec57dc6ef0cb12be6116828895a716c45694af7830e066257ac59304992bce1c783bc8733121c24582f285bf0e6416f830a880300ec0e2806487ff10041ff85748cc31bbc3304af1820e0602349c6ed0d25058e158809302c52bbe2ef85090b1217b2576c6170e012bae116825095d3121c24d4ae78c921b8c31a4ae58b6615d2571c5d90a2a0d042fc855708411a1630d868485db0bb400f44658bc60f2c232834b085d2b862f28231051119fe37a867e8bd7112c2f54adf8bb21ae435d861d0c2e1bc438085e909a217e256ec11103ba108c2ad828295b7136438086d58dea1b5256cc57b04d216f256bc6ff0df92b562c585f287a710cc2b9828c87a310cc1e883d3003d2b4e2448527035212ca568c5ad0c19) (ReplayFast.packedGroup 6 0xb0c0d54c0f92ee0b544b34c0d8ace15c4244848d00be042c0d582609053159c2b083371051187e313861e8b13159c27284ed0ade122401c803d0f5e102c1d387950b121e3257dc1cb033521962fa886515f5302e48e89170482235a604c92f12f20b544b44b4d931e26741f889048b1311745a641258b1217ca090c1250242007a603c453109d301601989c295ff2bfc2074c03848226d211bc23703ca0a22600c49f039a2ba25ffc0cf01ae0dca5fec3bb019a0dd25fdc0c716752fe629e853509e905e601c817897ef0f042144be585762b42372cbe50dc92fd60ba847e960712242d784d68cab0f941b583e28aa318dc32a44d78786135a2a7c55109b6153a1e9c48507a5109e581842696ab16745aa45818b4e1602223c4470bbd16062f2858097e71c0c35585b897e3072411144c18982146c2a34bef8bc216b45f6c22b0ae92fae178849a89ab15cc5f084d505191bae22482f10dd60f841f383390dcf0f0c20d46c58d8a1b9a5f4c0d503012f9e1e2844116e92f9656b85f8959f128c56747b3899a1ecc032452784820642108c52704212f8e5ec861e86f30374073437186f213841b8465d818219741d64be1846e07941464bdf862a0b64072869105cd068e25181a297bb030432d86a702fa0eb409f837b176d2f6e05c802101f603ac31f862d164200140424bd98c8a189c07681a1027e07d40524bd78172008401980dd0c492f5629b852f09e92f4e2e68339099e127c2e68503099d2b2e33b864c874b0b64173439f873e0e92374c6e915952f46076800d801a06825e7c3c5088204742184bcd86ca0f8a348c6910c8519d6084841a8ad70c6c31144098b6619d420444af8b62149c0d484ae84c716342f9425b84c615ac12d4bcb81fe03741f880f087af0f5c1ee85749793006c0474ba9818a2ea2317c0dd01c901262e184cf0b5e106a023c047008601240c886650c8218bc5e3c0e7000e020a5e2cb8301c92f0e06f80e497831b64323863b01c9197e313865e977f19943204bb980d22ee25c4c0e7171203ba5dec05907792ee604b8bb90c652eee070811501de19243294bb9934a02125dbc071018a029a5dac5710ace09825d9c34b08da10d25d8c1c903352ebe2c9824d849a09440e58198975b034c5784bab8c6a19240774ba980e2023a5d3c45316d52e963fd82a110ad2e8e229887c974301b404b43b1836206921d5c3ab00860ec25cfc5b109652e76190899a973726344a784a3133d2e660e78222972f166c2fd86cf09491b8e19386e2972b060c0c84b9391de090c4a04b91840e032411147ef85420a5414f87ee971f11241f14b8d8bca08c45724b8b81ce2e2631d864693a7054c4e94b878462097a5c2c1e115f12e0e316863e9703165c2fe4b7d821e0a322acc5a70ab12bb611882b716551b060d482648d0309c457644d18e0e1bec2ff85fd09a2154c2f445878b5a0aec3054581846215d22acc58716f9135e2c9857485071b0430c86810e0e0a0a159c18f0b02125a141c2b30bfe17f426b855905052bb61158aec8db716b429586da96fb09c42e9461b857608c42d68b7d0c15136630d84d896ff16445744b7d89d60a225bdc071003d0a2e116828a96f315542fe4b778b260f920fec0930a3207f22aec55d0de12dd62c983e296e70f0c1f14b71845a093211cc12704712dbe0938345088a10ca37bc22d0ae90ebe37b83ae96db186438385fc96d7165c2bb84d296d313dc2be85e8960311342f94adf83ca13560f383c8887f0d1421f44d395be108426984d50bd22c042fc43df878a0f7a10ac0cb04292d9e16d830a96bf0f0c1ef4a6194ca29841c089d896b70d442104b5785ce1a440254b4780f60e8259fc6e10e012cee03c80a4966f15e425b85ba8b9f16142e74b2b83c20a22056c07901591bae28586ea8ccf199c1734af3837e06cc2534aed8b0e093256ec0dd01e2191430f4ab780f2029a21fc43f078a10ba542c4fd0bd11bb628586ec932b15dc37fc4fd08721bfc58185e88de714a437945f1889a14342f846ff878210e437ac33f08411bbe19f84248ddb163c375c2f115d11a7e0ee82828d0f1684294860887ef1a7c34383f6873f13a41cf46e9950a128c55b46e385b60c3a36fc5d9166d1b760108b3e86bb176c1ae42b185622b7203dc03900f50f4e2cf83d2894f121425345138bb2144a36dc5e115d91b660198b3a894b121425246d78bc22caa101c03b04051b4e0e789948d9317645ab46c7866a2bca24ac4830929064e0128192832300940c842e9804e0ba2173c02705cd0bae01382ea810f0084043408980420222041c0210105021601080848117008404540f1806603c2077c03301dd03b601980ec81cf008c07340958062025204cc0310131025e0188096813b00c404e409b8062026a0d1c0350345068601a81a081d7008c07541a5806a0692074c02301d1039601180e485fb00dc17e42ff806e0bfa17dc03705f50c0601b83008bfb17642fe46c58dea1b222aec6ff0ab91a3636d868c8cdb1b6c33646638db6198a316c6db0c591b0e36d86d28c6f1b6c31b46a98db61aa234cc6db0d3108a637182288cd71b8c33546498dc6192231ec6e30c791a5e37186968d6f1b7436b46ab8dd61ba2341c6830d891a4634186908d371a0c35b468b8d061aaa33bc6830d3519be363866e8ccb1b1c33246718dde)) (q (ReplayFast.packedGroup 6 0xdd2286c50d16011576241855d16d105de01c817686a717740ed833d06a5110e286844295d3140c57445f98a2a118c2fc44a98a1e12a2673c4530fc919ce2d68672846b031c0534233846608d2339c51d0c1907f633981fc99cb13cc2194cdd80560942583c2ad160d2b6e2878ada884714142f942838222116c1418422966b118443a4827966a209c14f8856974b33745d24443888617ca671c3b70a951b262298b6d0d912c1e28b8b0690df11843f347e18fc221bc231845b10d521be441845910dd2cd614a8b3499c3337c41d829d1019337e14f82a10fe51f863f587e708ae1f8258dc5211635329608d8ca499bb0a5466dc293101933662d682c7163d335e4f38a2d02922972666c0dd01e63332160c2c119a13356026801e825716cc13041298ace08c415c8b1d02562ce40948b0e879b16cc1e64cd38c7a1a9a668c11b0515333e276857496672ccc04245a3845a0a32256c5a3095912ce01d803d096519b60d0866d0c9507f615581fc96672ccc1d64187830e06aa666cb8b01d92b4606f80e68b630b0c360452b890a144435b4235846a007a258c5b109610b1629582c515a1278e0a189e29803017c02c82228b23033c04743538a021ada16ec2dd06a50db64ea8a2102be29a2176c59105d90d8e1b1836d09e90bb62858ae905da12725adc1c503552d1e27584ef09e62d1a108c1a904211b062d886c08037006c05342ed832a0bb237ec49f1802065a296c52d0df914660f082bd051d13665aa83c108a62d6c38041d98a32086c0ec84d8999713dc2be849689b30d0426c81fc8f67132c3d946df890a1b7a56dc5d915b506460db8190999303d43934b57862a2d5a62bc03718ad2bf607d8afc8dd7163c3754049866201221e6c5e507990b8601e82e086bb0cfc1ae42b18bba0ac25ebc0f517ad2f4e0e98bd2998303e46604cb781fa32da659c32f1965318605b8c6098bf0c7c62f4c3b835e30ea314c0f50c51331e07d80e4977302c45dc43a586320e9259bc0f906f1068e0da81a28a4f06dc29345998b322cda647c1cd191d066e0e6819a98cf042463740a9818a02a2631c1cb18cd316e1998c62972b06bc5ca417382e6316a1e9c51107a5130628184c0998b07240cc4af38b362bca253c59b094d1b6607986d8894b166c25246d78b561b5a101c1c30405029606280a4980b00c460244478a1a111a5b3c32716cd094e193825295ef00ac57b4cc38a5a028c10b4adb890a2b6c2fd4ae185762b82655c5a119550fa60e783e897932f241794c8f8666323a660c3f101c203c2052c071176e14b40524cbf8b5e12c25bfc19716fe06622c1c583093932f6065839702e62ada0cdc499033532ee0828622997313ac27983a6996f09040754cb586aa0ef2659c02d01a20d9c032801905e5325e0688c9680eb01d40474cb1803a0662657c51f0686141c27a4cad8b562c7a655c61115a91bde2f286f69953048c08f8b0e84030804064807a994f0ca41864ca585720a2a092c5090249328e0638ab69943146c256442f886605a42174c9f8c9e18e2620c0dd18813276079862e9937036c0724c9980be016c0c04c9786ce023a64ac359192701a405880849923060c0d04c6180da31821ddc3bb05e52b2e56582fe991f12642674c8d8672106a645c0dd01e60fac5e04c8982da0602643c3670779321606e80f30c7a0392641c06b0109320607d814d0e4d31fe2208c7d878a10ca63dc109018e060263cc109030131060798c4098ef131463ac5030a9131ce08584009883039431c8645188131c620d8b258c222c92393c0dd15f9095612c82550ae902a65db82bd015110c61e284308e4b1c9c392806498df0cd420d4c6d806e15aa008c011002a0192007c00f00260192123c247048a15d25e3c9a5178d31ae1ad80848dcf016402e86e698d30cd406a83bc96af00dc16c8b5698cf09140cd4c6583a6133a03bc0fb178501d603a807709e9318e24c82f298c30e0404b46258046189262fc2d909460bf259dc17116751bce1e1840a841711c437942018402082c27a466581be2f7a0c8c1830cde19940c8821b03412d0607f80e51682103a185c39b061531760d781830325316e1cd8ab698b303cc06e81571781315e34c8b2100060bea1bbc3bd0a0e0dda57ec17d15fa039262ac06d0129314e46d84a311c931461f88906989f0b44169895892db0b44164896c989b09c457d4c4b80762ed211ec23d126a090c46f4c498166231a623c357017a022a622c23f01fa039a621c0f3188303740764c3f8ace15c40b58264987b0b444bb4b4b85a2237a498c9311696250261dc243172930e608180fb11d130de0628071014930d603580829763121c2468bb09867030c05a88c6986305b410b423d847e08f446c4931837206d4498466183061982617c0b90182229a616c6230c4218ac5e3c63b178d30ae01888bc815301c40544c299852259c0d88952985306f40da8944982f0cac60b4c2791ca0fc44694c2580b6016413d4c2380c2018c13d4b4381de2d0c2074629817201ac0a080830c5205f2610c4870912074c267806104f52bee243848d15f5307e2498920983b00dc01988fe9837159c2b784890916101c202839306193066243848d039a066a1ccc5f10731305e244848b07f60c3a60ac0d10a990d961b28c13865e0bca608c5670ae21224246825f04c2) (ReplayFast.packedGroup 6 0x262424989428c53307c496431389de15c4684427582ea0a32139c16b15e101562118054834f074442a405580aa185413981a7134509ce02a827303a6122424384cf06721a743148c2080ab09d43e5805504e6139426e83130b9230340678c14862709d41398271108e31340d38b9284eb09cc13a873f06261a76243848903a61a7239fc27500aa09cc2b784870916158418983330b9a199e32a82f284eb09d4189c27309ca15c424384dd091a158414f82a10ff209c41288cc5171109d613981d30ade121c244856104ea09cc2b7856116a109d660884ce80ab1234243827300aa09d4136819904e60c4c0d386670c2a12242b0873f17a6268a39fc48709120cc463289a28ccf0154139831304ea09b40d384870912199c30a89a30d3b0ccc267466780aa09d4314c56f16ed0c4e139805504e209d613a87ef102909d6150885880ab13bc2b8827500aa0134684427595da1a7413981a70c522e6413a831304361cfa189c487091212344b3889f03a6343458284cf065a0ccc19c8021017225144998313066e257c4ae8963006a06bc4b082d9020618841ab86668e7f0a84411427584e62e640d38487189a09c413a873f0ea21d4c41088170996343a39fc27304e2069c14e821b0ec230344b346298d3a09cc0d384ef0e821cfc2d18629181a3082314c8af120e18a448a469d95da1a72608c33907c9303613a87b29813226448d81ef122d1a76604827309de15c434e828d023e048c6068c11173222640f8891a9823047c0918c0d15e209ca606c48d0916015466a4c098ae213bc146873f8e821cfc6544979838e06aa41ec2d112ee15044bc481183860f3a139c2730ac215c4125823d0ff20a84423427384e6139424384dd091a34145828b8884e709cc27284dd1a06174e682854a84e7174c40882728ba7159c2b085d50a7e174a139c1a7107a159c2b082730ba21514607483d925a09ce2a181d58a7e30220d3c27303aa069a408c02b066a312c2b3857101aa042403281c104c107562b38571090e2bdc13041a784e615842b8824f0ace158425a82731022174441e85450baa30340d38d1301aa042460841a7834e0752606cd130ace12d4139856110221754606883d111e13bc06a81810d3a1fba689c567096a09cc2b088110ba220f42a28d06979b0d9c17948418ade15841f3483d896a09cc27284dd176a152a408c4b504e6204468286151081204625a84dd09ca2e22139c4b509ca137440885490c2a12d426e84e5102209c4447854b1a2620f40168272907b12d426e84e5102215242e583bb8ac215bc1f24273890e122c19783bb04e5204641e8d171022122468a84b509ba13942a380d70ade121c24585611a0a250c2498989005a0cbc17983e91799204644784870542204268bc83d0c2934563e284b70f91344e14f8760907b09c4447829f10793426654828c9053139426e85471052035c1394bb58ace15c4244848d04be080c5da4c1f983e245a2f4c48d0916342224ac5e90929344626e8561026a17ca02bc05700a6159c2b785710ada158409880809a1f063c4a04d0d838e0f3a685c5670ade15c42b6856102ce0202684c1210d7d30466088180908315c42b0824f090e12244d1894312f223c412088409a0f313c48e82cf12353416243848d1989340e243848d160934062b7856119ff0cc41f14b29800e331a422c4871651210e19b88549083211442084b710852e9e27184eb0a912ca61e1858f17192b9619a8b2889532c9c36784a8958308cc57244cd87822e9a265c4cb099a01922b1c55f0ac607f255ccac113ee0e0455c4cfd93e60e1c55a4ac395862af41c089fa99f71d1404987108bf716ac1e581fc8b530d2c2fd4523809e014c655841b07a316ac1e181fc8687147c01e803906860f42256c5230b5212ca22cc51f09c20e3c2a342a7898612b20fec03d081507761f683f1147d058e153845902c60d040ee811108520b4c0fe86bc999f10e4542457f8afe1bfa2fdc529074d129e2fd86cf094d2db6194830e911b12d41e9469f8b3e1a7a21ac5e3199e10d242ac489090e133a405c80b111a0a4c42a4b05839a0662446c80b05422c8c446469f8a222c12269c4530b3a134a32bc073003d156e5b684248557046c2d141d9855607620b1c1110682058c32b83510cfe10a42ad869e9947059465144a5896e1292665c1b71995212614a884886070c0c1ce4ce5824e33942d1461f8c3e06922ffc517055a17fa67cc13306dd134630c84d0971703740798b8a8a7314e427a4cf78a0e2c0267acc010d5933a61a08ce899e70cac1874cf18c2617aa677cb83193933b61c08a3899d727ec0a48a3e8af709a42bd85ba99d3145426c447788ee1a1a1a7c11d069d2ece08e8bb28ce70b1c339449d8b1e12722f5c5050bd52f462a5854f0a0a1852330c1af0cc11926324866b17a1318e0348094986300d45904be3866200b401c80c907d12e2630a854896e3164c1284b438b262dc258dc0dd0c49049622581249603179458d43478b3a0d1a254c59b095104a627781288317062c63146c5806a2f8a22ec4b708ba1662159c4fb096e0acc36285988d9703ec31245ef81ba2e22211c58b08451176362845c8bd31b2c2f444238896108a2eec16f1861163628f83a089f303e45a144978b1a17ba22ec57909f2125a1a3c51508ba1802046c08d068e))) (q (q (ReplayFast.packedGroup 6 0x12342b087e30be62394582812f1a2224e4128828d0ce1026604c809109ca13b42778571090e122408883a11322239412681350cae0d540978d11051a10641d7887310a60a6c401441990e2200414d884c875f008c19180b7006212e41d780f311fd0936048848709160932088c4e509da15bc243848909161584129832707460bcc04ecc17171d026604884e509da15bc2438489091615844c58253064e0e8c1798c1706aa24044738655193a229c31f862d1925017e17b81110fe2017c04c899b06360bd4473809d12fa24040ae8c40813b239c27684e501220e842b88489091a158404e82030ff210644b98d051276093c120882c883312243c780d3005a1b4c198856f0ac20f8c09a8d0b15e10276018809112c230cc4cd81bd0136240204cc56f090e122c2b0832f06ca0354179835501322ee409f88668133248401888af0636026444f80b5037a248444a8893013703cc58d4099924222bc048809b112e01b4074809d007e026404b409d92420d94455802d013a07d4408889d094607ec451889701d201b404885670ade15c42b684890ac2225420c88ad02de1c7c0404419883e0fd45dd409b92420d9417a856709ca13b42b7809b085e05a40b383a7115a1834487409d9242225c074806d013a026631a863d01322252074c1531129026e1b280d510d1017e17a805f016202d407489210a86227a02fc48709160ccc179835505ea017c3158635192603a41b280d51242150c44f8419013604fc434c56f0ac2219e0c0882582120f8a20cc1f503ee343444e40e9812221a202fc48709160ccc179835505ea024427284ed00be04fc5dc8867124214fc4584099993a224a02fc63d090e0bd4048856f091a158402f800700d221a41b2892107c6224c1d880e9160a08f202fc09105ea2094243848b06660bcc1aa85670912026431989a5010a21a406a853f15e2060402f8419099d21a627284ed10cf0e8445384ef0ae2121c2468561025e3444582828d04a2239c338893a904b121c245833305e607d46868825129a07dc4b081d10fc620be27684dd06ea0334111482583ea34344908543104a008444e81f7113d209641780d503ea343401889451092251c0dd882518f2253a424c0d515e120be06a803103ee150c4178af112b120be0d9882518f2258a412c31919751fc6243848b124a0cbc49082f311320d5403480b1010a18ac31e812191ae327447a411185ea00c404882f70ace1394276856f090e12241d480b7062e0e84088812112520f6c49387e3125a235c47a840701fe0fc458d8867097221a23f1c48709160ccc3c4c44905e5048608882f709da0bd4272809107520e84243848b024209362f9824d0d47015c179424d889217ca090c4ef0ae2121c2468561025e04d4688828d11d60934243848d033a19c449f411189da0bd4272809107520e8418b82f709de15c4243848d086e044409085f3025e344414688d5175e0674486867184862094417829b0fe1195e2b784870916158433845f389da121c26e848b06ea340417941219216048405b889900d20d645994121886e13b4272809107520e8401684dd091a122c2b088f50be61e243c886570242045c3f1815f02ba24ac48f86a3125d1e2647a88d709da139404883a9074202dc246848b125e1e2409088490872327466983ac8f1313b427280910742121c244805300a200ec3c4878f0ea2171c26748498f1632a442446a38c0a11fa088c4370ade121c245856102220d54338ccff05e5044617a8317016e0eb4351863118c202dc1d686a50ce213b4272809107520e84088495d8ade212e2b083e28223043c21d811109de15c4146884a9293219445644f987e213e2490c48709160cbc5e6490f80aa159c2b7848904a6102c43248fd93320e044c744958afa13dc24a43ed969a23f41f683ef11fd23f64c683f51205199e2b784870916158419986668f132494493809109ca13b401e88c311ea0e843c4892291c70e0c1c3898a85ef0bdc47148c38ace15bc01e840690b300e45bd47298912122c5b64657891a122c0148656840b070c10283ce8b6f16dc40542f785ee2ed44ae82f7059e25ba023c02303de020c5e387290012011c31042f791fa0bdc31d8c9c908f01a40414207840e2cea421c13507cd19a612180e68c8f121c246819885ef15bc2b0864705ee095c47e897b1886052c0aa8921121e04c41f343b183a6173442142f7929200d433486470046159c2b8856d0912158447e826501e6037462180f107d626244ae81b116a2261c4c1884700ba02bc42c82e10c42230c4c081f705ee0ec2423c13f108e060446181491241260e07980dd01e20fac2b385710ada12242b0806102160b844c28bcb130121662b385710ada12242b0805d015e032c17088590c41211e09f8181124202fc0a08621121e32f44c18173108d2d461f5848909160fbc1fa898519e626024c4c1cf13122e444614989827e05245d6892092ab00d40da862090b3260c423c3171301208e0f98b94834306cc0d0411982322c3a410c0b3017e22fa40bc0390076085a40ac4490779092e2b88487091a1584662824a8d632e6c20986b10c76039c62988ee8ff31d844c547518ea2248a3f7c7ef064a0c8c4cb47ef973a267a1b2c48709160d923b0c99b094625323a8c919094624b23a0c9a312aa128c4c9473f9346) (ReplayFast.packedGroup 6 0x17a42b384e509da13bc26e8489091a122c0b5816502da0264046860d06ea007c1cc834d183a243c2a2898f120a268447688ad12ca0c6c05d809a80af021c17b836507b600c40448131026a017c20f806100c60c9c3f780c7007200b42b384e50ade13bc246848b0102060400f816b02da027c1a68c1d080e18341f683cf00aa243c4a889491332267448289a111da06d401080bd01fe2b72018c08700620bdc04e83db026a015c20f409d813a15bc2b08824813b02744598181027e310445a409d890e122c02e81a681130bdc0188047010e022421783330116122c24382f309120f6c08485c70cea22cc04e84cf07d6071c0c080db02ce05bc45a88b718b2232a06dc5670ae20972044c2f70666121c24582f3010e00b427684dd018e022406d83db02120dd404c818081b710bc17b40898a7e011a043c04700620bdc2b78561117202242a0808b010e0d941d783e28117172434e408785ee011c01888b911ae247407e89250046121c245808906660bcc1aa84b50ade158448d80c30376022c42a85c70c26249c33383e3064222641ce843701b6245c60c823b0242246401a8621134a18ec043800701cd048648e891b1a1a083c165891e81b715c42438561031a090412787f7092a1fd2045c91d1236249446b80fd0916121c19982f3007200b427684dd091a071c0e68919122e302c045892707b60dd4038801f01b6039c0c88640811700d448d80c311ae008c20683210cce0e74330408981160484044820509120e643a883650ade15c42b083e317c6302c127883681130cbc49083650116245c2b78561181202241f14121925a249419188d70242226405e8433097203f407f891d17c6249a25cc08b122e081448c8183006a24b40dc8025005a188431d84b91786242a25cc2051232032401c848d091601e400f88f501b61b12219c4e509ba152a090c8d709ca137409080fd01fe24744938be30a95048601c848b091a00b4038801f124a24b4045891703720484061891b122e081448c818301b601c406288d711ea2f6431c8668824324b404589170372249419181210072122c246802d00e2007c06d862511ad048601988f4811724b427284dd0ba600e4016856f065e0d94065808b03962bec032810b16e9022e244839912460c6c49088990042121c246891d1a0a067457b891b0476246405d88d701fa03ac31d8954808f00c4023892e8113235c243848b05e60d5444c81210c7e18b4331808b011202ec004891b0a4e2f8c48e43af92420cbc2a1839d1132246c05d848709160bcc1aa83b111ae247407e808b0c5618f4075823b1832302a1cec487091a2c1460441a785e6027627684dd17f90266246848b007201c404e404785ee00b424483af0662011c04c839d082a1b8c0d3439d813203540848c670302233c2b3856f091205b42058399872a094a04cc3db0cae00b427684dd01320dd204ec08d003d02662b78571091a122c467803900e2007c09780e2811b15bc2b8816501c5020601c856f0ae20274071404787b6195c084833109ca13b426e8489008e02340408375082a033437183a119120e72023c3b107b6195c19885431242035408485670ade15c424384890ac20e6463384cf191e0edc0d6824f008e094c04c439987620cc406a83990212312c3d943af85ee0ebc217c333083d0ebe1d78418883f15bc243848b0ac22e3c179441989ba13942a343af85ee15bc1b2884a808f22cc44888c1117e22ec07e8cb7048202ec5c18046849b22d462088b2834f042406a856709ca13742b08549049a0fa42e88c67034e233a126c489007200ec46288cd117a128c3d741a78ace15bc04cc18102da102a040c331011a13741ed865709da0dd40668109005a159c27280810996182421f8039121e232a046c4e509ba069c2a6405f88821afa018c2f700be026417b8031012215bc243848b0ac202341f18449026a1a8a046c48906f6094c47188fd005a13b424384dd09160cc41ed82f306ea04bc2b7857109da038c26e8375019a1234245808d003e31e42b3857102de2ce2040c56f09ba121c245833105e613b41ed8375025e15c421980e3019a0424016848d011a007c028803b01020604084816f08ea31c2040c4e509de121c244847908fe10542ee84cf105e2f42018c2f709da15bc2b0836501aa0f8c0848031085e0602018c56f06ca15841f1832f06f6042424482530ace00c4227890f081632ac20d403186ca03541bd89210912094c0408051090e12340cc856f0ac20f8c06a8109030200ec2b3857118960ec4498803102de0992018c031120a04444c788ed134202c418d809a823303cc2f740818ade15841f18109012200b42b385710ada020404ec09d0301045e1bd8864822322941c388ac813312241bd825312460e043f8405f85ee121c244848b00be02644918253064e0bcc1aa811112420e4c44c892b1772057c47a4111890e122c19382f30912094c04884e509da15bc2b083a3182e23d432a83551132324c3158c8511ad026617b848709160264197892105e60d5408888a511fe324c315863d193a2392088c92101aa0d94048802d022200f42b3856f0ae215b42b08080822300f4434809d822e046204cc09105ee1394276856f090e1224245856101320ccc179811104a602741d1411185ee026404884ed09ca0e8424384ef0ae2)) (q (ReplayFast.packedGroup 6 0xbdc00084dd07b6195c276800306ea150c002862b0c7a327448382f700020014315863d010200c407d80eb04762ec41ed865700461374276800306ea15144c98943037231b2040c2f7000213741ed865709da000c1ba8077891201da002c4dd05ee00041ed865709da000c1ba84890136021c00288a500ef0edc12940058136021c03b803101f60bdc00084dd07b6195c276800306ea150c1aa80411926021400280070c4a027c640848901020e6445a409f80020bdc244818d0732027c488418d918a305c465409f89120e6465e898e81370bdc00084dd07b6195c276800306ea150c1aa8031115e01046498915119a32f4044c9a11902241a043c037006203ec17b800107b6195c0018355063601dc04d8625000e021444a407789ba0bdc00083db0cae13b4001837501ae0cc401681bf037206d403b88a118e6227203bc2f7000213741ed865709da000c1ba854306aa324c6828931040a22ea020c0b900ee2e0c6414003819e12342438cc505ee24840008331006200b427284ed0ae21584128800300822f8c1f4809d007600f41d08087011223fc45a88f70702090c3aa408980620bdc00083db0cae0d5406e8c9d15fa18fc32181490cc61a0c46488bb117a30ec150843c810f00c404e88c712020524664405f862e2c82022c31b1641010617b803112420104060804480830bdc001803101f612342438cc5047a03ac31d863d124212244b68203008a010425a883c808b0b444b94041806230f417b800100be0f6c32b8355064625540448bdd1855000e01888d3169600c407a82f70002248447383db019e195c1aa8331005a2f8c1f488b3007a05244728317010d00064ae82f70fc6121c2468001035a01040cc80028083000404f82f712ba0d943f78031090e12342458045037a06e4020836b05e60c9c0c6825703563314164895a8357236449b88f7127203740a584f8808300040c68001008a06e404f81ad037a06dc02081aa836f121c2468199126506ae244848d035607d412b8031040a191c46c889b126e23dc45d814b18c62b9c621418d835a121c24681991261011600081ad013e121c24688ef03320112025c0c9040d01160228041006224c412b897f120e052c3934003933e06e449e4001800223a40188c39038a307417b895d06ca265c06087ef0596244c00181331151000e000803105ee25741b287ef11d22f5c4814001813e0bdc4ae83650fde071460e80310206121c245800306aa0bcc0258001031a2bfc6138c1d0206063459785b50c4218ec075823b184500064ae82f706ca1fbc0e2800306aa012c243848b05e6014c04f8c1d036e00c4081802d091204cc225831304ba235417e80010f621dac3d387ad053209fc25b86b104ae238217ecc1d0206309c57f425d82060b2c04d88f280970bdc1b28031013a2ea4617400385ee25741b281c50062122400180c1017e0274617896106d608143fc88608007257417b83650fde06dc0e28003183a00c4081825d05fa0634025868b06ca0ed447342fd8062040c17b848906d60bf4472865b0d66188c20782f90efd0bf61bd82f706ca00c447388e5070222cc5db813f02f909764ae82f706ca1fbc0e28c1d0062040c011804b0d162bfc1da825c842b2ca4042418d8046008444940038062040c17b8365090e063410a825d075a1a9c34586b30826000c4728023183a012a001c69718da000c17e84b70f4d097617b836513160fc4480421585ee0d940188571090e12342b080c1017e30bc4b0836b198a239c49d8251048620aa0c6c103081e1abc349818d018202fc04e898b12c20c041028760831b103c35a818d18ae262a0e2c2f7042a25720dbc03102060bdc4ae8365090e1224245899b018206dc12983270dc60dec17983eb06aa06320dbc991006e00c417b895d06ca266c06081030fde23bc011834c813f0bdc4ae83650fde00c4243848b013e06dc0e2825d133e266c45780c106d623bc1798023064e264401b834d80ae2bfa12ec2f712ba06dc0e28031013e0d943f7848709160d344ba89731142237c060836b00460bcc193825c869b257417b81b7038a159c2b085d50062027c1b287ef069a16dc4cb88e911520304099862501be244a1a6c2f7090e122c2b78561171e0bcc19385670baa00dc2db898c8597037c31241b7890e12340d681b7037e06e40cc8934836f25dc0dd81b712ce34144a041c5806202e401085670ac2175404f82f712ba0d943f78489091a07144bb880b11de0b34607826912fe03ac101863f1862254a0e2c2f712ba0d940e28975006202e4010809f0fde085412ec971006e2bfc1f888fa838b159c2b085d5038a16dc47441c58062159c2b085d5013e0bdc4ae83650fde08542db81c513190856243848b064e1e220e2c1bf006202e40108487091a00dc310863b01d632dc11d819d1279069e27284ef091212340e281ab0802095c06b821483230fc4207418d86420eb4596840e82430b5445040fd817e02e444f40db8292241a01ac037006a252a04fc103020225d204ec0c118910226244848d0c4224c44b68203189d021e45988e511ce0e0432e405f8046009446c4057933e31444c8404792c20b544b9403185ee011c04380890062015c02f4099987e060202fc95d018e042402f81808103241c18d88fe80bf042401c802d018e0cc403281ad0cae) (ReplayFast.packedGroup 6 0xfd417d86950c76327446e402b804202c40578031008200d42a188cd066a00f45da8109015e000424381cf07d200ac45d84930f5101060848055030204fc0208205049901062a18041119a231425188bc80ab150c19a80630002121c244820501022334015805480c7151402088ce80ab1ee424988ba8083042404c4031804202ec001891b0a8a24ba010c021114a000c44c80310082305c0b68891016e229c3948329183501060188021114a000c44c856709ca13b42b7848909160104202832b061a015444883a3016a227c2a288b080ab00f400188990ace13942778571091a122c0b58165011a028405188a3051e183400f874300a901062b384e509da15c42b6848909161584394831105c20e8c2968063079e30fa018c56f00020b942b08021114a00c44568c1707c900c601088a50006226405785670ade113c0188c79080900c600082e50ace15bc2b8856d09121584170832b07c9008644a80010ace15bc17a82d911260374018844f07ea102c020807100ee22440af8387004101de1fa800105b200fc02180af156e0dec17d86770c9a03c2038c04107ea225c0ab87e480830fd4227800105b20bd400188990ace13942b785710ac204fc0108111112205ac0b2860d086a045c02a4031800622644568031112205b4020800105ca15bc2b0810907c901060018899015e0602018c001112a0b942b7856100620f9c0018899016a227c449803f0262225c07485ef0476090c5d8889a806302dc45380b5113e150c45780031132224c06e800105b200fc02182e50ade15841f983e7086e04c444b80e900da32745ef86390c7e193c346811505d612441ae4003806202e444a8043185e02cc4488003040a22742a188af006a22942518087112e0504020800105b200e4057889300e20fc4454833500ed021e0008035114a0b6465e8893115a05341fa807195961b62020c001090e122401587b90926226a018c0af00820274038803100020b9427684dd19f2023a018c04100620272042c00105ca0eea040c03b00ed008601f80430041010600180b300821514467407787d22ed201ac39500690106018856102660004172856f07cd00d6244848b194d00c6038803900522c3c2b7857101c5008601080ee805b19b407640218c961a6417d4003817e030441080fd00062582002c00105ca2102001c00105ca15bc2b083e706d22ea2000c03105ee00041ed80211242000c07e80050cae0d54016863b008e327444a402d8062001407d82f700020084490800301fa01dc01a84b500460cc401684870912010408581a718523074310831b1326172c40584bd0976221a03bc02105ee00041ed80770cad0106018800501f60bdc00080211242000c07e8035004612240208081082a1b8c60e8085037e0b54310831b12bd02160028003006225644b888fb037a0c6c5eb408185ee00844908041000200c4001803501fa001407d802307b6195c244880b076e094c040895912e206f401b831b0c410206002800305ee00041ed865706aa00c40df82d504d2257c18d8bda8083000c0188121113d00d60188021000605ec01a81d5006a00c40018c0e806b00c417b800107b60084490800301fa001407d865706aa0cc42b3856f02160ec4457803500820bd448a80470cb205f406d89a3119a172c65e840b0835011e4d2863b042900d600280010062264460b80888043137427280030a96000417b80210b9a1a72010c0810062001407d802300060bdc000833109ca121c26e84890a9a171c64784cf00a206b40e3802104a600d4023863d0c46021418b8973196e24ea042c005127232dc4b84047810200c400182f700020f6c32b83550d4e011c1da831712be0b544b840478062000c0234081800600c406080bf12c10086018800305ee00041ed865706aa0dec01086a70756011a010c4dd05ee00041ed865709da0dd4018800501f600b4272863d010200841d040818c7a137417b800107b6195c27683750062001407d802d09ca305c1d1802180e2326c587400580060bdc00080310912237400286e3082a020434e802081030bdc0008489000a0f6c12980030cae139426e8ce2800b0bdc01888e5000a000c46e84dd09ca0b5446f88f10116152a002c0310006000446e800511de0ec4010c2d511bd001617b800100062374198802d09ca13bc244802111be042c0d3800511b6032c2518213116607dc40e40218006237416a8030800b0c6c00182f7000223740de8921112600c41ed8037017e195c1aa802d02160014459803915ca072c46c81ef0dba03d4469400585ee0004198810b005a100446d84a311260f6c00188dd0cae0d5427284ef0912024464981f7042618ac3a5866b00ca068c0e5818311b1000e17b800107b6195c198802d09da1374001837501ae150c00288ef0102239401081bf036a237c63988da804300c400282f70002021446f81010006224c05c802109ba0f6c32b84ed06ea150c47780d706aa31b431582cd1926320c47088b3040e2352042c03100060bdc0008005112602e4010833109ba0f6c32b84ed06ea150c47780d706aa00b45f183e9116600bc01e8c9311a6239431580f50ad5001617b800109ba0f6c32b84ed00060dd42a180310ae212242b08005017202cc4578891073208145f188a5113a341412788a10946226c1208836800b)))) (q (q (q (ReplayFast.packedGroup 6 0xec12d430588a62012180c4e109b600e401e83a685fb0bf459a87e685fb116c67342f783e6124c40442f589c6136c40b42ed88ae1ffa175ca1702922732117c22f03310b8660189dc85ab11bc5e742cd8262295a165c2bb16490a0e1018b7483a707340e980da844f03a42a6417d8afa1bfa051c0a30896223c150880e81470b2c14180a30882112c1ec83c3077e1124405888502fa126c166417d886e120c27b857d16d21be437886b905aa216c43a8831067e0704210810f08b61f940be85f70d6e075c58e8299109d05f621b8b690de22b5c0be8b07044e2064576884e85ab10dc5b486f115ae15f42ce817d160e134c40d883315da089c42842cd906a21dc43e885f174615fa165c0a30ae6202c1388af4857b12cc3e042838896112422083c3077e028c21b880b10f2220443182a7067e0a0c30c870709b22c9c28b888b168a207a051c44108960af422483bf0ae60f0c43c82a7086e028c380835105050a9e22988808507220437a88628147165c21b8b0d10da1ed4440845316aa0a9c2fe851711160a9440f8b2b10ae0a0c05187e8857b11041e182cb10ea165c2b98449088210dc16a8b0710360b3459582a5057a21bc2fe42d58aee1c0430b8a8510b90b3658685770b2e1124220843710d621443ce885d09fa0aa42fe8b1308c221fc3f380a38352028a165c5770b2e0f0c2b983bf089210dc5b584cd0596116c3f2885b10622a140e086f1021e2b5c14c884f0a322c1c40c42cb886e13341e183bf16d6116c3f28ca5052a301a089c06b022506fe06e8c448323031c0b9409581f20c640c8402d81c2054c08a4009837e332a003c1b10c9218d404a8007001200b2119c16f0d59028e2928b9f060a028c161821703c608cc2d841c98392036a0e0c33f199e10e421341878382061a15ac4c50a8d0ac653c8a75094629c2153c50f16a909fe1e986cf161909ce1e186de84bb30ec12186630c7e07120d3c59f05f21444228834107820fdc1c44035806a069a129c03515c9094601a8312849f00d4414424d806a2b0211cc035047108ce01a8232842b00d41e64129806a04a2103c03505d9081601a8ade840700d426a41ef806a2d920edc0350da5076601a8b1483ab00d41e4401f806a007a043c35b010d074634f86cf068d017e01b805e808f02e4023417d8afa05f20b5c4f102d5071e0638272838b03cc1bc41b981be311204fc0cb013d06de0d78c90835b11ac2d441ab8b261bda0d1c59317dd05960b28bfa831b119c2fd417d8bae15720b5c4e3168d056e2ed81d881df009c5ab405f8182017a014c039007a00a41cf80ef08fa0d2c2c64121947a27e40a48a6a822328f40a989f881fb050c4df40ef81de00a423287b7007200f4074839f089e1e743bd851f074203f421c85df0f6903f608887af09e60cfc38d81210e920ad4289870106a219fc1e182b1084a03f43b6810f0b461d6c405810f0e36013c026803900a2060413d8a4704d2278a090c1110f5e166c2878485067e176401582a50c021cdc38285010d6e076c15b876c822316bc25940ef868600a2075c03d0b4a105458540e989b613841d0402980521eda04dc0dd01e62f7a014c0290e361e340748481079603ac3bd80ef0f5603f440585970bf21c0c355809b081a04443da811715b21d6a08bc50904c5044620685970bf21c0c35587050796145401e803b0aee04442de84b5197e1ebc24282690eb633943b683530e6d026e1e5803d013503f601e84150b4a101a077c01900a6123c17980ef081a1054405857901fa04462cb8bf30bf103f601e803b096a12dc25887ae81df0f2c01e83df0abe101a075c3cb007a026c1a283cb0a0e0dbc1ee873716de1db4221829b0f6903a638d846301d203bc07680ea81df118c0268013007204444f8843f0ef60d6404789a6805311fc3db80290e361e743c68589068203b407580ef0c3a1c041a880fd022300f40a4810194660e0451b40fd8f3a1c6c00a8013007227040a089cd085204b41df83c10f2a158c5c640ef8072053c0a589c081db013c026818081d700f401c8a6313ae0e0452f40e9807a00e455c40db8b26093a05fc22b0b66135a005c6370d32025c00582fa81430b6418a82ea813f0e54053409d8bca08b4581409b8b66101a04ccaa713ce0e045554065806a01941f481d10ba1024628184c50b0502365ae84c30b4e184459282570ba1022e4d781f314e502261188264810f0d6454840818b262baa03bc51b054d01c60ad81531445018e4eb8157137101562b983e6808729144e98a1c8083028c65c8cc2807f019401ac735006a0a743ac40358b2608ac66e4031807615cc2b48264805700ec01c84f309d2085a014c02908b6118c3c540298e2a115c38c402182b23152001c00300020b942b78561004200a442188f48053008400082e50ade1584014813307cd00a604280210052000c01f80af00020b942b78571090e1234071802b0062235c45c80dd016e02d4492891b066a33142a18081122e18a448c824301ce2efc62e40318ade008400082e50ac2210a015c029091a122c42c4021810a00ac01080bd0176258405888c7040a000c49280af0ace15c4018827304c900c601080bd01762ed44b0402b815e000417284ed066a00c40158c6908920dda015c0010056008405d80b1117e00d44af82d911f2010c1bd839712ca) (ReplayFast.packedGroup 6 0x2bd4682823d0ebe0a6c3954209810a139426e85cd0a8d076e0ed857115ea0944678882683b700d40ed80d509ba158404283350b9608242f6815083b7001412880850ae2092c0ed8af50896209a0edc035082e076a125c4e509ba092c2e3854a849700d409a824b09ba15c457a85610bda209a125c5cb0b9a10bc0324035806a312c67880350866092c0a8c251104d000600082e5090e122439f8150806b09c401a800480cb000424389a311620bdc4a140358866073c04285cd0216172c2b384e50ae213742b08253082e019421e8441026e151c12780d7006a2ce411182c31692003a129c433010a042c5d884dd0b96073c2e6800105ca13b45ff836906e60cd401a825304462d2421a436989ba02142e585cd09ca0da42a3443d8b22004c127443589ba15842f6800105ca121c47889430e7e1e84121883e8867021421985cb1a0d10ce49782d312d110be00082e509ba12340e58b7e8853202c3d584b70f5d0e96029805110a90d6e59b869107490d1e2988538851f0d6c14741bb83760d1a189c5e5050e0c4a147c47d162e120212fc28f04bd109e2a6854f0a36133a20ac51d0a3e11fa1fec55f082900de0da803684eb09d414443f989c62d3a0f1c4ab12f1040e08181e287c30ff41fc41e383c60f8407c89fe883f0144027827b06190ad628182b4874f00e401e83a6861f007418741c1821e070213bc48504ed10562b483e4882715dc2dc440f8b1e2ba2205c50b05e2163c37e428f96b60992094c2b9046204a414785a7167102460488808880f08ac132436f83c2088a1a6c3f706dd03fe07f834c87ef1384274854687c711642c643e18206078c50141bb836606ec53d428f8b0a16041188205051d0b6e16d8c5a8747072c0cb42d1852630d2142c4c9098e00fa0c4c1891989038e5f0828503ce038c00f4201872214f429a8200828f051c1d142c9876e147c63a8c1281ff0b4c1688a8a81cf03fc073429785a60b24547424985a62a7a0a3c147052e0a8c3ee414b8296092466b43c7958e28f41f88aba8707276c513814914a50dd62c98bec83ff13fc0ff42a78b2e1b942dd42798af216ea040c95d010214142ef4081810208e40408be7104d082613c8208850701845de41ef8aa200b2054c0d100e902065d28081174a07bc1508ce1060a164c340813916ea0f8c30a83f70236081409e8a6d0fa22be4054838283df2e94141808199c204e45ba812307c207bc04083c703aa01741ba428390f2223c1538ba519c2164c340828307c6185409e83f7023629b43f48bb707050f8e2f28caf040a0f8a1f9c53307e5101627084e90a990fce29d84f4829f28d452084a31451052e0a7814b0292279a0a7ca2d029e26fa1d3c51f074d0f7e19c83350a9d0db619883de863f000418f831513210bae01c803d073d088655d8acf1511087e10f8221007d09de2ec859b167e2c9a104c277007d07fe27b880882a31d043dd4065807201920a2c1ff041213d2038c36d02a228ec0a489f680c701c403182eb029a0512005c6d90016192a1f3c3e707070fcc6754071821e01c214cc0f3070507362d68298820703ec081416d839a05b20a8c14d02a226fa200c09b152501b6239839e805b01b40164305860a203a1fbc11b045f049c23e419f845e067a1f9c151029a270a195c32b19fa2b0a061c0b7018627821f4c5cd04250f9e5128a6d02be276205ec0bb017a2a5a056c17101590f7e19a837087bb28ac0a58a8e879f02cc05c89a8877731045034399873229921d1c7d90f9a0a6c3ea4007816a001a1cec77b0f6a10e43ce43138c0e13d2088c11114a1084e10983a28287014c027841a82830e740a089cf029228620a0c1430282270a064c3130192050c0a089ba819327440a98a1a80cb032403243118776293207ec3cf062203f45234249944205744ea408f80e6023a117caf5045e09221e7c311142900462df85530b81003e008800f02590a6615d8b86828f1f3c14c87d28087051c02140558aca01520a2c151136d010e0218145138a057450743cd81be2bf21e5c9e1149a054c51543c994ae27840a48a2a8777295c0a08a2a875f02f405889f2848f164c26d84e7048e127a1bcc0c106f10eb64d9884713e5020e623808300d227a21d5c00f011d06860c181a0828f05140a3814f029626da1d1ca5705a22a32191c323158a0c6c55a432386460c5c55f439d949627640a98a24873327cc0a48a3886f302cc4f942cf865e0b3a1bac19505e50b3e068837484270b4c1678a5a838315dc0e041e381f60de203ec1e300fa084a1c4c3f116810e0e06e80f0861707c4185437f83e2211a1bcc0ff01e6287a081c0f5020628021bac00f192d01161698a6e806f00dc022436b80a206621b2c22b15e90d76645841a86b717842f1847c86a7181430a434d94b20b3c52a434794fa06c454642158d2202820acc2310429051e5098a45029227220a2c14702b205140aa89b8828f010c0a181411379001e0fb800680e3018c0388141028e2702031c34700e2018a1a3c9c5141e057c524434599de020a195cac307060dfc4f7408b83da022a129c03904a5062e2e2818b07ad0c2e0118c2c82db12646588c5a8037031c0b6830b0736006a193c0d1065e321a038c14300e10c4e4e38a4302922842188ca47028205244e54305860a201a17ec2fd0fd621ec22a8882861b)) (q (ReplayFast.packedGroup 6 0x27a418a82d901de0b9c347866f0cfa000c11d840b0076277c4d689dd034208742a1800480d7013c63785b50076277c4e182f1136a3274320867d000608ec12089ad13b9019e5c58298808f0fac1f889f50b9a31ba016c48f0141006e12181c4800b281c0238a57005a00141e58a2b149a055454781c7151a06fc31c864505320fac0238a57145600b40028a4d02ae2a7c1e580c7028e31ec0c08a9900c2330400d8a94800b011c52b80c5008e295c515802d000a2a7c0af89e1140e03740b08a8f038e2a340b2820f14f603dc0dd81f5025e26bc65180e50c72190c32286270d060a640d283eb07ea11542508a9508761b8c1ca8086800b01ac54e80df008e295c5158147193204bc50389af01e6039431f862d00ce278403480b1014e324c1a28c6b152e0d540458a9317d22124141816d033e0bbc0024067808e295c0a38a0701be019c54a8a2b18f62a6418c838880cf01ac06f806680d7011c1664067808e295c04f8a9d008e295c0c889e1140e011c52b8a2b01e60394053863f152e18b406a8329072632d4649402d808e295c5158075153203e406f8a07012a2a7c05283f1152a01ac54e802d149a04bc0c889af011e01e2016c04714ae28ac03a8a9901f2037c50380e50c72193c31880a507e22a541f58095153e051c059847b083a04540168067046a2782035c04714ae28ac03a8a99014a0fc454a8095153e04c4526806b016602bc319406b808e295c09a89af026229340358a2b00ea2a6405283eb012a2a7c50380df01f2051c23d841d022a327c07240b38736030a057c04714ae04d44d78131149a281c06f8075153218ec32880e70522044a052ca0700ea2a6417b8a2a812b281c03a80951531023e0238a5701aa28ac1f583f1152a0ca41c980a505be0dda03ac04714ae04240a38be900ea2a740238a57026a26bc0988a4d140e023c54681b90c7e18b431c864f01be02f4168408f808e295c03a8a9d026a04c45158147140e03cc57880af0896023a03cca97014e278203ac04714ae04240a3807517d22a5a03aca2b00ea053454640758752051c0238a5700ea1f7c1ac8079135d01d621b804714ae051c03a813b00f303345784075828e1c6c21b804714ae0424515896b025e0db41b885f10fd2281c3e8829b06ba022c15187db0b9a062c3eb811f0246081a023c075149a02cc5038a2b008e32f403c8a9e808f28ac5038047152e030466440b3940e28ac06e89e10166052a03ac14701f605cc06080b901662a5c4d789e1176e01d41ca8a93140e2ea454a83550cc905ce02383cd140d030e4f0837b07262e840618a9682e30cb40f184ab061d051e0a38a2a829b281c11f8ccc80eb0c9c28f8074828f04fc1dd40df94560374503408f949a037c4d7814d0c7a2b440dc823b151a051c5f0808e829b18ac32982d08297011c57e40c582622a72053cbc51929027e09789ae80f301e407a80470c5e18e432286d907ea0a5c54a8171013d02961c98b66812b28ac1f782f6811f08ec12183a314e5011e09f817b06220f24515814d153e32f454b814b00f2029c0198a0701ba1b2c5158a0701ba023c4d7831d02f60f240a68a9f062232f454b814b027e01e405383dd008e2a740628aa1198e18fc32181730d360d541ab8a93014a0b6c1ed8a95012a2a62052ca73035e02920b9c6a9076903160da80a584ae29ea023ca2b140e023c4d7817b0792053454f8311197a2a5c0a5813f00f2029c1ac80470d4a0ed2047ca2b029a2a7c0bd83c907ba0c4409f896b018a029461b8173041a281c54a808f06aa0944200431d82f6084a0a5c321062e0c7454c8a9515260e6c1fd8b66814f02bc06080a7072e2a5a07dc0fb140d01d64b580d106ce0cbc03a85031791020e1d783ad075e020a080c101138103f607e814b050e003a067c0cf17e10b4616881128627043c0a043038a3a2f9217fc29105261fca17bc0f901ba2f020c3c18704c107660ec8303003d07f61b781fc8003000418942e580022f52164c001068d0a3e000828e84d700041f0420180020802054c0010151095600083f284a700041ba414580020512123c001048d01f6000807c831700040c54075800201d205fc001017d09460008362849f000467b424d80020932125c001160108f60008cae835700040d54209800209520fec00117f1076e00084d6834700040d1419d80020f5a03dc00100f5054600083fe810b00042ba406585b20bfa02bc4e309d6151a01ac2ef0331002e1f1839e800b0b242a7400381ee06cc1354001800a112c03280030ade159c02b803500a619d40fe800101da11d430a400180ca00d41d2803d0076139426e80010a91000e2258065010a014c01a8057009e106c22480030ace15c400586051671002e01a806500ae013c029844908361854001c3eb006a0e9401e831f0006013401c805302a20ef41bd892f1212233c4c988f10292002a0a8c035074a1062000c487091a3314000405780ae0192042c035007a159c2b781fd02860fb43ca4057806a0e9401e84870912230c3ca842900ad0196225857102a2019404241518ae2121c2468b05010b2dc40a840658ae2121c246819d085e2bd201ac005010a076c01a85cb189500d60ed8c4b006a04d410480850762076c0288487091a0664032420989ba15842f6808509de15c401a8131051a092c0ed876d0412) (ReplayFast.packedGroup 6 0x25601e80770bce113c21b8099005211b4234811d069e010e63e833b054a175c3db87af0ef61e543c684850a1e2c9c27e82f903a21c1438086d50d420e2c0fc82c30e91008604385e70062185403280430042026404a87b681330e74041c0eb01050256027804d030200f403b85d7089e11b4234834f0f5e1dec3ca878d090a143c59384fd067a0be438287010daa12a435081d7071602540fc87488043019404380310bce1854021804f009a06040b48021014902461188b388043019404380310bce185402180af009e01340c0844f08da11a40108067007a01dc01c8099055202443788ad7164e2c343cb409196d20a84048872c80430194027804d010e00c4021818108d211b420e85e70c2a02bc0b4803d00ee00ec01c87c50f361e4c17c809914fe28c44f58ab3149e07ec05b81ef004102be027804d030205a422080a5807a01dc22780a5014f03ac23c4091802e014466881970121029601e8039068616342798b110f5e1edc59382950ed22c243b14043807a179c30a80770f6e1ebc2cd8043004605dc08d8b3080871edc2278039027e010c1578029021e10dc2158b790f3900c630880650c0618142f0830d009e014413d803104a5027e405877b132a1e7204dc01500262d4a04ac03b0072148410b4027804e107a047c605083d022e075847c810f108c3da408388920d0c014834f08f101d602387c080df0d0c389406b85421ce2032c039007a0e7c3c6806500d612b401e80390f3a1ebc0c6879505f20b54011845f13da024c162874880d7019401e806b08a201bc3ca406b884601943da83d10f2a01ac3bd89950c22202a037c5ab0de501ae25687af007200f4080834105f227b40358bf70d7a1b441e984b500de1bb43d5406f895a1ebc1e9848f0c2210a2035c10f02a6008c163817880cb108c01e803900c601942ed83410f6a01ac22883c102021edc28a8ae3161a16743bd87050e021b441a88bf701c2185403b8beb0f5e1eac24282f90d3e13dc2be86d50dc227b414a82a1053e07e40c2806f0452077a035c795084603ac30a406580ca1e72033c2a10e6101962208431023a00a2013c44b0033005c00c8053022e009c02a8bae80c700e401e839f0f19017e10d80c8809311fc184847c808f00f401d851b173d00de01c80430282018c3088352805b297409789b0804f111c09282f2804b0f140d1402388461fa415087d0803704fc0764003804a0a5401282a10006006c4ec8023136a04bc01e89ef1386013c026805100a60eac39683550b46026c1b789e9059e0fe2012c01b13b2008c4da89c3000604d424b812f007a27bc027804d00a2014c1d58355013627a416780250eea168c1b783f8804b0a4c00d89d90046000c09a84970e79000e4da803b13be270c00b8051000609740134003804626d400189e5009e013400b805100a60e8c1d589dd0be2090c150875e804726a401e89ef0076277c4e18017136a00944ee8023005a26b40cd8aef13fa128c258875d053e1f0a016c9c30076277c4da802513ba005c0288199136a270c11d81c50c7e1b0c01d89df004a277401e89ef091e12644fe81b509460c6c25f4023938600ec4ef89a9004a277400d89d9007a27bc00b805113d20c5416c80230476164c0e2802d0c7e07c43468199000a123c174835715d2150c4f94023938600ec4ef802513ba008c4d6402d807a27bc4f48315138603cc4d48003038a18e431f86430d2618b4346869b010600b44fa83f106b61044032845d014100b601e89ef05b20c544e180f301ba000c4f2803b13be013c5ef835518d20dec17d8c5f008e27f2012c1f304b9008e4f489c301e6037401e89ef091e0854072401b802e01440118027138603d401e89ef0076277c0278051004a06bc01689e9006e26d400d863f059e017c4f940378076277c01b89c2805b00ec4ef89c3005a00de4d481f304ba26d2016c9b5138600f44f7804f009a014402983ab06aa026a011c03d13de270c027804d00a2014c4da8023079e0de416783ab06aa026c4f440238476270c4da81c50c7e1a3431d802301ea000c4f2803d13de00ec4ef8017180a00dc4fe806713ba091402486210362001403589e9005a005c1b5406b89323312024c03d13de013c02888d1062a0c644f489f5093201240ce40678476270c4da81c50c7e198c01180f5007a27bc01d89df009e014460281af0306208c0c9805f164226a424789f3062a32cc4f440039386000c0358067136901ae00b80510476300c013c19713b9000e03580030476270c01e89ef07e227d41f58267002e050c2da85a716b2009c4f4819b05c101ae4e1803d13de0fc44fa83eb009e01aa001c9c3007a27bc1f889f507d6013c001806b98de16d40354003938600f44f783f113ea0fac027805313e6106c01e89ef0076099c12d89c307ea27ec4ef81b301ee16d42d3800304c219ec115870b010d009e4f9803b04ce096c4e1803d13de0fd44fd89df036603dc0138075000619ec043c05f13b201e60b780ec80eb099c01d826104620a443b6406b938600f44f783f113ea099c01d85a704c208c43b685650ba208ac1fa89fb13be0134009801711a201ac363854305ca14bc63b89ad13ba01d431381a103ea07a203ac6790522000a035c03d13de270c1f889f5009e0fac63785b50076277c00b8355008e279407b81b300d6))) (q (q (ReplayFast.packedGroup 6 0xe40d6820b0d0e113c3ca87b50f3a1dec0be87aa800700241058001009e000c63783db0935000e01e8039035a00241db85eb04160084001844f0f2a027c3da4003801200041db8503000612b40108543000a14a42f08ad50ad200a405481ed0e6d00ae1f380228053005c0288c8f16ee065a001c503081e12741ec8002804316845b14003802e01440d18196800300c401c8003009e013402880530002082c0c685ab0f1a2c7c36b802301261d2415f81810051000625687af0072000c00483a90f2a00043c68021081a148c0d3879d08de008c049802a804300f43ca84ad0f5e00043c682f900762a04026800900a60ef401c80030042150c00281f700571b6c3a44021895a1ebc00884ad0dda10a42d085ce8003002401e8039035a1e7400083431679000601e8039035a14a43ca84ad0f5e013c01d8015002628f455d802104420fd463785c3159a11dc011860b071e14dc0888001025900a60078140804300f41e34011807a00ec55f86e907e2053a006c5ad05760242004c02100120034014802f007a00e40088793055a1d1c01582f504960aa43b2402f8b5a2c7a014c00900422ab40068a0b007a2aa418b8039000602dc01486a7076500a66428a2e8023163401580e90a3e15340268051044500360048021007a00e4001800d002205746768a34802300440178039000600f400681fb00861c3c36d8028808733640178039000600f400681fb06560dec02140478ea60aa43a24043809e014423c811d00861d4c1548745061a3344094827a808704740158c7e8053013c026805100a61c94387802b05ea092c1548710802332b40178039000600f400681fb0e9200ac17a824b0f6e0aa43b6400d955a0e0455440098042002401e8039089e010a004c021002200a400485eb0f2100260048029008e00840068cd900ca1c8a023c0210bd61f2a014c01100120084027804d00a2014c02380630f2600a43924063808e0044010878d052a018a032c04f009a00a60c0802880c7018c15f82a10e59018e01c80030c3633ea023c02119b2002415c82950eed00be01c8003007a00ec5408381150500a601c803d14c2000c1cc8149070228d2008c009004200f401c82eb0a3e0d0c2c6822706760d2c0188011005211c404f879480530d0c027804d0072014402987c90f0e1e942bb8995087208cc667879b0de211cc35c872506261092008c021001200c401c803d0b1a0d2c0058343098a00443c387a50f7e03ac2be86ff0f3500461a18039007a008400584c50062179c2c6834b0a3e089c175847108ee0e74008806f0e2e1c640be871c8023013c11985e7004200e401b81210c36026a004c021005200242f587b5054a0d0c01c803d0b1a0d2c28f8011007200f42c6834b06860a945c08577001612d42cb87030d5616ec01782a10e5d00be1338b0904d20a543ab8b430ed100463d1878316122c9c2fe85950579002601085eb0011003601085ea801300a4010803900060a94028805300c6187438287010da20034008806500121ef402384cf00d61f0a004c6cd00420a94028805300ce002402384ce801314542ec8039000600f401d832309621eb43dd848309ee00240178ab515060e1436a81f90e960adc3b8402f8072000c01e803b005e02dc1c0837d146a2a0436a80f703f2187a033c6d10bb2008401c8003007a00ec02880530942133c035806700da2ad41be803d0076005c02881ff0332202429581eb056101b61c084a31505019e0338b9680d712dc252806787022b12032c0210052003400880770f8d0046152861d0e121a1438186ab0a2a00443e380750072000c152803d0076014402984a1099e153c0a78219052a0b5c3b9814905721c82008c03900060a9401e803b0b2e00442bb82a7096a153c258821905ae0a8414a87390b32053c3b7814905721c72008c03d00761ef413c8599096a12c43e1400d854a187438186ab0e0a1b440148021001a1f1c033803d0072000c03287c709821f0c28182a504b201b4008827f081a09cc3cc4067804213043e185030076099c134875f045604ac033888d0f31003601084c100d600a4010803900060034041874d01261c8415c877305361cea041c73b056e0a6c3b940778052099c39d829b05461dcc5a18838801b140c152861d0e061aac38286d10052008401c8003009a01442bb8077001a07d40338223096a00140fb84a680ef1454153806d896a019a006c02115e60a942cd85030982123c01c800300ce12d413f8b970826129c1c08105147215ec0368a77191e2ac40068689014100363228627001a03c2036cc5d0cbe06da033c04d007a00ec028854f12ae0fdc0a2822280cb2a941c08aa280c7019c3c84029804200f401c802900870cac03140298bea020c01e8077054a0084027804d00720144029802900161634262833b09e60d2c2f580eb0086019438086170f6a0e745848b690f3d019659385fd0b3a1e5a021c7850f021de43be885b164e15f427b83c10e0209dc56d8351044a0a045fb8b7d0ec500a60108029006317ac3da40298bea00a4053402180ca113c04385e70062185401082a5012a00a4021808b0f6e029c01e80390b1a01b419d879d0132134421040998aae0f042fe8b0910b5010e0148343014d00a60218445069e00a2021c03d00ee113c0758441078a00a45d981750085) (ReplayFast.packedGroup 6 0xb60188027005a00d401e802e806b00f418240318872201a017c031159a046c0b78138805b1794051802c802300d401780430b5a011400b82a103560efc405880703820042017c00705421ff2003c043006a001c0218035008a009c5a185070012041c35d81810dd600ba022c681006900c617e8030802f005c021c2a1052a1fea020c3f91632015a00bc441002d00fe27184e109be12bc16482108077003c00f4039802e003201bc0370ff60a8400f4037852a003a01ac42319c100ce21188888057108c4404029884620ea010c4231115007e2118856803b108c436401b8846207a00ac4231019003e2118cda801b108c413400b8db616b42c9822b04e202340c380da80130024005805900c200dc086400b8006002430d822d0016153c0e98593001e003428d809d0a9a007c2838b7102da0072006c0030012006c005854f0b26133c199800d0029007605183e4801f0024116800300160fe41468af90a9e101428180210a9a0ee412580ad01b201cc57a8b71032a126400783fd048d002600583df003608b400183f915f2153c2c985e515ea074c08580090dce082200dc0030016153c1f48558802b2d7c00f400b8c3608b45b8800b051a07840678136801708b45b880030b26002c57c8b85180213ac02b8189056a126400a8c8d003e00360518b76801708b45b880030b261794143804b001a006c00e815104ea2dcc2158bf5082a08f41d0800b00520d2462d83fc805317942c9822d02a22c2a00dc22d15ea042c5b88003024600a409e80cf0b2200d400d40298bca0f54016400d850e08b4006801d8236012c015400d84ea08ba001c22d0bca003401e8007003a329401f80290a7a035c01c8201007607f4146807f0476007c147842d06c20f9c17e8a3f141a028c5bb811905ba0e340014029807e0074003803d001a08b40148ba7051a08ec081801f000a04cc169804514ce281451289ab037a0c9401980bb061500a600e803f194a0cdc29b8029042608ec00282d3140a276451281c50c7e18b402089ab01a200da020c0b506fd00fe65280d515e22d0a014c5e50722032c1258028803b001c00e8026807b179405f403b845a035c01c836e804f108c30a401d84e22d0a006c681066a08b457a810b16e2072c00485930bca1b9c20d808504d600ec27981e703ca0074013800d023e0a2a00ec01d05c500ee1168af504b22be201cc1cf039100de136826f001100d6283833106720d32018c47d159900be02e805b01aa034c213402d8b2608241b240298156147c03d4027850e009a00ec01d0069000600081d8804f0004071402180020a1200fc0010101006e000821e803300041264017800208e200ac00102b1004e000820480230004101400f80020752006c001003d0026000803e800f000430d83030c0a180c0d5820515f1000e56481dd1579000621187b500020a7c3ad40018f6a2cc400385a309e631fc00385a303c20144026836f051600f401c8001197201e400486bb000500261508736800300040048b6105420bb439940098002013400480070b4601441b785f5009e1aec5f4847f01fe00541388614800f00042fa8009009e005c0038437001a004400c800f076e004c3b68127023608b45f4847f0fc200545d7853f0dd900561248a6c80270024003800d086e004400c800f00260134028854304460054127876c802b10dc004801700a20d7c5bf805516e1004e003800d086e004400c8507001d00463ad800d0eda2c8c003800d001e0d0c00085f50012013c00b803900a2065c008812702362fa423f87e108160a7c39e87bd0e46063c1c14011801a1db2007c39d024e1db2006c015000e10dc0048013092e14ec1314007801a046c00380130ed9001e003800d02ea33c4013400d801a001c227810f000217d401d800f0e32012438f8b270e0215541a88723084a162c19f850d0e25003e093871105261c32006c04f009a04fc0c0800d024e1db41498736801b04fc003810f009e01340288053001e00340088051009a04fc027803900a603f42f280010bea002423f838f04aa0482008c13f089e00042fa803b00921e743d7859b16f2156c3da833f089a1dea006c2af0001001e08780010072001c00d807100220abc000803d0042100c3ca800d0f390086000802108b61e72010c03907ce01c400480010bea112c2a286150b9603fa00dc01b000f013c026800702f604c4010802902ce0602014c03d007200b45048aaf145a2a9c4f380690162037407983f5070e2eac04b40218002008408e811b054a17d401e803b055a0aa40238769008210243b28ce90ecd008615682a90e1e2bb43884011801201340298445085a0e9c1de40078046046c3b6811d000e112c0094007801200ec01c8011002600840148a87147627dc53480f5000e151454d40298002115c3c683010522098c3ad4021892e0056148875a80270a543da401185261cca006c59d0d9100063db800d0002004c33986110022023a009c04d0c2200443078009007a00e40298013035a0ef4047843e8023183c004802117ce0044009c04f009a00540098181025a00dc01140218c22178402780bf18dd004601d85ad058e101a001c0390e461d3c02f873c8003002402680530f6e000440a8003095a0024105804f00a2014c2f580210836133c3ca87af08520042010c3b7007a)) (q (ReplayFast.packedGroup 3 0x2e0008019001600442f08023005600740d180bf077e11ec0b182c50035006617f80108017004413e800a802300940008023000e14742f0801d0056007c40585ad0c360aec5f2823108f6076c0088845078600a40198269090613ec159815b0042006400d40078596001c0064025804a00b200cc1a9007e2b4c25786c1060e15042b2807d003100b62208038802f0aac004817f00810046000801480170f140d1800c800f18440054001800e0a843fe82a1002e00c40218cdf00220114016828b15f2334411b8b85021e048c08f84eb100e00bc22783050fc2000c000402f96121bbc30c86fb150a15dc40985ff0fd9) (q (ReplayFast.packedGroup 2 0xe00180168017003435d80078002002c0038011001e14a40098be5003d004e00f8605046216b400c826503860a241b78013003900665708605046211c42d6852909c607940f08013003a00642a583931942097a00cc53f003100762d681ab184a073200cc1e10b5a05ac0b880888023002c29485870075) (ReplayFast.packedGroup 1 0x8aed006d000601b8001000e0114013801b002a0a7410d8029000a000c67a8008800f001c00582c1006d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17856 : (runProg 6 (evenMask 217) (s17856,get4 s17856 0) p17856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h74 h75 h78 h86 h91 h96 h106 h112 h120
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17856 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5142 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1158,(R (R Z7048 u74 74) u75 75),Z1158,Z1158⟩,Z2232,Z3237⟩,⟨⟨Z225,(R (R Z5821 u48 48) u112 112),Z225,Z225⟩,⟨(R u30 Z1452 30),(R Z7617 u64 64),(R u30 Z1452 30),(R u30 Z1452 30)⟩,(R Z2452 u112 112),Z3596⟩,⟨⟨(R u4 Z563 4),(R Z6210 u75 75),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1790,(R u53 Z2763 53),Z3882⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6602,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1984,(R u57 Z2955 57),Z4496⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5302,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u120 Z1218 120),(R Z7198 u75 75),(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2316,Z3352⟩,⟨⟨Z322,Z5986,Z322,Z322⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z7687 u64 64),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,Z2613,Z3684⟩,⟨⟨(R u78 Z632 78),Z6318,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u4 Z1836 4),(R u120 (R u117 Z2836 117) 120),Z4112⟩,⟨⟨(R Z938 u27 27),Z6702,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2026,(R u121 Z3026 121),Z4628⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5407,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1302,(R (R Z7292 u64 64) u75 75),Z1302,Z1302⟩,(R u106 (R u78 Z2381 78) 106),Z3418⟩,⟨⟨(R u4 Z352 4),Z6058,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1595,Z7837,Z1595,Z1595⟩,(R u120 Z2693 120),Z3741⟩,⟨⟨Z706,Z6394,Z706,Z706⟩,(R u53 Z1885 53),(R u120 Z2903 120),(R Z4188 u86 86)⟩,⟨⟨(R u68 Z999 68),(R Z6914 u75 75),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u57 Z2095 57),(R Z3078 u64 64),Z4700⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5688 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u91 (R Z1391 u75 75) 91),(R Z7473 u64 64),(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,Z2420,Z3489⟩,⟨⟨(R u1 Z398 1),(R Z6134 u74 74),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1700 65),(R u117 Z2740 117),Z3835⟩,⟨⟨Z724,Z6470,Z724,Z724⟩,Z1952,(R u121 Z2932 121),Z4312⟩,⟨⟨(R u117 Z1064 117),(R Z6981 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u106 (R Z2184 u74 74) 106),(R u121 (R u117 Z3142 117) 121),(R (R Z5005 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5172 u48 48) u86 86) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1164,(R Z7141 u74 74),Z1164,Z1164⟩,(R Z2240 u75 75),Z3258⟩,⟨⟨(R Z253 u14 14),(R (R Z5841 u48 48) u112 112),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1495 u94 94),(R Z7629 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u121 (R u117 Z2544 117) 121),Z3632⟩,⟨⟨(R u68 Z590 68),(R (R Z6230 u64 64) u75 75),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1808,(R u117 Z2784 117),Z3886⟩,⟨⟨(R u65 Z843 65),(R Z6626 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1998,(R u121 Z2977 121),Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5334,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1256 u27 27),(R (R Z7226 u64 64) u75 75),(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2321,Z3373⟩,⟨⟨Z330,Z6010,Z330,Z330⟩,⟨(R u32 Z1557 32),(R Z7781 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2639,Z3692⟩,⟨⟨Z637,Z6334,Z637,Z637⟩,(R u68 Z1851 68),(R u117 Z2846 117),(R Z4127 u86 86)⟩,⟨⟨(R u91 Z961 91),(R Z6730 u64 64),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2030,(R u121 Z3036 121),(R (R Z4650 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5534,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1335 u74 74) u94 94),Z7304,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,(R u106 (R u78 Z2392 78) 106),Z3425⟩,⟨⟨(R u68 Z366 68),Z6086,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z7847 u64 64),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,(R u120 Z2705 120),Z3776⟩,⟨⟨Z710,Z6418,Z710,Z710⟩,(R u117 Z1909 117),(R u120 Z2907 120),(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R u68 Z1008 68),Z6923,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 (R u106 Z2119 106) 121),Z3096,Z4728⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5720,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1407 32),Z7483,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2440,Z3500⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z6150 u74 74),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,Z1735,(R u117 Z2744 117),Z3860⟩,⟨⟨Z735,(R Z6490 u64 64),Z735,Z735⟩,Z1965,(R u121 Z2937 121),Z4392⟩,⟨⟨(R Z1070 u86 86),(R Z7015 u64 64),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u106 (R Z2188 u74 74) 106),(R Z3179 u64 64),(R (R Z5040 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5182 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1177,(R Z7176 u75 75),Z1177,Z1177⟩,(R Z2266 u42 42),(R u120 Z3295 120)⟩,⟨⟨Z281,Z5954,Z281,Z281⟩,⟨(R u32 (R u30 Z1501 30) 32),Z7661,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2572,Z3641⟩,⟨⟨Z615,Z6266,Z615,Z615⟩,Z1817,(R u53 Z2818 53),Z4068⟩,⟨⟨Z885,Z6646,Z885,Z885⟩,Z2007,(R u121 Z2981 121),Z4548⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5383 u48 48) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7274 u75 75),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2344,Z3382⟩,⟨⟨(R u4 Z335 4),(R Z6026 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1567,(R Z7807 u64 64),Z1567,Z1567⟩,Z2663,Z3726⟩,⟨⟨(R u78 Z682 78),Z6350,(R u78 Z682 78),(R u78 Z682 78)⟩,(R u68 Z1859 68),(R u120 Z2892 120),(R Z4148 u86 86)⟩,⟨⟨(R u4 Z976 4),Z6852,(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R Z2054 u48 48) u56 56),(R u121 (R u91 Z3040 91) 121),(R (R Z4665 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5559 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z7394 u64 64),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,Z2412,Z3443⟩,⟨⟨(R u68 Z373 68),(R Z6100 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 (R u30 Z1618 30) 32),(R u53 Z2721 53),Z3789⟩,⟨⟨Z714,Z6438,Z714,Z714⟩,(R u117 Z1917 117),(R u120 Z2911 120),Z4250⟩,⟨⟨(R u68 Z1015 68),Z6934,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u121 Z2126 121),Z3100,(R (R (R Z4914 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5741,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1424 91),(R Z7500 u64 64),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2444,Z3521⟩,⟨⟨(R Z517 u27 27),(R (R Z6166 u64 64) u74 74),(R Z517 u27 27),(R Z517 u27 27)⟩,(R u106 Z1755 106),(R u117 Z2750 117),Z3873⟩,⟨⟨Z745,Z6506,Z745,Z745⟩,Z1972,(R u121 Z2943 121),Z4404⟩,⟨⟨(R u30 Z1090 30),Z7024,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2198,(R Z3208 u94 94),(R Z5077 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5278 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,(R (R Z7187 u64 64) u75 75),Z1182,Z1182⟩,(R u106 Z2284 106),Z3337⟩,⟨⟨Z304,Z5970,Z304,Z304⟩,⟨(R u30 Z1507 30),(R Z7681 u64 64),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2602,Z3647⟩,⟨⟨(R u78 Z627 78),Z6298,(R u78 Z627 78),(R u78 Z627 78)⟩,(R u4 Z1827 4),(R u53 Z2822 53),Z4092⟩,⟨⟨(R Z913 u86 86),Z6662,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2014,(R u57 Z3001 57),Z4616⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5400 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1280 121),(R (R Z7282 u64 64) u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2356,Z3412⟩,⟨⟨(R u4 Z345 4),Z6042,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1591 91),Z7827,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2670,Z3733⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z6374,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,(R u68 Z1864 68),(R u120 Z2898 120),(R Z4172 u86 86)⟩,⟨⟨(R u4 Z986 4),(R Z6902 u75 75),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u120 Z2066 120),(R Z3073 u64 64),Z4674⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5586,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u91 Z1374 91),Z7441,(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2416,Z3470⟩,⟨⟨Z384,(R Z6114 u74 74),Z384,Z384⟩,(R u1 Z1663 1),(R u53 Z2736 53),Z3809⟩,⟨⟨Z719,Z6450,Z719,Z719⟩,Z1939,(R u57 Z2922 57),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R u53 Z1027 53),(R Z6945 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u106 Z2167 106),(R u57 (R u53 Z3116 53) 57),Z4950⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5800 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1436,(R Z7566 u64 64),Z1436,Z1436⟩,(R Z2448 u112 112),Z3581⟩,⟨⟨(R u4 Z555 4),(R Z6186 u75 75),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1782,(R u53 Z2759 53),Z3877⟩,⟨⟨(R Z757 u75 75),(R Z6530 u64 64),(R Z757 u75 75),(R Z757 u75 75)⟩,Z1976,(R u57 Z2948 57),Z4484⟩,⟨⟨Z1141,(R Z7033 u64 64),Z1141,Z1141⟩,Z2217,(R Z3232 u64 64),(R Z5087 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5143 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1160,(R Z7077 u74 74),Z1160,Z1160⟩,(R Z2237 u75 75),Z3243⟩,⟨⟨(R Z249 u14 14),(R (R Z5822 u48 48) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1473,(R Z7622 u64 64),Z1473,Z1473⟩,(R u57 (R u53 Z2512 53) 57),Z3613⟩,⟨⟨(R u4 Z564 4),(R Z6214 u75 75),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1802,(R u120 (R u117 Z2780 117) 120),Z3883⟩,⟨⟨(R u1 Z814 1),Z6606,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1986,(R u121 Z2974 121),Z4504⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5312,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z7199 u75 75),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2318,Z3353⟩,⟨⟨Z327,Z5994,Z327,Z327⟩,⟨(R u30 Z1518 30),(R Z7717 u64 64),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2623,Z3689⟩,⟨⟨(R u78 Z633 78),Z6322,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u4 Z1837 4),(R u117 Z2843 117),Z4116⟩,⟨⟨Z940,(R Z6710 u64 64),Z940,Z940⟩,Z2027,(R u121 Z3027 121),Z4640⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5411,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u30 Z1305 30),Z7295,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2382,Z3420⟩,⟨⟨(R u4 Z353 4),Z6070,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1596 91),(R Z7841 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u120 Z2697 120),Z3743⟩,⟨⟨Z707,(R Z6398 u64 64),Z707,Z707⟩,(R u117 Z1900 117),(R u120 Z2904 120),Z4198⟩,⟨⟨(R u68 Z1002 68),(R (R Z6916 u64 64) u75 75),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u121 (R u106 Z2112 106) 121),Z3086,Z4704⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5691 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 (R Z1392 u75 75) 91),Z7476,(R u91 (R Z1392 u75 75) 91),(R u91 (R Z1392 u75 75) 91)⟩,Z2421,Z3493⟩,⟨⟨(R (R Z436 u74 74) u75 75),(R Z6138 u74 74),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,Z1706,(R u117 Z2741 117),Z3854⟩,⟨⟨Z729,Z6474,Z729,Z729⟩,Z1957,(R u121 Z2933 121),Z4376⟩,⟨⟨(R u117 Z1065 117),Z6988,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u106 (R Z2185 u74 74) 106),(R u121 (R u117 Z3148 117) 121),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1165,(R (R Z7144 u64 64) u74 74),Z1165,Z1165⟩,(R Z2241 u75 75),Z3259⟩,⟨⟨(R Z254 u14 14),(R (R Z5845 u48 48) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1496 u94 94),Z7640,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 (R u117 Z2550 117) 121),Z3633⟩,⟨⟨(R u68 Z592 68),Z6234,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1813,(R u117 Z2785 117),Z3910⟩,⟨⟨(R u65 Z845 65),Z6630,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2003,(R u121 (R u106 Z2978 106) 121),Z4524⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5356 u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z7237 u64 64) u75 75),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2325,Z3375⟩,⟨⟨Z332,Z6014,Z332,Z332⟩,⟨(R u32 Z1561 32),Z7783,(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2649,Z3696⟩,⟨⟨Z639,Z6338,Z639,Z639⟩,(R u68 Z1853 68),(R u117 Z2847 117),(R Z4128 u86 86)⟩,⟨⟨Z966,(R Z6792 u64 64),Z966,Z966⟩,(R (R Z2051 u48 48) u56 56),(R u121 Z3037 121),(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5535 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1336 u94 94),(R Z7306 u64 64),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u106 (R u78 Z2393 78) 106),Z3427⟩,⟨⟨(R u68 Z367 68),Z6090,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1611 32),(R Z7848 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u120 Z2709 120),Z3778⟩,⟨⟨Z711,Z6422,Z711,Z711⟩,(R u117 Z1911 117),(R u120 Z2908 120),Z4236⟩,⟨⟨(R u68 Z1010 68),Z6928,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u121 Z2121 121),Z3097,Z4732⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5725 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1418 u27 27),(R Z7485 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2441,Z3501⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z6154 u74 74),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,(R Z1736 u42 42),(R u117 Z2745 117),Z3861⟩,⟨⟨Z739,(R Z6492 u64 64),Z739,Z739⟩,Z1968,(R u121 Z2938 121),(R (R Z4393 u48 48) u112 112)⟩,⟨⟨(R u30 Z1081 30),Z7018,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2189,Z3205,(R (R Z5041 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5191 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1178,(R Z7179 u75 75),Z1178,Z1178⟩,(R (R Z2268 u42 42) u48 48),(R u120 Z3301 120)⟩,⟨⟨Z301,(R Z5958 u74 74),Z301,Z301⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z7666 u64 64),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2576,Z3642⟩,⟨⟨(R Z620 u14 14),Z6274,(R Z620 u14 14),(R Z620 u14 14)⟩,Z1818,(R u53 Z2819 53),Z4076⟩,⟨⟨Z888,(R Z6650 u64 64),Z888,Z888⟩,Z2008,(R u121 (R u106 Z2982 106) 121),Z4552⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5390 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7275 u75 75),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2346,Z3384⟩,⟨⟨(R u4 Z339 4),(R Z6030 u74 74),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1569,Z7819,Z1569,Z1569⟩,Z2665,Z3727⟩,⟨⟨(R u78 Z687 78),Z6354,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u68 Z1860 68),(R u120 Z2893 120),(R Z4160 u86 86)⟩,⟨⟨(R u4 Z978 4),(R Z6873 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R Z2055 u48 48) u56 56),(R u121 (R u91 Z3041 91) 121),(R (R Z4666 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5567 u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1340 u74 74) u94 94),Z7408,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,Z2413,Z3445⟩,⟨⟨(R u68 Z377 68),(R (R Z6102 u74 74) u75 75),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u32 (R u30 Z1620 30) 32),(R u53 Z2724 53),Z3797⟩,⟨⟨Z716,Z6442,Z716,Z716⟩,Z1919,(R u57 Z2914 57),Z4252⟩,⟨⟨(R u68 Z1016 68),Z6937,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u121 Z2128 121),Z3101,(R Z4919 u86 86)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5745,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1429 91),(R Z7511 u64 64),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2445,Z3540⟩,⟨⟨(R u4 Z548 4),(R Z6170 u75 75),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1761,(R u117 Z2751 117),Z3874⟩,⟨⟨Z746,Z6510,Z746,Z746⟩,Z1973,(R u121 Z2944 121),Z4412⟩,⟨⟨(R u30 Z1093 30),(R Z7026 u64 64),(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2204,(R Z3209 u94 94),(R (R (R Z5081 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5285 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1184 32),(R Z7190 u75 75),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R Z2293 u112 112),Z3339⟩,⟨⟨Z306,Z5974,Z306,Z306⟩,⟨(R u30 Z1509 30),Z7682,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2607,Z3651⟩,⟨⟨(R u78 Z628 78),Z6302,(R u78 Z628 78),(R u78 Z628 78)⟩,(R u4 Z1828 4),(R u120 (R u117 Z2833 117) 120),(R (R Z4096 u48 48) u112 112)⟩,⟨⟨Z914,Z6666,Z914,Z914⟩,Z2021,(R u57 Z3010 57),Z4620⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5401 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1288,(R Z7287 u75 75),Z1288,Z1288⟩,(R (R (R Z2370 u14 14) u42 42) u48 48),Z3413⟩,⟨⟨(R u4 Z346 4),Z6046,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1592 91),(R Z7829 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2674,Z3735⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z6378,(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,Z1871,(R u120 Z2899 120),(R Z4180 u86 86)⟩,⟨⟨(R u4 Z987 4),(R Z6905 u75 75),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u120 Z2072 120),(R Z3074 u64 64),Z4676⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5673 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 (R Z1388 u75 75) 91),(R Z7443 u64 64),(R u91 (R Z1388 u75 75) 91),(R u91 (R Z1388 u75 75) 91)⟩,Z2417,Z3471⟩,⟨⟨Z387,(R Z6118 u74 74),Z387,Z387⟩,(R u65 Z1689 65),(R u117 Z2737 117),Z3823⟩,⟨⟨Z720,Z6458,Z720,Z720⟩,Z1942,(R u57 Z2928 57),(R (R Z4288 u48 48) u112 112)⟩,⟨⟨(R u53 Z1032 53),Z6956,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u106 Z2173 106),(R u57 (R u53 Z3122 53) 57),(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5801 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1446 u96 96),(R Z7577 u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R Z2449 u112 112),Z3585⟩,⟨⟨(R u4 Z557 4),(R Z6190 u75 75),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1787,(R u53 Z2760 53),Z3878⟩,⟨⟨Z758,Z6570,Z758,Z758⟩,Z1977,(R u57 Z2950 57),(R (R Z4488 u48 48) u112 112)⟩,⟨⟨Z1146,(R Z7035 u64 64),Z1146,Z1146⟩,Z2220,(R Z3233 u64 64),(R (R (R Z5108 u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1161,(R (R Z7081 u64 64) u74 74),Z1161,Z1161⟩,(R Z2238 u75 75),Z3247⟩,⟨⟨(R Z250 u14 14),Z5837,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1484,(R Z7626 u64 64),Z1484,Z1484⟩,(R u57 (R u53 Z2518 53) 57),Z3619⟩,⟨⟨(R u4 Z566 4),(R Z6222 u75 75),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1803,(R u120 (R u117 Z2781 117) 120),Z3884⟩,⟨⟨(R u1 Z823 1),Z6610,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1990,(R u121 (R u106 Z2975 106) 121),Z4508⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5329,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1235,(R (R Z7201 u64 64) u75 75),Z1235,Z1235⟩,Z2319,Z3355⟩,⟨⟨Z328,Z6002,Z328,Z328⟩,⟨Z1553,(R Z7722 u64 64),Z1553,Z1553⟩,Z2634,Z3690⟩,⟨⟨(R u78 Z634 78),Z6326,(R u78 Z634 78),(R u78 Z634 78)⟩,(R u4 Z1838 4),(R u117 Z2844 117),Z4118⟩,⟨⟨(R Z942 u27 27),(R Z6712 u64 64),(R Z942 u27 27),(R Z942 u27 27)⟩,Z2028,(R u121 Z3028 121),Z4648⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5416,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1316,Z7298,Z1316,Z1316⟩,(R u78 Z2383 78),Z3422⟩,⟨⟨(R u68 Z361 68),Z6074,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1597 91),(R Z7842 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2703 120),Z3749⟩,⟨⟨Z708,Z6402,Z708,Z708⟩,(R u117 Z1905 117),(R u120 Z2905 120),Z4200⟩,⟨⟨(R u68 Z1004 68),Z6917,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u121 (R u106 Z2115 106) 121),Z3088,Z4708⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5718 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u91 (R Z1393 u75 75) 91),(R Z7478 u64 64),(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩,Z2438,Z3495⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z6142 u74 74),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,Z1712,(R u117 Z2742 117),Z3858⟩,⟨⟨Z733,Z6482,Z733,Z733⟩,Z1961,(R u121 Z2934 121),Z4380⟩,⟨⟨(R u117 Z1067 117),(R Z6991 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u106 (R Z2186 u74 74) 106),(R u121 (R u117 Z3149 117) 121),(R (R Z5022 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1169,(R (R Z7171 u64 64) u74 74),Z1169,Z1169⟩,Z2242,Z3263⟩,⟨⟨(R u78 Z263 78),(R (R Z5850 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1498 u94 94),(R Z7642 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 (R u117 Z2551 117) 121),Z3637⟩,⟨⟨(R (R Z595 u74 74) u75 75),Z6238,(R (R Z595 u74 74) u75 75),(R (R Z595 u74 74) u75 75)⟩,Z1814,(R u117 Z2787 117),(R Z4052 u86 86)⟩,⟨⟨Z864,Z6634,Z864,Z864⟩,Z2004,(R u121 Z2979 121),(R (R Z4528 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5368,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1268 121),(R Z7261 u75 75),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2330,Z3376⟩,⟨⟨Z333,Z6018,Z333,Z333⟩,⟨(R u32 Z1562 32),(R Z7786 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2660,Z3719⟩,⟨⟨Z651,Z6342,Z651,Z651⟩,(R u68 Z1854 68),(R u117 Z2848 117),(R Z4136 u86 86)⟩,⟨⟨Z970,(R Z6805 u64 64),Z970,Z970⟩,(R Z2052 u48 48),(R u121 (R u91 Z3038 91) 121),(R (R Z4653 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5536,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z7342 u64 64),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,(R u78 Z2394 78),Z3430⟩,⟨⟨(R u68 Z371 68),Z6094,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1612 32),(R Z7850 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u120 Z2710 120),Z3780⟩,⟨⟨Z712,Z6426,Z712,Z712⟩,(R u117 Z1913 117),(R u120 Z2909 120),Z4244⟩,⟨⟨(R u68 Z1012 68),Z6929,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u121 Z2123 121),Z3098,(R Z4905 u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5736 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1422 91),(R Z7487 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2442,Z3503⟩,⟨⟨(R Z514 u27 27),(R Z6158 u74 74),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1744,(R u117 Z2747 117),Z3866⟩,⟨⟨Z740,Z6498,Z740,Z740⟩,Z1969,(R u121 Z2939 121),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R u30 Z1087 30),Z7019,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2194,(R Z3206 u94 94),(R Z5070 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5192 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,(R Z7184 u75 75),Z1179,Z1179⟩,(R u106 Z2271 106),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z302,(R Z5962 u75 75),Z302,Z302⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z7672 u64 64),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,Z2581,Z3644⟩,⟨⟨(R Z621 u14 14),Z6286,(R Z621 u14 14),(R Z621 u14 14)⟩,(R u4 Z1822 4),(R u53 Z2820 53),Z4080⟩,⟨⟨Z899,(R Z6652 u64 64),Z899,Z899⟩,Z2010,Z2999,(R (R Z4596 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5397 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z7277 u64 64) u75 75),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2347,Z3385⟩,⟨⟨(R u4 Z340 4),(R Z6034 u75 75),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1573,(R Z7822 u64 64),Z1573,Z1573⟩,Z2666,Z3729⟩,⟨⟨(R u78 Z693 78),Z6358,(R u78 Z693 78),(R u78 Z693 78)⟩,(R u68 Z1862 68),(R u120 Z2895 120),(R (R (R Z4162 u48 48) u86 86) u112 112)⟩,⟨⟨(R u4 Z980 4),(R (R Z6900 u64 64) u74 74),(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z2056 u48 48) u56 56),Z3052,(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5569 u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u91 Z1368 91),Z7431,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2414,Z3446⟩,⟨⟨(R u68 Z378 68),(R Z6106 u74 74),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u32 Z1623 32),(R u53 Z2728 53),Z3803⟩,⟨⟨Z717,(R Z6446 u64 64),Z717,Z717⟩,Z1924,(R u57 Z2917 57),Z4272⟩,⟨⟨Z1018,Z6942,Z1018,Z1018⟩,(R u106 Z2163 106),Z3102,Z4938⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5789 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1430 91),(R Z7551 u64 64),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2446,Z3543⟩,⟨⟨(R u4 Z551 4),(R Z6174 u75 75),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1765,(R u117 Z2752 117),Z3875⟩,⟨⟨Z747,Z6514,Z747,Z747⟩,Z1974,(R u121 Z2945 121),Z4416⟩,⟨⟨Z1129,(R Z7030 u64 64),Z1129,Z1129⟩,Z2207,Z3211,(R Z5082 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5293 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1190 32),(R Z7193 u75 75),(R u32 Z1190 32),(R u32 Z1190 32)⟩,Z2295,Z3341⟩,⟨⟨Z307,Z5978,Z307,Z307⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z7684 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,Z2608,Z3671⟩,⟨⟨(R u78 Z629 78),Z6306,(R u78 Z629 78),(R u78 Z629 78)⟩,(R u4 Z1831 4),(R u120 (R u117 Z2834 117) 120),Z4100⟩,⟨⟨(R Z915 u86 86),Z6678,(R Z915 u86 86),(R Z915 u86 86)⟩,Z2024,(R u57 Z3011 57),(R (R Z4624 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5402 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1299 30),(R (R Z7289 u64 64) u75 75),(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R (R (R Z2374 u14 14) u42 42) u48 48),Z3415⟩,⟨⟨(R u4 Z347 4),Z6050,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1593,(R Z7831 u64 64),Z1593,Z1593⟩,Z2680,Z3738⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z6382,(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,(R u53 Z1874 53),(R u120 Z2901 120),(R Z4184 u86 86)⟩,⟨⟨(R u4 Z989 4),(R Z6908 u75 75),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2078 u112 112),(R Z3075 u64 64),Z4688⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5680 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1389 91),Z7457,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2418,Z3475⟩,⟨⟨(R u1 Z389 1),(R Z6122 u74 74),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1692 65),(R u117 Z2738 117),Z3830⟩,⟨⟨Z722,Z6462,Z722,Z722⟩,Z1948,(R u57 Z2929 57),Z4296⟩,⟨⟨(R u53 Z1038 53),(R Z6958 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 Z2176 106),(R u57 (R u53 Z3123 53) 57),Z4977⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5817 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1447,(R Z7587 u64 64),Z1447,Z1447⟩,(R Z2450 u112 112),Z3586⟩,⟨⟨(R u4 Z560 4),(R Z6202 u75 75),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1788,(R u53 Z2761 53),Z3880⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z6578,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,Z1981,(R u57 Z2951 57),Z4492⟩,⟨⟨Z1153,(R Z7036 u64 64),Z1153,Z1153⟩,Z2223,(R Z3234 u64 64),(R (R (R Z5131 u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1163,(R (R Z7117 u64 64) u74 74),Z1163,Z1163⟩,(R Z2239 u75 75),Z3257⟩,⟨⟨Z251,(R (R Z5838 u48 48) u112 112),Z251,Z251⟩,⟨Z1487,Z7627,Z1487,Z1487⟩,(R u121 (R u117 Z2538 117) 121),Z3620⟩,⟨⟨(R u68 Z589 68),(R Z6226 u75 75),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1805,(R u120 (R u117 Z2782 117) 120),Z3885⟩,⟨⟨(R u65 Z840 65),Z6618,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1995,(R u121 Z2976 121),Z4512⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5333 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1242 57),(R Z7212 u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2320,Z3359⟩,⟨⟨Z329,Z6006,Z329,Z329⟩,⟨(R u32 Z1556 32),Z7778,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2635,Z3691⟩,⟨⟨(R u78 Z635 78),Z6330,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u68 Z1848 68),(R u117 Z2845 117),Z4120⟩,⟨⟨(R u91 Z948 91),Z6728,(R u91 Z948 91),(R u91 Z948 91)⟩,Z2029,(R u121 (R u91 Z3029 91) 121),(R (R Z4649 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5417,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1329,Z7303,Z1329,Z1329⟩,(R u106 Z2391 106),Z3424⟩,⟨⟨(R u68 Z365 68),Z6078,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1598 91),(R Z7845 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u120 Z2704 120),Z3756⟩,⟨⟨Z709,Z6406,Z709,Z709⟩,(R u117 Z1907 117),(R u120 Z2906 120),Z4212⟩,⟨⟨(R u68 Z1006 68),Z6920,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u121 (R u106 Z2117 106) 121),Z3095,Z4724⟩⟩,⟨⟨⟨Z175,Z5719,Z175,Z175⟩,⟨Z1394,(R Z7482 u64 64),Z1394,Z1394⟩,Z2439,Z3498⟩,⟨⟨(R Z464 u42 42),(R Z6146 u74 74),(R Z464 u42 42),(R Z464 u42 42)⟩,(R Z1734 u42 42),(R u117 Z2743 117),Z3859⟩,⟨⟨Z734,Z6486,Z734,Z734⟩,Z1963,(R u121 Z2936 121),Z4388⟩,⟨⟨(R u117 Z1069 117),Z7005,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u106 (R Z2187 u74 74) 106),Z3158,(R (R Z5029 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5177 u48 48) u86 86) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1172,(R Z7173 u75 75),Z1172,Z1172⟩,(R (R Z2264 u42 42) u48 48),(R u120 Z3292 120)⟩,⟨⟨(R Z277 u86 86),(R (R Z5852 u48 48) u112 112),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1499,(R Z7659 u64 64),Z1499,Z1499⟩,Z2560,Z3639⟩,⟨⟨Z599,Z6262,Z599,Z599⟩,Z1815,(R u53 Z2817 53),Z4056⟩,⟨⟨Z882,Z6642,Z882,Z882⟩,Z2005,(R u121 (R u106 Z2980 106) 121),Z4536⟩⟩,⟨⟨⟨Z88,Z5371,Z88,Z88⟩,⟨(R u121 Z1270 121),(R (R Z7264 u64 64) u75 75),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2342,Z3378⟩,⟨⟨Z334,Z6022,Z334,Z334⟩,⟨(R u32 Z1563 32),Z7791,(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2661,Z3725⟩,⟨⟨(R u78 Z680 78),(R Z6346 u64 64),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u68 Z1857 68),(R u120 Z2891 120),(R Z4144 u86 86)⟩,⟨⟨(R u4 Z973 4),(R Z6828 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2053 u56 56),(R u121 Z3039 121),(R (R Z4656 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5552 u48 48) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1338 u74 74),Z7379,(R Z1338 u74 74),(R Z1338 u74 74)⟩,Z2401,Z3441⟩,⟨⟨(R u68 Z372 68),(R Z6098 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z7851 u64 64),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,Z2716,Z3787⟩,⟨⟨Z713,Z6430,Z713,Z713⟩,(R u117 Z1914 117),(R u120 Z2910 120),Z4248⟩,⟨⟨(R u68 Z1013 68),(R Z6931 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u121 Z2125 121),Z3099,(R Z4907 u86 86)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z5737 u48 48) u112 112),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u91 Z1423 91),(R Z7488 u64 64),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2443,Z3505⟩,⟨⟨Z515,(R Z6162 u74 74),Z515,Z515⟩,(R u106 Z1746 106),(R u117 Z2748 117),Z3868⟩,⟨⟨Z741,Z6502,Z741,Z741⟩,Z1971,(R u121 Z2942 121),Z4400⟩,⟨⟨Z1088,(R Z7021 u64 64),Z1088,Z1088⟩,Z2196,(R Z3207 u94 94),(R Z5074 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5207,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,(R Z7185 u75 75),Z1181,Z1181⟩,(R u106 Z2282 106),Z3331⟩,⟨⟨Z303,Z5966,Z303,Z303⟩,⟨(R u30 Z1505 30),(R Z7677 u64 64),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2582,Z3645⟩,⟨⟨(R u78 Z626 78),Z6294,(R u78 Z626 78),(R u78 Z626 78)⟩,(R u4 Z1825 4),(R u53 Z2821 53),Z4088⟩,⟨⟨(R Z911 u86 86),Z6654,(R Z911 u86 86),(R Z911 u86 86)⟩,Z2012,(R u57 Z3000 57),Z4604⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5398 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1279 121),(R Z7280 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2348,Z3386⟩,⟨⟨(R u4 Z341 4),Z6038,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1590 91),(R Z7826 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2668,Z3732⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z6366,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,(R u68 Z1863 68),(R u120 Z2897 120),(R (R (R Z4164 u48 48) u86 86) u112 112)⟩,⟨⟨(R u4 Z984 4),(R Z6901 u75 75),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u120 Z2059 120),Z3072,(R (R Z4672 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5570 u48 48) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u91 Z1372 91),(R Z7433 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2415,Z3462⟩,⟨⟨(R u68 Z379 68),(R Z6110 u74 74),(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R u32 Z1631 32) u64 64),(R u53 Z2729 53),Z3806⟩,⟨⟨Z718,(R Z6448 u64 64),Z718,Z718⟩,Z1937,(R u57 Z2921 57),Z4284⟩,⟨⟨Z1023,Z6943,Z1023,Z1023⟩,(R u106 Z2164 106),(R u57 (R u53 Z3110 53) 57),(R (R Z4945 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5796 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1435,(R Z7556 u64 64),Z1435,Z1435⟩,Z2447,Z3557⟩,⟨⟨(R u4 Z554 4),(R Z6178 u75 75),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1773,(R u53 Z2758 53),Z3876⟩,⟨⟨(R Z752 u75 75),Z6526,(R Z752 u75 75),(R Z752 u75 75)⟩,Z1975,(R u57 Z2947 57),Z4420⟩,⟨⟨Z1135,Z7031,Z1135,Z1135⟩,Z2210,Z3228,(R Z5086 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5296 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 Z1215 120),(R Z7197 u75 75),(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2299,Z3351⟩,⟨⟨Z321,Z5982,Z321,Z321⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z7686 u64 64),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,Z2611,Z3683⟩,⟨⟨(R u78 Z631 78),Z6314,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u4 Z1834 4),(R u120 (R u117 Z2835 117) 120),Z4104⟩,⟨⟨(R Z916 u86 86),Z6682,(R Z916 u86 86),(R Z916 u86 86)⟩,Z2025,(R u57 Z3013 57),Z4626⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5406,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u30 Z1300 30),(R (R Z7291 u64 64) u75 75),(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u106 Z2379 106),Z3417⟩,⟨⟨(R u4 Z351 4),Z6054,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1594,(R Z7832 u64 64),Z1594,Z1594⟩,(R Z2689 u56 56),Z3739⟩,⟨⟨Z705,Z6386,Z705,Z705⟩,(R u53 Z1879 53),(R u120 Z2902 120),(R Z4186 u86 86)⟩,⟨⟨(R u4 Z990 4),(R Z6913 u75 75),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2083,(R Z3077 u64 64),Z4692⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5687 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 (R Z1390 u75 75) 91),Z7471,(R u91 (R Z1390 u75 75) 91),(R u91 (R Z1390 u75 75) 91)⟩,Z2419,Z3488⟩,⟨⟨(R u1 Z392 1),(R Z6126 u74 74),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1698 65),(R u117 Z2739 117),Z3833⟩,⟨⟨Z723,Z6466,Z723,Z723⟩,Z1951,(R u121 Z2930 121),Z4308⟩,⟨⟨Z1044,(R Z6970 u64 64),Z1044,Z1044⟩,(R u106 Z2183 106),(R u121 (R u117 Z3136 117) 121),(R (R Z4995 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5818 u48 48) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u30 Z1450 30),Z7614,(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R Z2451 u112 112),Z3591⟩,⟨⟨(R u4 Z561 4),(R Z6206 u75 75),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1789,(R u53 Z2762 53),Z3881⟩,⟨⟨(R u78 Z786 78),Z6594,(R u78 Z786 78),(R u78 Z786 78)⟩,Z1982,(R u57 Z2953 57),Z4493⟩,⟨⟨Z1157,(R (R Z7038 u74 74) u75 75),Z1157,Z1157⟩,Z2226,(R Z3235 u64 64),(R (R (R Z5141 u48 48) u86 86) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17856 ok17856)
