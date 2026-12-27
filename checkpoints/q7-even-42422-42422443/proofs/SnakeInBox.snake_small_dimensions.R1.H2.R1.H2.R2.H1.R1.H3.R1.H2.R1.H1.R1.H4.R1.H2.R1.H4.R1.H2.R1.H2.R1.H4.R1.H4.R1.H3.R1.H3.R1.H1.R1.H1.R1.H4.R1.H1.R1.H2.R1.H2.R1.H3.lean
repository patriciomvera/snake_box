import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s18247 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 963883580558852174) (lf 155659) (lf 155659)) (node (lf 1098979476296319140) (lf 120958090985564) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 66528037642341) (lf 3416479)) (node (node (lf 1206988890263601156) (lf 1026933971449659446) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 118211393151171) (lf 16175194287) (lf 113258623778870)) (node (node (lf 14564139161) (lf 9298240003512342544486) (lf 14564139161) (lf 14564139161)) (lf 1071971074416656582) (lf 17114783959) (lf 95669054717996)) (node (node (lf 11611234467) (lf 118753900347480) (lf 11611234467) (lf 11611234467)) (lf 14832787611) (lf 3178789) (lf 131955086458956))) (node (node (node (lf 1597603) (lf 1135033560538775654) (lf 1597603) (lf 1597603)) (node (lf 11585104749883086422042) (lf 17181376606) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 909411) (lf 12080701492)) (node (node (lf 6420178585566483398790) (lf 9298077849736501100602) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7047159881) (lf 141303419314385) (lf 1144016568860000314)) (node (node (lf 104464276177038) (lf 1022424877485293588) (lf 104464276177038) (lf 104464276177038)) (lf 132505178579145) (lf 1153060609204256988) (lf 102266258800686)) (node (node (lf 792728653582860428) (lf 140746884366348) (lf 792728653582860428) (lf 792728653582860428)) (lf 8523604047) (lf 3342663) (lf 16912449620))) (node (node (node (lf 1368199) (lf 9298086849239174463532) (lf 1368199) (lf 1368199)) (node (lf 1024045) (lf 8117540284307098763344) (lf 1024045) (lf 1024045)) (lf 7584194661) (lf 16107233392)) (node (node (lf 12013707411) (lf 9298185936127558189114) (lf 12013707411) (lf 12013707411)) (lf 13893198019) (lf 2023651) (lf 138547525812308)) (node (node (lf 125906229436579) (lf 140752723410980) (lf 125906229436579) (lf 125906229436579)) (lf 48933972254741) (lf 140754603065534) (lf 117659824472116)) (node (node (lf 131403519221903) (lf 1153035863883120662) (lf 131403519221903) (lf 131403519221903)) (lf 1859779) (lf 3514795) (lf 16107110512))) (node (node (node (lf 1646761) (lf 1035923578652622894) (lf 1646761) (lf 1646761)) (lf 1613893) (lf 16980484269) (lf 1026915281966759980)) (node (node (lf 47832446984211) (lf 1080981565829988436) (lf 47832446984211) (lf 47832446984211)) (lf 130306960629901) (lf 16980549861) (lf 139646903238776)) (node (node (lf 2751782949) (lf 17181728952) (lf 2751782949) (lf 2751782949)) (lf 972895731106496662) (lf 3178765) (lf 16912449590)) (node (node (lf 3691421747) (lf 1153040263003439142) (lf 3691421747) (lf 3691421747)) (lf 108203214782563847118798886) (lf 3482023) (lf 125354929586230)))) (node (node (node (node (lf 1204357) (lf 117658348077140) (lf 1204357) (lf 1204357)) (node (lf 1098979476296204436) (lf 127556101013608) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 132506789404873) (lf 3359103)) (node (node (lf 112711552835723) (lf 138546787287094) (lf 112711552835723) (lf 112711552835723)) (lf 7896134315035445444742) (lf 17114718415) (lf 125353251864630)) (node (node (lf 10671579283) (lf 1022431474018287628) (lf 10671579283) (lf 10671579283)) (lf 1071971074416623758) (lf 1693419988264583272) (lf 112161729380396)) (node (node (lf 12550791339) (lf 140752723837016) (lf 12550791339) (lf 12550791339)) (lf 14765605018) (lf 3457327) (lf 13825114190))) (node (node (node (lf 303109) (lf 963864884029079596) (lf 303109) (lf 303109)) (node (lf 104466155454634) (lf 990910678028746840) (lf 104466155454634) (lf 104466155454634)) (lf 1958125) (lf 12483354682)) (node (node (lf 9731956877) (lf 9298086856935755857978) (lf 9731956877) (lf 9731956877)) (lf 15638012103) (lf 9445818464107210014928) (lf 112159112495180)) (node (node (lf 11476967587) (lf 1044959918052671508) (lf 11476967587) (lf 11476967587)) (lf 1080978823360118928) (lf 139104597410012) (lf 117659421818926)) (node (node (lf 1062944631225090188) (lf 1153040261392826382) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 778329) (lf 3440975) (lf 14362280022))) (node (node (node (lf 1253511) (lf 1135001672419541036) (lf 1253511) (lf 1253511)) (node (lf 140200551866527) (lf 990906273539784784) (lf 140200551866527) (lf 140200551866527)) (lf 8389501029) (lf 16912539772)) (node (node (lf 14161207443) (lf 1080976068271833164) (lf 14161207443) (lf 14161207443)) (lf 1663115) (lf 1859763) (lf 1080981567239487574)) (node (node (lf 8412526037914533249156) (lf 15235219632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 102762974726246480931749908) (lf 17249059068) (lf 12080578612)) (node (node (lf 8781505959783715651726) (lf 7969930273233320935450) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 107598678076773038304280644) (lf 3506533) (lf 17046683768))) (node (node (node (lf 1812045835) (lf 9298239972726016966702) (lf 1812045835) (lf 1812045835)) (lf 125907840311491) (lf 8523751535) (lf 810743599364210734)) (node (node (lf 118207768879251) (lf 1144046255204073556) (lf 118207768879251) (lf 118207768879251)) (lf 8707854107422429315212) (lf 2023543) (lf 1294390)) (node (node (lf 12416524455) (lf 1022431477776384068) (lf 12416524455) (lf 12416524455)) (lf 1108003719927611542) (lf 3162383) (lf 12482936890)) (node (node (lf 12148170915) (lf 12349472862) (lf 12148170915) (lf 12148170915)) (lf 9076870068535266394310) (lf 3506547) (lf 138549069316150)))) (node (node (node (node (lf 1204359) (lf 1035945572643422294) (lf 1204359) (lf 1204359)) (node (lf 11437512780695877238806) (lf 140750643200068) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1080992019110461640) (lf 3473791)) (node (node (lf 1171471) (lf 1135024762163740726) (lf 1171471) (lf 1171471)) (lf 1646665) (lf 13577312605488510992464) (lf 139646903238710)) (node (node (lf 12550627475) (lf 140752723214348) (lf 12550627475) (lf 12550627475)) (lf 62127843434573) (lf 1024123) (lf 125355869110316)) (node (node (lf 6862972516324592599178) (lf 104465416945676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6241820749) (lf 3473719) (lf 13825409102))) (node (node (node (lf 1351813) (lf 7896044227642150830124) (lf 1351813) (lf 1351813)) (node (lf 855786745484361882) (lf 17181425758) (lf 855786745484361882) (lf 855786745484361882)) (lf 1958115) (lf 1089620)) (node (node (lf 14026940557) (lf 102262635135034) (lf 14026940557) (lf 14026940557)) (lf 14564335817) (lf 974965) (lf 1080977169327194190)) (node (node (lf 12013887651) (lf 124804636852246) (lf 12013887651) (lf 12013887651)) (lf 5839167571) (lf 1720444884832141406) (lf 11677925422)) (node (node (lf 1360147563759878158) (lf 882806691967041556) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 729169) (lf 3391829) (lf 131956697071716))) (node (node (node (lf 1253509) (lf 8855473077860397006892) (lf 1253509) (lf 1253509)) (node (lf 139650796044446) (lf 990910671586295896) (lf 139650796044446) (lf 139650796044446)) (lf 16175177957) (lf 10604290132)) (node (node (lf 1220629) (lf 9298194953222417596492) (lf 1220629) (lf 1220629)) (lf 121510062301387) (lf 8389599349) (lf 1080989263820882020)) (node (node (lf 56628540203047) (lf 127558583976040) (lf 56628540203047) (lf 56628540203047)) (lf 52232775720983) (lf 3416479) (lf 13690830902)) (node (node (lf 132503030833321) (lf 1044931881579905060) (lf 132503030833321) (lf 132503030833321)) (lf 9003074085041039229124) (lf 3539303) (lf 95668115505198))) (node (node (node (lf 11476770955) (lf 102260219002934) (lf 11476770955) (lf 11476770955)) (lf 1026930679425286276) (lf 7449927759) (lf 98964972666932)) (node (node (lf 963853893275631750) (lf 1026938370838528086) (lf 963853893275631750) (lf 963853893275631750)) (lf 44535523106831) (lf 8121147447) (lf 1294420)) (node (node (lf 15637749925) (lf 140752723673156) (lf 15637749925) (lf 15637749925)) (lf 8120901719) (lf 3326223) (lf 131953878499386)) (node (node (lf 837768498751226002) (lf 17181425840) (lf 837768498751226002) (lf 837768498751226002)) (lf 9076870067985174806694) (lf 3424633) (lf 1080966175754420282)))) (node (node (node (node (lf 1335435) (lf 1080989265498603620) (lf 1335435) (lf 1335435)) (node (lf 101716906541208) (lf 990910677626093656) (lf 101716906541208) (lf 101716906541208)) (lf 1080992019110232232) (lf 11543830572)) (node (node (lf 113810124972175) (lf 1135032458745249846) (lf 113810124972175) (lf 113810124972175)) (lf 7047028807) (lf 1657386792527921232) (lf 1026922978548154426)) (node (node (lf 105014032031895) (lf 1022399588717477908) (lf 105014032031895) (lf 105014032031895)) (lf 132505178595533) (lf 14020088513050675347548) (lf 138550008840236)) (node (node (lf 95119232770189) (lf 140749837533196) (lf 95119232770189) (lf 95119232770189)) (lf 16980353229) (lf 3350935) (lf 15301640276))) (node (node (node (lf 319495) (lf 7896125292435443646508) (lf 319495) (lf 319495)) (node (lf 8389091381) (lf 936857580453101638) (lf 8389091381) (lf 8389091381)) (lf 1859755) (lf 15301927012)) (node (node (lf 1812111379) (lf 9298122885732774887482) (lf 1812111379) (lf 1812111379)) (lf 13893214411) (lf 2023669) (lf 125353251864660)) (node (node (lf 88253503491431971867082756) (lf 124806382256164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1728707) (lf 141304358887615) (lf 102266661453876)) (node (node (lf 97318524510351) (lf 936853186030469140) (lf 97318524510351) (lf 97318524510351)) (lf 811075) (lf 3375457) (lf 131956831289446))) (node (node (node (lf 1384593) (lf 1135002771930923054) (lf 1384593) (lf 1384593)) (node (lf 13624713411) (lf 140752253075548) (lf 13624713411) (lf 13624713411)) (lf 16980484325) (lf 837764097616855084)) (node (node (lf 83572884127876) (lf 1135020364117213262) (lf 83572884127876) (lf 83572884127876)) (lf 130306960662733) (lf 8389566565) (lf 1135039056419192944)) (node (node (lf 1035920284480454790) (lf 118759604641880) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 103367511432038939215151126) (lf 3178761) (lf 15301640246)) (node (node (lf 1080961229026328720) (lf 7969930278730879074340) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 9003074083391570215076) (lf 3375473) (lf 102265185058870))) (node (node (node (lf 13624270987) (lf 112155823800374) (lf 13624270987) (lf 13624270987)) (lf 56630687948871) (lf 7449731119) (lf 1135006071070359604)) (node (node (lf 12416393367) (lf 9298239994716249522262) (lf 12416393367) (lf 12416393367)) (lf 114912858300615) (lf 7986798679) (lf 16107421808)) (node (node (lf 1400875) (lf 1022435876628267088) (lf 1400875) (lf 1400875)) (lf 14564376728) (lf 3211543) (lf 113263388508236)) (node (node (lf 101716973625493) (lf 140751448440912) (lf 101716973625493) (lf 101716973625493)) (lf 57731273498665) (lf 3187075) (lf 112160789921868))))) (node (node (node (node (node (lf 548875) (lf 1035941174596911182) (lf 548875) (lf 548875)) (node (lf 1098979476296319124) (lf 140752253747292) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 62129454227529) (lf 3441021)) (node (node (lf 1207006482449645572) (lf 1135020364117164086) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 127007486173379) (lf 17114718439) (lf 8926167094)) (node (node (lf 1269787) (lf 9372026979807314968678) (lf 1269787) (lf 1269787)) (lf 936862535504150670) (lf 16577781975) (lf 98967589650476)) (node (node (lf 12550774955) (lf 124809066037336) (lf 12550774955) (lf 12550774955)) (lf 14832722075) (lf 3195173) (lf 13691191372))) (node (node (node (lf 7158066364012550996100) (lf 8855220876281263800364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015911276715) (lf 140753059119208) (lf 105015911276715) (lf 105015911276715)) (lf 909355) (lf 1089590)) (node (node (lf 7600770206283894702214) (lf 927843783457488954) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 13490512069) (lf 141303419314353) (lf 112159112200268)) (node (node (lf 855771350710796430) (lf 1022425976996937748) (lf 855771350710796430) (lf 855771350710796430)) (lf 132505178579089) (lf 140754468897004) (lf 112161863598126)) (node (node (lf 1062946280693907620) (lf 140749300678670) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 69825364418639) (lf 3375437) (lf 17046683732))) (node (node (node (lf 1630343) (lf 963864884029325356) (lf 1630343) (lf 1630343)) (node (lf 8389042221) (lf 972891875030270032) (lf 8389042221) (lf 8389042221)) (lf 8389533805) (lf 1089656)) (node (node (lf 14161191059) (lf 9298239979323086733370) (lf 14161191059) (lf 14161191059)) (lf 1695947) (lf 2023635) (lf 139646903238740)) (node (node (lf 125906229502117) (lf 1022424878693253158) (lf 125906229502117) (lf 125906229502117)) (lf 51132995510293) (lf 140204243271870) (lf 125356405981236)) (node (node (lf 105015105904783) (lf 972859989193064470) (lf 105015105904783) (lf 105015105904783)) (lf 1859747) (lf 3391845) (lf 138554572243056))) (node (node (node (lf 7379454317793767374980) (lf 1135002771931168814) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 55531042054213) (lf 15906480301) (lf 1080958477495304236)) (node (node (lf 1252030384766599174) (lf 1135032458745249876) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 8117504253868195217548) (lf 16980549813) (lf 11544018988)) (node (node (lf 7046766631) (lf 118760007295064) (lf 7046766631) (lf 7046766631)) (lf 1108004270019068054) (lf 3195149) (lf 17046683702)) (node (node (lf 3959873587) (lf 140748629196838) (lf 3959873587) (lf 3959873587)) (lf 108203214782563297027211302) (lf 3506545) (lf 126454441230390)))) (node (node (node (node (lf 1335429) (lf 126454441230420) (lf 1335429) (lf 1335429)) (node (lf 1396180759362289702) (lf 17181425848) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 132506789404841) (lf 3383707)) (node (node (lf 774698310208405636) (lf 1026938369496236086) (lf 774698310208405636) (lf 774698310208405636)) (lf 8486430125394151096454) (lf 17114718383) (lf 131950321729590)) (node (node (lf 102815008776331) (lf 972854491970469900) (lf 102815008776331) (lf 102815008776331)) (lf 1071970524325265550) (lf 1693419988264583256) (lf 113261241024556)) (node (node (lf 11745452171) (lf 127558583386206) (lf 11745452171) (lf 11745452171)) (lf 120960373571738) (lf 3522863) (lf 117661569302606))) (node (node (node (lf 565253) (lf 1035922479140749356) (lf 565253) (lf 565253)) (node (lf 104466155454618) (lf 118760007254104) (lf 104466155454618) (lf 104466155454618)) (lf 1941731) (lf 13691297868)) (node (node (lf 11879456911) (lf 9371873833230728282170) (lf 11879456911) (lf 11879456911)) (lf 14027399365) (lf 9445818464107210014896) (lf 1135019265209892940)) (node (node (lf 12013838499) (lf 1022424877619511318) (lf 12013838499) (lf 12013838499)) (lf 1080978823360086160) (lf 2089087) (lf 125356003328046)) (node (node (lf 1062946280693858444) (lf 140747018584078) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 778321) (lf 3457359) (lf 138552827412566))) (node (node (node (lf 1384583) (lf 8412679162496524402732) (lf 1384583) (lf 1384583)) (node (lf 140200551768223) (lf 1153042464845299792) (lf 140200551768223) (lf 140200551768223)) (lf 7315693645) (lf 17046757502)) (node (node (lf 12013756563) (lf 1135019264605585484) (lf 12013756563) (lf 12013756563)) (lf 1679437) (lf 1728691) (lf 1080981567373705302)) (node (node (lf 8412526040113556504708) (lf 124807724531780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 102762974726248130400518164) (lf 17249059056) (lf 138550545711156)) (node (node (lf 8781505959783715618958) (lf 972862188216320026) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 107598678076773038304280612) (lf 3359079) (lf 139654889193596))) (node (node (node (lf 1812062219) (lf 9372080995515052818484) (lf 1812062219) (lf 1812062219)) (lf 125907840344261) (lf 7584211023) (lf 1135002772535476270)) (node (node (lf 118208171548823) (lf 138546787582036) (lf 118208171548823) (lf 118208171548823)) (lf 8707854109071898083468) (lf 8523817079) (lf 12483543098)) (node (node (lf 15637749927) (lf 1022435875822960708) (lf 15637749927) (lf 15637749927)) (lf 1777753) (lf 3211535) (lf 117660227125306)) (node (node (lf 12148170899) (lf 127555698294888) (lf 12148170899) (lf 12148170899)) (lf 9076870068535266394278) (lf 3252619) (lf 927843788423544890)))) (node (node (node (node (lf 1335431) (lf 117658348355670) (lf 1335431) (lf 1335431)) (node (lf 101716906541208) (lf 114361558089808) (lf 101716906541208) (lf 101716906541208)) (lf 1080992019110461608) (lf 3506559)) (node (node (lf 1215997189164187654) (lf 1144031961552699446) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 4899528773) (lf 1657386792662171752) (lf 927843786745823290)) (node (node (lf 12550627467) (lf 124806382075918) (lf 12550627467) (lf 12550627467)) (lf 7583965263) (lf 1040507) (lf 126455380754476)) (node (node (lf 1417261) (lf 1044931879969292300) (lf 1417261) (lf 1417261)) (lf 8389369941) (lf 3391803) (lf 138552290541646))) (node (node (node (lf 1613957) (lf 8855274919476792344620) (lf 1613957) (lf 1613957)) (node (lf 483381) (lf 7969930296323065118788) (lf 483381) (lf 483381)) (lf 1958091) (lf 1106004)) (node (node (lf 14027202705) (lf 1135009369000935482) (lf 14027202705) (lf 14027202705)) (lf 15638077641) (lf 958515) (lf 113258624122958)) (node (node (lf 8338730055520019054755) (lf 1044959918186889238) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1761491) (lf 1720444884832075870) (lf 138550143057966)) (node (node (lf 1360147563759845390) (lf 972878684514615316) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 1585318752055656528) (lf 3424597) (lf 15301804132))) (node (node (node (lf 1384581) (lf 1135001672419835948) (lf 1384581) (lf 1384581)) (node (lf 139650795946142) (lf 1153042465382170712) (lf 139650795946142) (lf 139650795946142)) (lf 16980517101) (lf 10604290168)) (node (node (lf 1243022085866012676) (lf 9372026965513663807564) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 114912724082829) (lf 8121131109) (lf 125353252028516)) (node (node (lf 88859811084653856798556166) (lf 15235268792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 48934106488855) (lf 3514795) (lf 13825065014)) (node (node (lf 797232803100295312) (lf 140749300858916) (lf 797232803100295312) (lf 797232803100295312)) (lf 9003074085041039229092) (lf 3359083) (lf 963865988372807726))) (node (node (node (lf 13624254603) (lf 963872580610506806) (lf 13624254603) (lf 13624254603)) (lf 1026932878448541828) (lf 7449927727) (lf 1026919680013271092)) (node (node (lf 963857191877664902) (lf 8855473100950141190230) (lf 963857191877664902) (lf 963857191877664902)) (lf 52232238784527) (lf 8523800679) (lf 14362591318)) (node (node (lf 12416589993) (lf 1022435875957178438) (lf 12416589993) (lf 12416589993)) (lf 8120901717) (lf 3178773) (lf 12483231802)) (node (node (lf 1482805) (lf 140750643134532) (lf 1482805) (lf 1482805)) (lf 1908841) (lf 3449251) (lf 102265185566778)))) (node (node (node (node (lf 1597579) (lf 1135032461027147876) (lf 1597579) (lf 1597579)) (node (lf 12416516248) (lf 118759604600920) (lf 12416516248) (lf 12416516248)) (lf 1080992018976014504) (lf 11678031918)) (node (node (lf 113810124955787) (lf 7600977394952135344186) (lf 113810124955787) (lf 113810124955787)) (lf 5436416069) (lf 141303419363537) (lf 1080966174076698682)) (node (node (lf 105014032031887) (lf 1022407285298987028) (lf 105014032031887) (lf 105014032031887)) (lf 114912858316945) (lf 141304224719069) (lf 139649520484396)) (node (node (lf 97318390243469) (lf 7969930265536739541004) (lf 97318390243469) (lf 97318390243469)) (lf 16913244364) (lf 3547567) (lf 15435874388))) (node (node (node (lf 581639) (lf 8412634126500250615852) (lf 581639) (lf 581639)) (node (lf 8389091373) (lf 1153035867104346182) (lf 8389091373) (lf 8389091373)) (lf 1663147) (lf 15435874311)) (node (node (lf 1812127763) (lf 9371909862027747311674) (lf 1812127763) (lf 1812127763)) (lf 13758980291) (lf 2007267) (lf 131950321729620)) (node (node (lf 88255274378863047984037892) (lf 124806919127076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1728659) (lf 140754603131118) (lf 112162266251316)) (node (node (lf 105015240155303) (lf 1153035863748902932) (lf 105015240155303) (lf 105015240155303)) (lf 811043) (lf 3408225) (lf 15436021862))) (node (node (node (lf 1646737) (lf 9297996778346138517550) (lf 1646737) (lf 1646737)) (node (lf 14161584323) (lf 140753058463838) (lf 14161584323) (lf 14161584323)) (lf 15906676941) (lf 918828890909671468)) (node (node (lf 98966046916740) (lf 9298185947122674466894) (lf 98966046916740) (lf 98966046916740)) (lf 121510062301325) (lf 8389566549) (lf 1144046255673950320)) (node (node (lf 1035923583082487942) (lf 124809066774616) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119311441748167) (lf 3211529) (lf 15435874358)) (node (node (lf 1080961229026295952) (lf 1153040262869221412) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1892455) (lf 3408241) (lf 113260301500470))) (node (node (node (lf 11476885643) (lf 1035940071326974006) (lf 11476885643) (lf 11476885643)) (lf 98530627489893313900199942) (lf 16175194343) (lf 1144013270325116980)) (node (node (lf 14563877015) (lf 9372026971011221946454) (lf 14563877015) (lf 14563877015)) (lf 114912858267791) (lf 7986798647) (lf 1294456)) (node (node (lf 3154485291) (lf 124808529166416) (lf 3154485291) (lf 3154485291)) (lf 119311374549144) (lf 3227927) (lf 13690896460)) (node (node (lf 134702591025317) (lf 990910677089222744) (lf 134702591025317) (lf 134702591025317)) (lf 66528037642343) (lf 3219847) (lf 1035940075085283404))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113260301844558) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002839869819446395028) (lf 17181311070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 66527500738601) (lf 3473789)) (node (node (lf 9887797121270128132100) (lf 1144027563506122806) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 127008023044291) (lf 16040911055) (lf 117656670355510)) (node (node (lf 155032951603210) (lf 124806382059532) (lf 155032951603210) (lf 155032951603210)) (lf 8781587041621250719886) (lf 139654554501334) (lf 11543167020)) (node (node (lf 11611234443) (lf 1044959922616074328) (lf 11611234443) (lf 11611234443)) (lf 14765670602) (lf 3227941) (lf 138552156323916))) (node (node (node (lf 106501) (lf 837764092583657516) (lf 106501) (lf 106501)) (node (lf 105015911276699) (lf 936856487383924804) (lf 105015911276699) (lf 105015911276699)) (lf 811051) (lf 1105974)) (node (node (lf 7600842263877932630150) (lf 8855364999165921312826) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 14027399367) (lf 132506789224625) (lf 1026932874152804428)) (node (node (lf 2617548835) (lf 1022431474555158548) (lf 2617548835) (lf 2617548835)) (lf 1080978823360118984) (lf 140754468896988) (lf 113261375242286)) (node (node (lf 8707655931444491223180) (lf 140749837549582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6376104025) (lf 3457357) (lf 125358687682646))) (node (node (node (lf 1188989886728814596) (lf 1035922479140995116) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 105015911243935) (lf 8560262142076933308496) (lf 105015911243935) (lf 105015911243935)) (lf 7584194637) (lf 983047)) (node (node (lf 10403111059) (lf 1135009369001230394) (lf 10403111059) (lf 10403111059)) (lf 13893197963) (lf 2023603) (lf 1026938371845161046)) (node (node (lf 6641602578041397330052) (lf 1022431475763118118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 102762974726248130400632900) (lf 141304359002353) (lf 126455917625396)) (node (node (lf 7010555477762724118670) (lf 1153040261929697302) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1876069) (lf 3424613) (lf 139654083887216))) (node (node (node (lf 1138699) (lf 9298122879135705120814) (lf 1138699) (lf 1138699)) (lf 55531042086981) (lf 1957999) (lf 94566926450732)) (node (node (lf 1252047976952643590) (lf 1135033558256894036) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 8707800064226900869260) (lf 16443547829) (lf 11678236718)) (node (node (lf 11342766245) (lf 127558584090728) (lf 11342766245) (lf 11342766245)) (lf 9076770979996205891734) (lf 3244301) (lf 112162668904506)) (node (node (lf 3691405347) (lf 12752191664) (lf 3691405347) (lf 3691405347)) (lf 135805324288167) (lf 3359091) (lf 131951999451190)))) (node (node (node (node (lf 1597573) (lf 131951999451220) (lf 1597573) (lf 1597573)) (node (lf 1396180759362289686) (lf 972885284000301124) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 132506789388489) (lf 3408255)) (node (node (lf 918813498284261508) (lf 1035945568885194806) (lf 918813498284261508) (lf 918813498284261508)) (lf 8486466154191170060422) (lf 16040714415) (lf 8926462006)) (node (node (lf 10671579275) (lf 1022435872064864268) (lf 10671579275) (lf 10671579275)) (lf 1712209) (lf 1693419988264484952) (lf 11543412780)) (node (node (lf 12550758563) (lf 17181728862) (lf 12550758563) (lf 12550758563)) (lf 14094516378) (lf 3359031) (lf 126457662455886))) (node (node (node (lf 1155205) (lf 94566053494828) (lf 1155205) (lf 1155205)) (node (lf 104466155389082) (lf 140751985426520) (lf 104466155389082) (lf 104466155389082)) (lf 1941707) (lf 13825515598)) (node (node (lf 14026940559) (lf 963872580610719802) (lf 14026940559) (lf 14026940559)) (lf 14564270277) (lf 8892402629997261095088) (lf 113258623828046)) (node (node (lf 11476983971) (lf 1022425977131155478) (lf 11476983971) (lf 11476983971)) (lf 1080978823225868432) (lf 14093884496544902529118) (lf 126455514972206)) (node (node (lf 1433647) (lf 101166882127892) (lf 1433647) (lf 1433647)) (lf 761945) (lf 3260753) (lf 139652339056726))) (node (node (node (lf 1646727) (lf 8855401020266358947884) (lf 1646727) (lf 1646727)) (node (lf 105015844126878) (lf 1044949469739335760) (lf 105015844126878) (lf 105015844126878)) (lf 8389501005) (lf 10604290102)) (node (node (lf 14161240211) (lf 1144026463994544204) (lf 14161240211) (lf 14161240211)) (lf 44535388872717) (lf 1108019663920054450) (lf 117656670634070)) (node (node (lf 1368103) (lf 114361021259856) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 17249042672) (lf 139650057355316)) (node (node (lf 8781505959233624260750) (lf 101166882258980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 107598678076771388835266596) (lf 3424615) (lf 94568603877420))) (node (node (node (lf 9597722763) (lf 918836583665713206) (lf 9597722763) (lf 9597722763)) (lf 918844288368394372) (lf 7584210991) (lf 98964972421172)) (node (node (lf 711652314142883974) (lf 8486529212276024311894) (lf 711652314142883974) (lf 711652314142883974)) (lf 1695823) (lf 8121147495) (lf 13691502668)) (node (node (lf 11879653541) (lf 124807723860036) (lf 11879653541) (lf 11879653541)) (lf 5973401685) (lf 3244303) (lf 125356808634426)) (node (node (lf 12550824099) (lf 17181376688) (lf 12550824099) (lf 12550824099)) (lf 8781695141208057757862) (lf 3375481) (lf 102265185271866)))) (node (node (node (node (lf 1597575) (lf 1135024764445753430) (lf 1597575) (lf 1597575)) (node (lf 12416614568) (lf 1044949475108126800) (lf 12416614568) (lf 12416614568)) (lf 8855486620552901755048) (lf 3539327)) (node (node (lf 1216014781350232070) (lf 1035953265466703926) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 5436416071) (lf 1657386792662171728) (lf 102263507550266)) (node (node (lf 837756402512576650) (lf 1022424877082640398) (lf 837756402512576650) (lf 837756402512576650)) (lf 7583965261) (lf 1007675) (lf 131952938975276)) (node (node (lf 3020201997) (lf 140749300662284) (lf 3020201997) (lf 3020201997)) (lf 8389369933) (lf 3473723) (lf 139651802185806))) (node (node (node (lf 122887) (lf 837764096744439852) (lf 122887) (lf 122887)) (node (lf 483373) (lf 972885277960503364) (lf 483373) (lf 483373)) (lf 1958059) (lf 15301910628)) (node (node (lf 1204243) (lf 8855401027962940342330) (lf 1204243) (lf 1204243)) (lf 15638143177) (lf 974931) (lf 1135020364721520718)) (node (node (lf 1351717) (lf 124806382174234) (lf 1351717) (lf 1351717)) (lf 14430134467) (lf 14093884496544902529118) (lf 139649654702126)) (node (node (lf 97318524510375) (lf 990893083024130068) (lf 97318524510375) (lf 97318524510375)) (lf 827491) (lf 3490133) (lf 138553766936676))) (node (node (node (lf 1646725) (lf 837765192095285294) (lf 1646725) (lf 1646725)) (node (lf 4765294659) (lf 140751984640088) (lf 4765294659) (lf 4765294659)) (lf 16175177933) (lf 810742499852582956)) (node (node (lf 1243039680132456452) (lf 9372081008709192351820) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 121509793849485) (lf 8121131093) (lf 1135032459349426276)) (node (node (lf 783718705347707014) (lf 124807724597316) (lf 783718705347707014) (lf 783718705347707014)) (lf 52232641372183) (lf 3547567) (lf 688182)) (node (node (lf 1080961229026328744) (lf 882806693040783396) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8707908163813707907236) (lf 3457387) (lf 1035923582410866734))) (node (node (node (lf 10403045515) (lf 1026922976333217846) (lf 10403045515) (lf 10403045515)) (lf 1026932878649892996) (lf 8523735119) (lf 1080962875541815348)) (node (node (lf 963857191810515078) (lf 1035945570093285462) (lf 963857191810515078) (lf 963857191810515078)) (lf 52232104501263) (lf 8523800663) (lf 15302115428)) (node (node (lf 15637815465) (lf 124807858077766) (lf 15637815465) (lf 15637815465)) (lf 14564376776) (lf 3195157) (lf 138550948364346)) (node (node (lf 3557072917) (lf 140750777352262) (lf 3557072917) (lf 3557072917)) (lf 62129454243941) (lf 3473785) (lf 1135009371282964538)))) (node (node (node (node (lf 1335443) (lf 1080990365010231398) (lf 1335443) (lf 1335443)) (node (lf 101716906541208) (lf 1044953873154637912) (lf 101716906541208) (lf 101716906541208)) (lf 909421) (lf 11678048302)) (node (node (lf 113811198697611) (lf 918836584202731578) (lf 113811198697611) (lf 113811198697611)) (lf 7047028805) (lf 141303419363505) (lf 102263507845178)) (node (node (lf 105014031999119) (lf 124806382125076) (lf 105014031999119) (lf 105014031999119)) (lf 132505178595529) (lf 141304224653533) (lf 98967723868206)) (node (node (lf 130304007577741) (lf 1153035863212032012) (lf 130304007577741) (lf 130304007577741)) (lf 6376054863) (lf 3227975) (lf 16107044948))) (node (node (node (lf 1171591) (lf 9298077842039919706156) (lf 1171591) (lf 1171591)) (node (lf 434221) (lf 972886377472131142) (lf 434221) (lf 434221)) (lf 1071986468854513834) (lf 15436144742)) (node (node (lf 10134659219) (lf 8855464078357723643962) (lf 10134659219) (lf 10134659219)) (lf 1679563) (lf 2007251) (lf 8926462036)) (node (node (lf 99517413499043) (lf 1022424878559035428) (lf 99517413499043) (lf 99517413499043)) (lf 51133264076869) (lf 1153061708850118846) (lf 113261777895476)) (node (node (lf 105015240155279) (lf 140749300744214) (lf 105015240155279) (lf 105015240155279)) (lf 1876195) (lf 3473761) (lf 138553901154406))) (node (node (node (lf 1384601) (lf 918829987132964910) (lf 1384601) (lf 1384601)) (lf 14161600707) (lf 15906676909) (lf 94566926155820)) (node (node (lf 98966248267908) (lf 9298239990318203011150) (lf 98966248267908) (lf 98966248267908)) (lf 130306155323533) (lf 8389566517) (lf 1144046255808168048)) (node (node (lf 1035923583015338118) (lf 118759604838488) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 119311441649815) (lf 3227913) (lf 16107044918)) (node (node (lf 1080961228892078224) (lf 140748494979108) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 57731273252903) (lf 3441009) (lf 10603888694))) (node (node (node (lf 13624369291) (lf 112158239719478) (lf 13624369291) (lf 13624369291)) (lf 118211393167559) (lf 17114734831) (lf 102263641554998)) (node (node (lf 12416393365) (lf 1135032458745413732) (lf 12416393365) (lf 12416393365)) (lf 113813078204559) (lf 7986667575) (lf 16912728188)) (node (node (lf 3959808043) (lf 1044959922079203408) (lf 3959808043) (lf 3959808043)) (lf 119311374549144) (lf 3277079) (lf 117661435084876)) (node (node (lf 134702591025301) (lf 118759067730008) (lf 134702591025301) (lf 134702591025301)) (lf 62129454243913) (lf 3375485) (lf 1135019266887614540))))) (node (node (node (node (node (lf 1138821) (lf 1135020366399242318) (lf 1138821) (lf 1138821)) (node (lf 1098977826827436180) (lf 140753059053672) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 132506789404901) (lf 3506557)) (node (node (lf 1207006484530044932) (lf 8053751862) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 127008023109831) (lf 16040911023) (lf 117656804573238)) (node (node (lf 102815008776339) (lf 1022424876948422668) (lf 102815008776339) (lf 102815008776339)) (lf 1071971074416656526) (lf 13872496543863466164312) (lf 102266124582956)) (node (node (lf 11745452195) (lf 140751984681048) (lf 11745452195) (lf 11745452195)) (lf 14765670554) (lf 3162407) (lf 139651667968076))) (node (node (node (lf 172037) (lf 918828887084285996) (lf 172037) (lf 172037)) (node (lf 105015911211163) (lf 972891881472720976) (lf 105015911211163) (lf 105015911211163)) (lf 109412288176133264657432618) (lf 12483338298)) (node (node (lf 7600842271574581174406) (lf 927843785873408058) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 14564270279) (lf 141303419117745) (lf 1080976069681348684)) (node (node (lf 11208532131) (lf 1022435872601735188) (lf 11208532131) (lf 11208532131)) (lf 941365585509941392) (lf 140754468831452) (lf 11677630510)) (node (node (lf 1062946280693907596) (lf 1153035863346249742) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 778333) (lf 3490125) (lf 131955757547606))) (node (node (node (lf 1187975) (lf 94566053740588) (lf 1187975) (lf 1187975)) (node (lf 140200551866543) (lf 1153040265822011472) (lf 140200551866543) (lf 140200551866543)) (lf 7584194605) (lf 1106040)) (node (node (lf 12013723795) (lf 9298086866831360507980) (lf 12013723795) (lf 12013723795)) (lf 1663171) (lf 1859795) (lf 1035945571099918422)) (node (node (lf 8412490009117514285188) (lf 1022435873809694758) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 102762974726248130400632852) (lf 141304291885296) (lf 131953475846196)) (node (node (lf 8781442908838841073806) (lf 140749300776986) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 57731139018789) (lf 3457381) (lf 16912449656))) (node (node (node (lf 1006739467) (lf 9298185929530488422446) (lf 1006739467) (lf 1006739467)) (lf 125907571876035) (lf 7584211047) (lf 1135001673023848492)) (node (node (lf 1252047979033059334) (lf 1135039055815114836) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 8707854109071898132620) (lf 138554908639412) (lf 12080889908)) (node (node (lf 11879653543) (lf 1022425980218163268) (lf 11879653543) (lf 11879653543)) (lf 1108004270018969750) (lf 3260685) (lf 113262180548666)) (node (node (lf 12550840499) (lf 118759605272664) (lf 12550840499) (lf 12550840499)) (lf 131407143297191) (lf 3391859) (lf 10604183606)))) (node (node (node (node (lf 1138823) (lf 138549069316180) (lf 1138823) (lf 1138823)) (node (lf 1396180759362191382) (lf 990899682509815876) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 132506789388457) (lf 3441023)) (node (node (lf 918828891648401540) (lf 117655797940278) (lf 918828891648401540) (lf 918828891648401540)) (lf 8486466157489772093574) (lf 1974385) (lf 138547391594550)) (node (node (lf 12550660251) (lf 1044959917515800588) (lf 12550660251) (lf 12550660251)) (lf 5436465229) (lf 1693419988130267224) (lf 117659287601196)) (node (node (lf 12550758539) (lf 140753059471464) (lf 12550758539) (lf 12550758539)) (lf 1810525) (lf 3424567) (lf 131955220676686))) (node (node (node (lf 1220741) (lf 7527109346167288709164) (lf 1220741) (lf 1220741)) (node (lf 102816283967642) (lf 120959030509660) (lf 102816283967642) (lf 102816283967642)) (lf 1941675) (lf 13825531982)) (node (node (lf 11879456909) (lf 1080966172667183162) (lf 11879456909) (lf 11879456909)) (lf 15638012101) (lf 9445818464107209818288) (lf 1080977169192976462)) (node (node (lf 12013854883) (lf 1022435872735952918) (lf 12013854883) (lf 12013854883)) (lf 1728595) (lf 1720444884832141422) (lf 131953073193006)) (node (node (lf 1360147563759878182) (lf 140749300727828) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 761937) (lf 3375445) (lf 126459138850916))) (node (node (node (lf 1187973) (lf 963864886311043116) (lf 1187973) (lf 1187973)) (node (lf 139650796044462) (lf 140751447769168) (lf 139650796044462) (lf 139650796044462)) (lf 8389500973) (lf 102265185673274)) (node (node (lf 7748434236364146507923) (lf 9298122895628379537484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100344827939109294114947140) (lf 2007157) (lf 117656804851798)) (node (node (lf 30239724216359) (lf 11811971166) (lf 30239724216359) (lf 30239724216359)) (lf 52232775721031) (lf 3162371) (lf 12482723894)) (node (node (lf 132503030849709) (lf 104465417142308) (lf 132503030849709) (lf 132503030849709)) (lf 128108474179749) (lf 3457383) (lf 927837191353778222))) (node (node (node (lf 10403029131) (lf 927843783054671926) (lf 10403029131) (lf 10403029131)) (lf 8412634141899923931268) (lf 8523735143) (lf 837768495663366196)) (node (node (lf 7895918115861830975622) (lf 8855464093750886432854) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 44535523139599) (lf 8121147479) (lf 13825720398)) (node (node (lf 12416524453) (lf 1044959921273897028) (lf 12416524453) (lf 12416524453)) (lf 66526426882133) (lf 3260687) (lf 126456320278586)) (node (node (lf 12550824083) (lf 118760007925848) (lf 12550824083) (lf 12550824083)) (lf 9076843046387410583718) (lf 3408249) (lf 1026922980225876026)))) (node (node (node (node (lf 1204363) (lf 1035953269224816740) (lf 1204363) (lf 1204363)) (node (lf 12416614552) (lf 140751448506448) (lf 12416614552) (lf 12416614552)) (lf 1049465172316979368) (lf 1294471)) (node (node (lf 96217938927759) (lf 1080989262411497526) (lf 96217938927759) (lf 96217938927759)) (lf 5973286983) (lf 1657386792662138960) (lf 963872583764852794)) (node (node (lf 87421577519247) (lf 1044959917650018318) (lf 87421577519247) (lf 87421577519247)) (lf 12396716465226540220488) (lf 2072701) (lf 11543707692)) (node (node (lf 97318390292621) (lf 882806691430170636) (lf 97318390292621) (lf 97318390292621)) (lf 68725718556749) (lf 3522875) (lf 14362001492))) (node (node (node (lf 188423) (lf 918828887621337132) (lf 188423) (lf 188423)) (node (lf 1024059) (lf 1153040265016705092) (lf 1024059) (lf 1024059)) (lf 1859787) (lf 15301640199)) (node (node (lf 1543675923) (lf 963872582892437562) (lf 1543675923) (lf 1543675923)) (lf 5302231115) (lf 111830139851395718072385586) (lf 1135020364855738446)) (node (node (lf 55528894341157) (lf 1022424877887946778) (lf 55528894341157) (lf 55528894341157)) (lf 14430134419) (lf 141304358953151) (lf 12080037940)) (node (node (lf 105015240155307) (lf 140749837598740) (lf 105015240155307) (lf 105015240155307)) (lf 843875) (lf 3424599) (lf 139653278580836))) (node (node (node (lf 1253521) (lf 963865983540707374) (lf 1253521) (lf 1253521)) (node (lf 13356277955) (lf 1153049062452035672) (lf 13356277955) (lf 13356277955)) (lf 16175177901) (lf 94566925910060)) (node (node (lf 99516071190675) (lf 963883575726997582) (lf 99516071190675) (lf 99516071190675)) (lf 121510062301381) (lf 8121131061) (lf 1135033558861054054)) (node (node (lf 8486285992611741450374) (lf 124808529903696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 103367511432038939215151174) (lf 3383707) (lf 14362001462)) (node (node (lf 8855234388183685070992) (lf 140749837729828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9003056068993060733092) (lf 3285391) (lf 1135002774213197870))) (node (node (node (lf 11476787339) (lf 102262634922038) (lf 11476787339) (lf 11476787339)) (lf 1630279) (lf 8523735087) (lf 98964972961844)) (node (node (lf 10268893333) (lf 9298194958719975735382) (lf 10268893333) (lf 10268893333)) (lf 100949364644900102929465414) (lf 8523800631) (lf 15436333158)) (node (node (lf 15637881001) (lf 972891875365814352) (lf 15637881001) (lf 15637881001)) (lf 119311374549144) (lf 3277077) (lf 139650460008506)) (node (node (lf 101716973740197) (lf 972891880533196880) (lf 101716973740197) (lf 101716973740197)) (lf 66527500755045) (lf 3506553) (lf 927853684028194892)))) (node (node (node (node (lf 1597587) (lf 126454441377894) (lf 1597587) (lf 1597587)) (node (lf 1531963) (lf 140751985377368) (lf 1531963) (lf 1531963)) (lf 892971) (lf 12080685108)) (node (node (lf 113811198828687) (lf 8855355991966666555450) (lf 113811198828687) (lf 113811198828687)) (lf 7047094345) (lf 141303419347153) (lf 1135009369605242938)) (node (node (lf 87421510402190) (lf 124806918995988) (lf 87421510402190) (lf 87421510402190)) (lf 132505178595473) (lf 139104664527069) (lf 11677384750)) (node (node (lf 130303739076749) (lf 1153040261258608652) (lf 130303739076749) (lf 130303739076749)) (lf 8523604055) (lf 3260743) (lf 983124))) (node (node (node (lf 1237127) (lf 7896134299634698403884) (lf 1237127) (lf 1237127)) (node (lf 1024053) (lf 1153040265150922822) (lf 1024053) (lf 1024053)) (lf 1941613) (lf 16107217008)) (node (node (lf 10403094675) (lf 1026922977675739194) (lf 10403094675) (lf 10403094675)) (lf 13758980235) (lf 2007219) (lf 138547391594580)) (node (node (lf 125905692565667) (lf 1044959919126413348) (lf 125905692565667) (lf 125905692565667)) (lf 51133264076821) (lf 140754603131070) (lf 12080283700)) (node (node (lf 131404458762415) (lf 7969930271034297679894) (lf 131404458762415) (lf 131404458762415)) (lf 1892579) (lf 3490145) (lf 139653412798566))) (node (node (node (lf 1646745) (lf 9298086850338686091310) (lf 1646745) (lf 1646745)) (lf 8338874188302428700867) (lf 16980484301) (lf 94567060373548)) (node (node (lf 1237015) (lf 9372026966613175435342) (lf 1237015) (lf 1237015)) (lf 121509793800333) (lf 7852564565) (lf 138547391594616)) (node (node (lf 1384489) (lf 127558584041576) (lf 1384489) (lf 1384489)) (lf 1108004270019068102) (lf 3260681) (lf 983094)) (node (node (lf 1466419) (lf 140749300875302) (lf 1466419) (lf 1466419)) (lf 108203214782563847118798918) (lf 3457393) (lf 117658348077110))) (node (node (node (lf 7453250302387237781643) (lf 1135019264605519926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127008023060679) (lf 16175194319) (lf 112159112134710)) (node (node (lf 14563877013) (lf 9372081021903331885156) (lf 14563877013) (lf 14563877013)) (lf 131405532684431) (lf 17114783975) (lf 17046945918)) (node (node (lf 11745468587) (lf 990910671921840216) (lf 11745468587) (lf 11745468587)) (lf 14564262040) (lf 3162395) (lf 125358016593996)) (node (node (lf 828761849185206420) (lf 140751985311832) (lf 828761849185206420) (lf 828761849185206420)) (lf 66527500754985) (lf 3391869) (lf 113260301549646))))))
set_option maxRecDepth 524288 in
private def p18247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e22f8c00f164517ae0168aa08bd300b454b45e589f22b4229ac4770a6917862388a5c8baf00dc59345cb876e2caa2dfc46d155d0f7e28985be87930ed41e440d3804e034a09dc3b707bd04e6014813a81cf00a409c4085804a0212040c0250101020e0128082810f009404340e5806e0392071c03701cd024e01b80e2806b00d40494095806a02520a9c03902a5035601380d484f700ec13d45318a2614c21f0c3b707c116c630085b08b8718042e1455b8c16156a2e0c60b0b951636305858c8acf175c2b3456f8bae15ba2d6c5d70b59167e2eb859e8af717ac2bd459d8bd616722dac5c10b69169e2e085a6884f178421345df8bc2177a2e2c5f30be116ce2f985b28b4317cc2e245998b321682002c5f90009161e2fc8586896f17a425b455b8bca12da022c55b008915662ac804495cb144c57242218a2a088228cc5110a310f2e1da83ca879b0ed41e64b25807e2c92597c3bf165d2cf618c8b3c9673115459c4b1782fe2c5a556c1651559174e1de85d29593060c56443a388ea0e8a552c16515490556020815482af01040ab4159808205620aec04102b90a36021828c8517010c145428980860a22147c043051d051e018814694ff0e6453f408d805a0232099c3c30265097e1e0825e81b700bc06d40d9805e0362052c03d01490fc61df83f081df00fc07740f1807e03c207ac03f01e903ce01f80f2814f00f405340a1807a0282051c03d0145023e016808e81db00fc07640dd805e03721e9c3bd07a50f5e1de83d687df0efc1f743ed877e0fb21f5c3bf07d50fa61df83e8828b00c40a24149806205220a5c031029509be019826e84db00cc1364273806609ca138c03304e109d6019827487ab0ef41ea43d9877a0f62599c4571665153e20c8a06800b153c0024079814201dc03c843c84bb0a341e0825d09992d0e21c818f031a133419bc335066e008a5a0c04306c12c8e00d82c516452cfe0808212967b11fc59dc2b9060d2ce623f8319095d2c161db847309f62ce22ffcb050bfd2ce60a883e0966f11ec25545ab8bc216aa59acb1116612cce0168031039e05fc0d24b3183c2082a594c0451652021a597c47b07d52cb61c88a808b9b0e6c53d45a98b9a17cc2d445c78bc2171a595c46f07bd15762f5855d008917ee2e285f30c05179e30085e7096d15d62fd85749653158c2ad4b27816e0392592c0fb01d92c8e146830a8b1f17cc2c745698bf215a2590c5cf0b29158e2fd8562963f09841a24b1d808a04ec2c1855a8b0b17ac2c24b1b815a018a58cc10100c52c5e0e7848103912c5624482c30a86130c1c24b138302008a2dbc5150b7d166e2f985b68b2f166c2cb4b118b22173e2f085ce961f0e342618542961b02cc1968b0b80c20772584cac508792c1e2238494960b18042dd43e3876e0f8a581c4f308de14b2568c27907bd299618c830494c329841178a6503da2b42580c4530a9515fe2fc857e8abf157c0224a61887606340c78a6095ff0ad40314afd88aa12a22eac4690a59109e2ea842695f711f429d4af988ae0b0c56e4af78a0214ea57ac4cb15e707b40f78acd959a0e322a8c5510bfd2bc625e852895df0c4424a4aed831210f2575c2b915d3027c1834ae78312091c2458229098a150a299c5130a652b9623a853295c711f42a04ae188fe2a8a2dfc4f70a61154e2a985be86f3122c2a1435986da0d621bac37500be0de20ecc2490a8507560ec805903a92ace048830686cf0924559436186ce130c1b04adf88ee14be28984f70a5d2b7623f843c95b70b14160802295b3144c28c858b15af144c279846f0a5d2b561df8485050e140c1f84ad385722af22e9c16b02ca0f4a2abc5570ba6109a568c1ef159b0b245664acf80fa0444566c2c700452b2e15f82bb00452b2623081a2958f2ae43074ac587820f0c01143a389ea0e8c29645a58bc21692561c493158317fc30085da957f299c2ec4abd88c62a8a55dc4691563144c2974609821e085a2c5cab10c1115562aa858a8a6b144c0bd8534957317cc2e64ab782fa06ba557c17b035d0f8e13c83e28a6b14d455781ae956b05f40f182209567043c118452d8a2614b2558c60b0bf916262f08588955f16242f08610955b01040aa84871529157e2eb855e841300c40b28127029107fe0ff84bf04112aae020816703760552061c333070d030606180c109992aa60f38228954f00bc07e806287cf0efc1f3843c954b049c0a34aa3830610f2128c24d09160942550c08b011a2a7e0bf8463153b0af421e4a9b89420cb254cc3bf09fe133254bc08b011a118c0d1408b805a022a2c1c5fb0b052a460208a90952b0594020812702b12a4e0dd815a95230564005806282b701040b3815a951f1164270852286ef015c1bb4a8d86620db41ab4a8b891a0c2a544c109021a008a543c51303c613dc1108a750a5d0ca653e83b2864b0c9402d8328950b06340c78a5f94be0e32541c1e7040d2a061b683b287a30ef41e84a7f88be0af429484bd071529f653385b894f70ccc53cc2c3070929de161838c94eb18342c9c6010b2529ce18783b294e30dcc2854a6f821e29b6161821786660e3210ac21700ba0852535c37109de29a626b850a94cf182c3044a658716132c1174a6386660e12530c38b14bf0ce419d802294bb0e7415b827905ed104e02b805d03b9104620880610825) (ReplayFast.packedGroup 6 0xa41fe83f51639053e080821a81c70ccc1af408580c201641954035969e2cac1a685bb091e02141928c0b059628141d489ff05620cac02c80ad0162268c4ca8067010615942b0857b0ad2025401a82f513ea0a2c1ae8021137a055c0a780e2810b2d3c59585bb010926ae0628b24817b02f406c42138886084a042c0850a9f28141d589f8810b123c0ea8193010a076c0b98a210756285a042c05b00ae02bc055854f149e26844d58313062a019c04280948a9f0d341d583a9133a269c5238067010215942b0857b0ad2025417a8a3b05160d7400f89c10bae03644dd414f891e0c941658c0b13be00e40a783a913fe0ac41958059015a02c44d18995074e019c01280831406159416b855d13e60a742a74c0b81660cac604c06103b5301e216843b034530162308c0389c614a2169c2d305ba10f2600c2bd05cd032e06584cc82cb05940aa400181a60004040456b817e0362042c56b01092ff6037808c97db019c04a80830ad7158c2b54bd181a62f440724be780da02a40514b4382da0522109cac30a3102260b7814680ef11fc18c82b9060e1154044843d03860c0410984ad02ee0aa45f3841716862ff403b8bed04292ffe1a285b10bdd2ff629b824e80ef11fc18c845505720c041838213095a05dc044843d00ee2b1c0218ba90b960d8c0948131097a085423f831908aa084c256817717eb2fd410d4be98b8a14225a1c04305722ea4111821517d2139429b8b4304b92f9e23f831905720c1c22a8089087a070c03b8301042612b4154804317520a0c2038be70152028408d8a5f0302022a5fdc24110612fe626984eb0a1217d42f685c714ce0f245fbc41d15612f8e27884ef11212aae2ad85ec842711fc18c82b9060e0c040448455094605cc0558bd7087a06045f18aab0a6e0fac1094bef8176024a5a8c06b012909f61a0873e81130ae418c847f077e0ef40448177082e0aa4180408989820efc1e184bb0632115415c8ba908fe12b413e8b3d007a02ac0de809b023a0c042e58bef011109f615c8b5104fa0c1a5fac0fd040d2fce1de83c105ca0a8c138427d89820efc15c80ab037a09f4050860b00da0b921eec973128e0f744c24bf180be018410d4bdb80b22f6a5f7c455063211fc29b821517da084c2564bed8c16010c0bb82a9082e139412e81f707b12fae1998362958f03e410d4853958e214c11b8834958f090411a88c48b970cdc1b144f389e62b5c56385ca97d30ae418383bd00862ea410a821b09ca015c07c80fd17d20a045f584c509960d8a5f5cbeb098610f403b81c300f2093c08d818d019e008a5f5c43d03862d0c1274be9842a1394305828d05ca0f6400d814301152f6e02b821a842705cc15c8537060e06f45eb827d0c160b940cb806d087a02841098bd980be086a305c2a30c1509f60b9804305722ea4140827d00c603e41b184bd0996131c5ec8bdb17cf09c41724be58b8a183a5f1c43d036e093c55181d281cf04940734be18336051a5efc92903ea24fa5eec233047a1c1a5edc43d060e065c5eb4bd980860ef41e9843d099a04a41838077066d2f5e0de80ab03a52ea6019802d05c902260b980430572093c1298089042610f455e8223044e074c12e804f1751084e1e084c7051a0c1c08e8362811305cc021805500b6017c15181d304260b94551818303ce02240cd8ac5040e02fc1174b8783ce08bc5c3822a97ab03fc06e4bd381a62f462ba8578979f121421e4bcd8152023a5e5c4e303ce148c217822e9793112c1e64bc780ae076a5e2c4eb0a6106ce0a681b2914b0314077489f914a0c3c44f4bc388c2148a5e0c485177f140c14383e8977b112428c4bbb89c6148a5dcc17f034d2ede0bf81c8976b05fc21e4bb38916091c2a143cd84ca0f325d8c143040d2ebe56d843c96ab13945aa4bad8a322eae2c5853097532d0c1174ba78a0613325bec48516f92e9627283d09747113c28c4ba183ce08ba5cfc4e5173b050c1e94b9b89f605445828b119622082a213c479084d08b60c7822c97330fcc1f54b978b8a142a5cac06100ba0dfa1acc33106b12c262688b468227044c088822716112e4e02b832c9723079c1014b8f8a02150a5c6c14308ba0f625c5c05706fd2e261988344970f06241294b858c1a154428c4b838892136428c4b8183062aa25bfc07101152df614383008b7713fc241853a8b7316ec2dc855114ce2dee28c8b79883a14b25b9c5c70791174e1f9827707d10fbe1f483ef0852121c2e98b7302a92dde1f98b7586d6141a303c5b50c0d2dce09383d296e3095c1444b29872a2d1c1878b290c0d2dbe0b5815496db08840bc843c8a431164270852096d717942838b698b8217b2135c45b04d60f425a9c45916a52d9e03a80a096cb15442f740ed81f203b25b1c10106f92d86080837e96bf134c1fb850896bb05dc20c4b5b8392072c0c3815896b306241144b5787ee2b462258ad096ab050c1004b5389c20f425a8c2b906012d3e2458af6969b0fdc52b4b4b87922d261a285b50b912d1e1ca8b45889a14622f0c30f0bc1029e05680a69657122457b4b298aa60eca540c393150110560ba8414964f1354591c3730a0d2b4613283c8955f0dc42834aa182ea106254bc0ab014d109e0bd8426860710cc1814a5d93c20f7451f460b84ae0a32300c4890a7517e61b785068be700945944079807a)) (q (ReplayFast.packedGroup 6 0xef41e18c0c983f1d141fb8742983b03e426084c706c5306e1de83bf18331ee41fb87b0813302641834b4b889609945a54b35877a0f04138462189f62c140a88b348c3f187c3108062982f0b5c155826e979700bc5e54c15877a0efc609c7b30f820fd43dd4c1181fa03724d4c0b113510696080806302e605bc0d24c0f81620c9a4bac10d12e930360b7814892eb0424562493192ea260c1a9893097d310dc263838c979702fc0378ac4978f10dc2638384977f0ad45374bbd8a8a2bea5cfc4e10a512e762348b6f89d62ac2171c4e505c52cee12b827096470b0c1834a8582d205621f7c0af011508a626284bf07a2095c1f741ed83da06341144a2387e22dbc1f449e387b205c41e8499d88c606a22b8c4d30ae11cb605780b305c9048e01f803d02451cae0878af50e451ca61ae822e85d70bac3984723821e08c41aec43b15090bae1ae873513c60bac39484f513420dc438f870187be1b965cb860e86bb0d74397847d0dca076412484c515c615145118732879309941e442eb85d61c744ce823f0e650bae3988b3b0e6a278c4ce873306ba1cbc4d084eb0e5a1544584872308aa1c041f9858716761cd44f1872d0aa213ac4ce87330a5a107417547018e5a154439389a107260b845de844f0e562e7c380472d89d626842f7860d0a5a2c0c23a872d0e4a2f0439383f316452cee1ae872f0a0211f459d499d86ba1cbc4ce873516fb15144d3499d8a562672537c0fb06fd18762298bba8bcb0edc2f2435d86ba1cd430e82490dc9187630e84c309960d7439a8543086a29bc1184b738a322d942834b6b938a12425a7c277061a0c0259dc1d90dc92c9623583b707f62daa58ec0f901e52bfe2e085fc8c3b18745378af3871a2a4e21d822e8c3b186c30e8af314df043c37242258a02122453682250a852976143850306bd28c615b82f694431824087843b04610ff6200850686bb0d741fe8730942f117c1cc852887fb11a44f1852d0c1a15441fe87330c1e1714295848f0a962a3c395840109d6268428449e3873e278c394499d8e3e1cd44f1899d146228841298215021e2f2a4f1c3a10e4a29bc372499d8e621cd427b854b13c6183c2e2899d142d296e15e8216947f043c53b4a3b85860c02511c229030609043804a179342142a4f1cab115ae14c423284750e5a0e7c392872913c612845df49e395ae14c4396839f0e520b0c5be49e183d6030410349dd8a1227162e285dc9383111c24949a788fa2bda2e4cbe515610f261e482cf0b4e17224d2c1e10ab5268639884d50e4d267e1f98492933b0dcc3934801898a08021bbc3770c211fee0f38a830402172e07e80d88b87050c22e81a28b33170c2ed458797d2183a2c0c401079614ec284457188020f2229dc5c30bdd100e5b985f487fb110c17543778bbe124a1aec4f70e3d0c2655f852c8607040c11042eb85c21c9a171c45d17390b861c984db0a3103a600e801701d2172a064c0f10192031c26642d5857212342b042a18b3215c2077c0fb06ba03ba0ddc2eb085a0b8a0dbc2e105aa10f20adc1ed031a08ba005c1770026002c0808afe82a713941ec413986060c22092c4830a8500d61d88a54805300a4030805f02b6086c510402982b600d40148a4f076229541be8101144100a60ad898d006a16ec2478a050a7602cc55082cb0656296c24482b90a822a4c4f1812500ba05b41be89dd14aa0eb41508a5905b200a421e8193036e0752014c163007226342478029035a17cc4ce89a0824b076c2b081dc805300e4014812507fa054c2c385810ab2100c09c415b806a16ec247815b073a0c4c0dd805f00c21fec4238813043620441fd8a170566288a0ddc15b05da00d42dd848f051e06ec19580b3015a27d417a89a28377056c189848f13f228ec17a89a7015627840ed8173142d056e01a848f02b60b2c18a81bb0ff60ddc4fc83a9148e16141be43778a760dda3fdc05b00c2076c4fc83a9056227fa0ddc15b062a00d442387fb00be03cc40082b105660a940dd8999875227fa0ddc48b0a82211c2dd81bb0752295c4e28a3f14ba267a400c3a91002291a3fdc15b062a0b2c01a848f06ee14ec1d48375148d14ee059832c86ef27e41d4832d06ee27fa0adc035091e056c1d583a9074e2694245853b0a8213043fd89c106fa015c0808b1d00ae06dc4cc8a16938327fc52380af036e26623fdc48b0a7613042a088470b7620044ff8a47037606dc16982b3054a1fec52e8a569003211c02f80f309160ac415389f9147627044f08355061220024d2c9a5164a016c03082b103b627e2592c37d00ba015c0ed8b1d940627e44d4c2db065926964ff8a47131226724cfc3551021267605781d503b6302c0cb806109122666169832c82b7056c58e458580ba2f1a0adc15b006a0eac1d48585134a2fb44ce8999133d26964d389a913330ac45b14585934a2fb44cc415b891e02ac4f081db02e62664055848f13c2076c030803507560ea40ad858493c3122c0de85408b0b0cac523837d0202285a0adc025015616ec24784890a8206f40ad81d503b6064c030805d02be05d40b6808706fa276c2b289e114ae04942c280390272100c2ae4b1d806a0ea41ba89fe93bf058c2f949bb85520a3a427c4891675211e245824b0a81210e1ce8a548af715ec1b98371108515ee423836d109d15862318bb487fb) (ReplayFast.packedGroup 6 0x2c961fb8b04963305fc22b843c95c3115c1618ae093bb27742494af1803206041ee4ab5954a2ab65f28b9c954b13c428449478886251a0d2c42b03491c062758700953713e4592425d80860972486c4db12192a1e2218492820b02ec08240e980a203a24abc48312ad14be234852e8e470e6439140e782c2039a31bc4ed16bd0f3e0b883ce815302a431b4571888215c214dc42b0535179623885e493bf05b45f049a98a2a2ad2390c2eb0e410ffe03683fe93170a8c59d4985855a2cd2092c4ff0249260e2728b8c92fb0a8c5b84127824e2ab24b2c0311549256e246809f0399255e27f8a2292a7101c2a54947970a14ba48cc1eb123125160e78bb884d71034135493b89722ef249ac8f107d124ce15a837e925305cc58c41fd81fa07f2493c0b1011d0f3e15783ce83fb07f40604925828a2e940a343e582d60f9420b492388ae12b22b4c0af0ad1247e21a843b0615247605882db17f9246e2148435034501f603e807b087924660f4802282cb049c0b2491788fe0ae422a843c9227297c29ec111004506e6245824b0a7902ae0f481eb15b501e622a82b9167a06e40558078921b0e5c5c44909856e0b3a479c3730726072e28584b5068907160e5843503891c8e15e845f15e20e122bfc459173d15a6037808a8ab3132c39143a382fa2a1a144ca670745033613688f104b20c02039c28900e60a32065c0cd0195020e03380828333066421e42d385a60232035c06b0ad104160348025006e15642bf8104885f0a9417d8288835723cc06941a1834210bc0d548f383e608521e7c3cf082d09c6157827091e3095c151826c91df01a404148ed8a020bf2452c29504f5191603380948c7701b4054808c8c6f2f9c12289828bd30ac41be43f980de17a20fdc0bf07f1030606080d883ef07ec0fb84cc8003158c00045f385662a6a2bbc177082d01ce24283ea80e301c4039843c8ad30bc404a456782362d9a202c0fb11490ffe054808a85ff0ac419642fd8912150a0e0c2fd05fe10f20dcc1b9038210f21fcc0ff01b107f60fe8c108293138c270814887bb068c0d480af01190b7e4c283a913150a6e21c829a853b24ec0fa891e853706a41b281a684fb0a744b7829b12f9039e0fa80e68337128c20840a1815201b405040d587f210e423080d5033606a40b681a68337118421c80d500ba016402583c1077a12ec294840504e20f742b2843100de2ff45e58ac505b603141bf819b02da07462568c28833710e426084c7077e0f040d181d104fa0d8c14640d588c212ec29480d50336011c16f839917f90b7e024801108c212ec21c84c9077a0f0c0d481f90291066e1de84610976035421c84c9078606940cd8057015e0ffa0cdc46101aa069420283dd08721594031819b08c203540d283bd09760f7421c852309920f0c0d48149040603fc16f4565806200b40d4440587ba035423084bb087213241de83c3009a017c03083f9034a066c1ffc1a9029215ac10142df92be256c60a84a70762255a0cdc4c90976066c10083ff12be24ec0fa82de87ff2f2c48f41a5887213241de83c30976069c0d18bcb03490fe62648439045e0f7406a84610976148c1fc895f182a15140e7824f12a50fe606a894887bb035423084bb0a460ef41df8411094625221b2c3bd07862d0a1a9c0ff06fd07e606c8202834b080c0a440bd81ee02f20abc24b0a85035606a83bf077a05dc5ec841681ab035423084bb0a4614a40d284310992055c0fc84ad02e6066c14f42df877a0efc60f8748853f2fd410a429d853e0a744b441f98872129c16d81a3181a07e40f980b117fa247449a80270162023403680b901a615cc2bb85750ad20d4c4898b5105220bb4607415788c212ec29181a502ae129c4a842cd81fa15aa0abc97d0756262a06ac4610976148c21c81a5077e0f0c0c981a9034e05bc60681f9094e073c0f9815701aa086c08089a905be0a7c1d8896b128e243401c8163059a17ca06ac3c308c210e40d4816f077e12ec29181a5034e073c0ab8c0d03e6129c0fc8437077a0f040c9836505962fcc1388291055a03544d483dd07620dcc48489450c8a277a1eec3bf07ba251c486863b13bd0d961de83c104e503564d48c27004e03542bb857506a70ef41df83530f6618dc3d783ff0abd0d4e1a987bb0c8a0fe42af435387ee101431d804485bf245c49289691212251414e803902c615740228565000315d400041a588c212ec2948439034a159c0d181a902e60b7c07e821a85bf13241de83c10976081c479821d020203e413e82df04dd09f626084c706ca0ef413e892312522464490892712360d4c1e388ed11e20fec477427d897613241038c1512de26145ef827c922f009c01589208acf30340fc81f302de064c614819b182a24a44878965158e24cc05b80d30aee159c0408067122e02ac0de81da985330544a8497b83f230320d2c461097614a40d2897a983b05cc10d49a992fa0ec44c241a5808610e41df83c1054a0a344d481a9034e00c40b780b3034a3074031498380da02924bdc97b075630544c5497b982a25f24bcc98312f20ea44bd498387620eac4c14c27924e0ec44924c2582020a9c1bf4c1b8afa039247acc15131d23ce02f8061043923b61de83bf11da23d420088f2982b0ef41df8c151836308e1fd84010f5d30861de83bf02ee105c02f821c981b))) (q (q (ReplayFast.packedGroup 6 0x310e2308bba92670dc41d94287850e24ca539c3a114e5217e14383688ab711dc2ad47d582fe071a3e7c63b038d156e23a885e84ff09fc1f444b7876a099425b43a388ee0e8a1ddc7cf17821f520f2c3bb03ca156a5c4c4d517112fce22f83990a4d2e9e2468bb481eb0b0c5f98600818f031c07a40eb81d60dfa1a3c4d5068d174e2218518890f0a0412f43ed88a2101c1f64285890e174c49981e9159a0a1454445d386662e9a181c30307190fb662183ec85ef0adc24885d305ed025e02c809716b50f4622984e107a103e61998c8114d9030e199838d01f2030a499c50306660da41af83e901d624ca590c9a916422c1207cc2bd073503c607c80f0990b11a44a345c382fe170a641c2bd0732298a5abc4d516ad29d653a82209903140c1438a5d13560da2510c10f15ea288261ec3fb02752fde27585d495070c645414b89866230f21c5c2bd07320e2a48dc07d0229072604f848d0ff610ec0e443cd88960f34568813507e6246c2554b77971e10cc5314b43967a0e6a570cbf70a312a56134825e8bf32e145c4838486af2f045bb8a5c85930d8c6128368824f13bc1b783310b3617141ab85d30bf102a6570818315da12040e7812705922d0c0d380a90bd6071c0588a95041212bc4a98922981f05fc6164251872e2d120dcc50103720942206c45d02fe12040e784af0956069c2068c0e824f073c09342c788760b1c1648565004531ae28084cc84a331ac1288af6867f00cc017833e98ff0aac1804b018a7e2c042a14a93821e2a4c3044c4186660d8c08c8c41042d31f64938b2298f700c40178206960311f42a643d188f60f421e9c4611592128c1e949358a4a2c0429443d1880e24d41e84c7986ea287a63bc10f0aad31d623f8319095931ce23b8ab098e317f45338b9c953f120454f4aed89022bb258cc481163131be156837e98db01e459c4c3380fa30ca601c39908be300a635c5010a7d302602d8c0884630924087823085cf0c641734c69880e12b2633c50103b12bae23e831915d52ffe26a8bff1895319618c82b905c9318e5b28c4a812702dc0494c6184d2260a62fc6eb18bb092c17e4c5b836e069a4d2cc4b134a17b262cc24716b1269627889a4955714540f184f11556312a62bc48307d1258e28a81e309e2312c4b18aaa976b118406a8bb498ab0ab413a4c538a02055a5a4c39106e613542b884011692171c25a85f50a0d31462368494989f00cc01883d88e53091c3944c4d8a020d7a5a4c4d504ca2d242b842ff85fe0ac45c541578916055a58fc4d50b661714287850b07e612d458f83d0989713c4285434786620d1a624c3970f0d30f61b785f902a730f41a240d18286054c0688bb084a712041294c47880e0b8a622c23f0e99310e47883d098832b3461fc43709992b360f48acc987b0fcc13083d09877094c5c04c398082010c1f84b0f88ce2c3a1f0c46707f613b41f04c3788ba0f52107c363029a037c1074bd3872e1d92412cae705d50d26120882481272f4c049402b804e00ac1a441b3890613fc0d983ea986b0b0c1c44c3381960452618c2c30ff516d616482c71232008c09e820084d7139413544b7868a16d425b45f989aa17e25dbc4d5176d30be23589c0985b1234161843c8ae309942b840d184c203441a445f989de17e25ccc05d08352da622084010921270618884908b3311ac200844104ca0c442b885990921104e2098c1c838b08cc3a6412782fe07145b48127034516fe23685890bbe16fc5cc89c0985708cc3a54b99829a2e625a8c1e916a126d624184ff07d50d1e1b7834693631094110433f867e26c44da4b5183022d42614c42d087606a212dc25b17f9309e018802d0341307e26a8265173e14ec2b84c11846a1c625fec98305c60abc1364bb189ca2ec25fac5dd17c317142874a9d88aa2a72567c503165d26ce02e805703a5044e5ec813d159e044a1a1c17303a50cfe4da833f068628324d8c9b1067a26ca5d0c18317412bbe2358aee95d305445744b0f87f6124a21ac35d17c108c6118843508762c3a5f9c4c307192f8657a822e8b0311042c04bdf80e202325ecc3dd00de06a2139c441080215c42cc8492811f02bc047425984b209ca554c46d09250516554814504d92ee61228728976f13bc1b7850a961701841bd4a3d898a132c2a184330719286613c8a3c83770c340dd45c18b821762507c05b161526d650c89b50682283a0e2c1a70c7607125b4c1a70c762eda58ec03f007a048220cc2a90831278e05981dc8833278c20c83d0828b2aa403082af028a0f4a574c4ed08ce0fec1f08b690a112aa61ec89e302892a0e22a847f05722cf418083ff13160b923fdc48d15d1155e0c4824504610b9e15c8455167a0ffc17341f98aae176205fc2350e1902260f381f9017e2a0c044820283f3079c3fd814700ba05bc0fc459182fa078c0a881af841606bc2c48590900312e4400472983122aa207bc10f0e5103ce58e80f301ee080a4e2c4d9150e27145cf4a8788022a1a5d2c2bd08aa044a443c4eb09ee221a5cfc40115492b3626581eb15992a1e2368a86971b0e1c1c4833b17130b240114b8586720b1c1c24b71857a2af25b3c03100a600bc028821b03fd0a7e14f820096bf008c021895696a304f40994b4388ae060c0d14b3b88022cd62c38b9c86ef11a42208b9d08020dda588c1511622) (ReplayFast.packedGroup 6 0xfb443741b582ce04b40da815487db2f044394381870213321eec63707ee100a1a5c4550a9212aa054c0a9069608fc3e5434b8152311443540a98e9a127416584d5042a0dcc1c88c8d0bea17bc2f685c70b6216341a580a90e5e1eda054c7090eee152c22984f1077a138411e871b07ba02a439a816507da2cc40a887be8e5f099464085f6869732342fa85a50b8e0dcc5478a1f06ea0e441a587b6893b1c8c3c343dd830603542298ac907ba06a424e80708e4b0a0c2824719863211fc57e470b890205fc0e787cf034d1c2614280050f4518be124872a81d30124074462d88a22eba2fbc4df1791094626d82508bd7115463245e789be2b422c9c4d30b0d161602c832c8ae7016420d428b88960a2a2adc2b1064d14ee27f8c568a070ffc3058c64884b0c6418044238b6617145c4415382a62e0a210c459189d0f36200824e8517099414543b9880e0f521dbc057064d0d4e1fb8b570a762c9a1a5c26508962d5c14587bf0f2a03e624280f882a70fdc0a9430380b62e2a164c09f15150a2e187890881a3119c1fd80d0849f11ac1898490841b114c24080d5180a073c0bf8c5a838b0fcc0d2c5c5164d054e5b28b2681c32e0c57f8b2480571164270837309aa16cc2e2802a81bf09841f98b5281a32dac593402b82a62c9a002c4d509e2078c28a80050056034464685ef0bda08dc11a85930b1a083406f8c2b0e3203843d583310bce0ed41db87b5188e1ef2070c4570c9211f40f185010666030c164836306d2040c15389a904420dfc399817900ba015c0e781a7034a01bc2f540d1800a00ac046c54508a600de49d852280570a1401b81e309e232342f6858d041a17dc2a985ef0b6208d4119837309aa0a140e2871b09c6301450b838f0f0e00ac3ca830f07660e74032834b04c209944c187b680cb02dc5e8402b846a0a1438d8c8d0bde164c1b984d5043e0b0c5d3824f0e6a26a40818a6d06ea03843d64005800a00ac2a6823700521f0a015c065000b001464685f5046608d42ef802b151e2fcc1458c430e161c2438a85990e2100ae1428233046a00ac0f184f1191a17b42c6820d01be17d42ef85ef06e6001426a808d0732147428d80d081c30cc44b140d184660a2c19285930a2a03441ba80e10662179c4c083ab12ed03863c587a703ca1df2068c3330a020d8c1b482c900860a9c1bf835300a20344070428b8e8e1cec39e81e5888a2bba070c20309922b34081838316d9034629c848b0b0a2792046c285000a323411982350056078c27885ed0b1a082c0a6820d01be17bc28a857f06e61354391808d06ea034419885e7076a25fc1c8877e81a30344602874081a320fc426884b0b3220e2046cb85066614045bb836306d214e4153828b06fe2e641f5406988d60c4c5b4402b8a9600aa002c4d509e2078c28a80050a9a0dcc64685ef046e01a45958375130e179c198802911f101a60028065850a00de11b87ca800b0a141b9823504660014547802b16560dd42dd802908221ee45a687b080571c6c621874c800b078c2788c8d0bde164c181838f046617b42c6820d006e16c41b984d50a2a0e64068834d06620d1c07083750bce079401580d3084a0ee44ac857304422f6c002806500d2023448540d18a96078c2788c8d0bde164c11a83030586122428e838f046616c426a83cd077a10f40bc822102060e34536832f09961d04068870e879b32342f78593046a078c27885ed0b1a082c0a68233060614742a58489079a0e6410680df08421e9460f877c88430b0c2448a6d066603e4280810308220b241108179087a103660a895e879b0b0c38a86410c7e1d1c06a8ba716a210f439781851352040c52f43038b26135428a82c3070a0e2419781031362179a143c50310bd071e0e781c6850b254c2788ab10842108c0f183cd09aa0a141618c8d06e617bc5558593065e0c0a142c3cd0466135414389530b6e13c455884750842108c6398ad703c632341b9839f0bde2aac2c9832f0442040c1c684370c5a1e34377862f0e4a1cf4142878a879b0f34278828712a62ac42db846518e62b5c20680f9073e1e5a206c2c310c22e9c11a8844879b254c2788ab108ea1e22142c4e305090a1e11b89a109aa254c2788ab108ea10842118b9d0a56078c2a48c8d06e617d42f78aab0b8e164c1978221046a040c1c6842d05860af42ad88dd118e21040e7840d079a236a07cc28701f126864d08acf846e30424d0c23712a613c45588c7315ae2e7423a88e511ce218c46c8457181d254e30785c5191a08d43868b9f08c22b3c26784d309aa148c5db852b0a961e6430885cf0a560b8c1f9895309461e6c2e18b0513412b3e30785c5191a2b3a5ddc2c3174d2b3e30785c5154a0fcc5db82e3173e11845dd858f03c613c4105814d0a56152c55283f318960dc43cc87970c6e2b3c3cd4bb784661cfa5cfc2371822183c2e2858f03c613c4105814d191e1ed43d084d3173e18dc5db8aa50f861ef43d583f3159d323e615860f0b8a0b8c1f98aa509aa1e82137c25704dd323626a83731895322e27888e31913135453848078742201a182c47f0609321e18a8445092931a6234849094630c3c5184baf88f631a2570c5ef0bda15445338ae0842311fc5d74037807200dc1084c0f877e303a292c4e30a4932060fa834a95e304f457843fd89a60ff21f6c47b07d9)) (q (ReplayFast.packedGroup 6 0x61c25e837309c6045c43588448a63213408784e311310fb653b838d057a231a1c3c4bd070e087c087838d057a14c21c3c18708de222c30185c5099e11bc42681870a6a13ac11b885f07262c9c0a983f307d90bae29a884d030e13ac23784cf070e094430285fd0b8e299c5ab85e718e60fcc17585fb046e0fb22fdc4eb10bd0bae25f8c7705d50fb61f6876e870f0e1c27184bf0bf61ad435b80f7115117ee1658818870f0b2c27184bd102e213414283868ae323e446e828712010ff627583fc8a6b0e7c10745318ef212f453b810f0ec90a1e5e08a5d177e0a1a0d2c4eb0a620fdc56b81a50c1d14c61cf881086bf213423783f709d6133c25e84b906bd13ce1b7826504a2181c48643fd955a0ff2139c44909d611a420084f304e62e0a279c46915850d5e2b885fb04a10b6620089c0830f213410784eb08de12fc25e83a1073e14c40c382d909e6235c11b8a9311450b663ff87d1101231cc53d860d071e1cba0c3c46f0a621124107839f0742213427584cf030e1ffc4048a7b071e2b8456c83571015061e298820f074212fc63b8187046e228a0c3c531041e0e7c426846f09c612f425d88170586218453c8a7718620b241c782d900862e0c61685fd030e299c5b38403173a2382298c20f0742138c42684bd101e236453b810f0fb913ce53c838f170617f45338c730e4d0d7e2798ad704ee183c1af85c516e90cf623f8300841f083c29a88c10f99083e42684cf041e197c1b98700841f21342758531041e0cf4426852b08de138c25d84b910720fcc1fb88e508f62cbc1a581b5153920e630785c5109a138c2678838867b213427284e3099e210419e88e6822f0af410b810d0212115427284e3097a12ec25c81170632245c23f8b2315060da45d4803d11290e1e2718882841f0e1c107865f89c6222429ac84d06e62134267846589d60f763728530870f11bc11b838707ba2e0c5e9876887bb083c1c3884d046e13ac27184bd0bfa299c296881708ea21ba1c3c84d08ca13ac5d5810f08de12f41c38b82841f21341ee846f041e0a142328769021e14d45d082410cbd14d608785350c6f17f453383de8a6b2e0c1c78b6714c10f76107884d050a1194275846f09c6133c25f84b911662f1459d860f11ce1714552863707e62394597814d18ee043c4318ba10a6a2122107c8bd109a0a14275846f09c6133c25e84b9118222843808bc50896099460f83dd06d60dbc3078bf911861dbc45c858f07e6083c59748c188ca12fc25e810f15e522f6426846509d611bc26784bd089222f40878bad070f0e3c1c348bd850a13ac2678bd317591e161c88784913322a41428882912f044c5c0480d85020c023fcc45702251f76459828511111f4e2758bf717ca0ff23e6c2370ed10eee1dd87d288cb225c42684eb08de138c26784bb08ca1c0459d83df06e62034307860d101e1fb42e285510c6e2c24120880b0ff21f3423d8b7088cb226423285c5109a13ac26787dc88cb11bc2248897109a13ac25d86030c1e2c2417082410a5a1fe43f687cd08ca2dc244cc4e30fd1225e42684e3050a08dc3f447dd94e21f7244ac2811625218604f8860909b213412088950e2e2e8408786fa912b213411b87729117112417048818306115c5ec8ba090d729dc40b811b1679219e25c8bb2822f29dc08b8861967a205a426c4e30f8d20ee533853290371534300478b8f162d1240cc4e3097a205e1cd8a788fc30a0c511446f89ca1ecc272846f0f31161e5cb860288df161c23784eb0fc10d5e26784bd06ad1dfe1548171083503b6076877e8f5f110c170453f857a0e32237c587046e11bc272876c88df1ebc23784e30b7614fc2a64113844e044a3d7c4e50f6d11be23784e50f6e13943d784ed0b0e1f86267837307262b8428547b985020da23bfc0bd03fd11be2c3823709c611bc2a6847d09ca12e43b681d90de914fe1b98587072611f427284cf097614fc1288ba310761dfc38882bd154514fe26784b90c06171462581d90fc111be25c846f09ca133c40b853f0fc22ba457d88188a7f12e42728587102e133c29f8afb1036110c3dc4817912a205c002853f0edd212e3b680050eb111be2c3846f046e1c82237c84b08de2132422c375145920ee22a8457107511be267858707260dcc42284ed09ca1edc23788610dca14b2430c3a1073e161c27284e3099e218442f88971102222c53d809f1685217e1c9885e90c30e4c3f0885f95c23232426c4e5097e2254002876f18ee205a425c587046e1c842728587046e12fc62c876c908b13b422183fb16e5206e45e8005112d146622183e115fe14622c3c4e509c6206c27284e3108a23fc47e88e309722c041248586908b139427188fd09d621144338c730c1e17146458898908b1394271881b09ca138c47e88e3113200145dc88c08a7f092429f458791320014460427388821004139433d89d6161c5fb4273892609cc2ee833d0b8a0ff2420c8e711d61004471483f8b8a20e655288888f9f1c9c4e287548f7b12f425c83850866150a3dcc3fb09da119c4ee47b586ea29523d8c24d11d91e3624483008f172b04628450989ae142239ac2c305911cce187839d165917fe1cf84f50ba90ece1898443076617fc28c472f8aa22e0a2f7c4eb0a5916c60c38c2c8b1b162c639449d8bbe1252201c09f05862a241408a8a87db) (q (ReplayFast.packedGroup 6 0x1c243bb45e5877a0f0460b45e1877e0f0c54245d193120ea44c64587856a161a2d4c431085612ac25789610a6b05dc29a458782ea0c6a2b8c3bd07861022043c563010d1556029804f03a5152602d8059063510260b6814684ff102413f453585660c6a157c2b11635033615780cc8a6317842d485e486fb0124026837c87cf0b0c1f344f989120ae418544f388fe010c01e82b914c9139623a85ee89c7120c27f8c3885931fec1dd82c889bf11fc51d44b789a213ac59a44b5970a2a245c6447989ee2cc21a9c4ed06a510d621a86f888df00fc0218368886b1dc423784790dba043c36d843488f31dc4087839f074211e435886af086911e60878a77099629b436486cb01ed11c628b854c88df11bc37c82490ee111be37c87710463043c51e8230859b11e40a882cd0ba2155455b442588c214a21fec54b149d0a2e1c8828a87e3137c1c884b687db0bb41ce830f064a290a1f3c48906150f8e1d0880487770a9414642cd89f20b321b1c54d108d0d7e61f838c86370efc1de841685b305c40a342cd88e20f8a143cba103ce2ec41668b54849b0c6c04c420f818631ea0fec0c3040207f410341b592ca0fc43bf83ea81db030c0f38c7b0775030e42682d9018611bc267828706de13bc2c3888a81870b64426846f050e0e1c076836307ce11bc42682d9050e222c30285df150e1f9425c81b509c62c040d6824d08fa180c2e284cf0976030c1138a9d06be083a1b1c4b901da138c1b1874f046e0a1a1b3c54d0b750a1e14384e305b22134002876086bb0ae4212428781da138c25c828706ba0d8e1248b0086bb138c3ba424d88fa09345c7428789c61bf20dac84d050e06d41fe82d8850f06d423782d906ce03b41ae86850d0e11f442684bb02a60904446882906c62e845b8828686cf11bc0da82d9109a0e1c11b887286bb1e9c237884d05b206d41f3846d0802133c1c98212836b138c1ae854d09c6213416c83ed01da0dcc1ba81b513de092440a41b589c622441f3884d08de0d7407682d9191a17d42e78b2511ee0fb425f84b909462cbc40a81b506cd0d76271884d17c60f9c23784cf06ba23e425c8afb01d90d76220840106b90ff61c3846e87cf0f9c11b83fd08de0f9c16c884d1116180c2e2837301da213426784b91896215c5d9887287fb11bc1f382d9109a222c30185c501da12e41fe8c531766323411b87d887fb1c7c23782d9070e21321f3c3e705b2213427183fd10b22194434800510b603b4271847d18ce1f5a1fec2d901da213427183fd07da314c3f480ed18a6213416c84e3000a1fd21f6c3ed11210ff643380ec87db001445c43e789c6123c2a6802901d90d8e07684b908fa150a1afc88b0c0617142d9826511e50d2e2a6802885b30b6411b834a85b30b643b4435d88da27721a5c4e30f410b6627182d901da1b0435f862f0df90bae113835c85b30b6407684bb048218cc318870d0f3a115c0c1847d153a0eea16cc4b909c603b45d9884d08de100422084cf05d60b6443142eb909a12e40768bb30f9e11ba16ccaa9107e1772076c0ed07cd072e2778aae834b11ac16c418788f6288a08bc457128903b6271811701da1f2a0a9c4ed0726054a089c5e70b8e17d41b98391164e12d45a5411182520642076c84d08de03b4267837308920b845f0860281db21342378401022e03b4175834b11a60fdc48188e907e613cc47d8bc1034a237a076c46f109a0fdc08b87bf07ce03b4175834b022611bc1f98117109a0694279811117820d7a088c8ab000a2212076c2eb0696044c07684bd14ee045c0d2879481db12f4175834b02260e5c237826509ca12e41f98b2f022e21342678111021e061c4b280ed04a213cc30185b30b8a072c1b583630f59061e25c847b187212ec22b8aa3030e0b1a1f3c1170f450eee44b8ba0864f12a425580b3064d0e1e4458b6519190d2e237884d07ee045c3df884d08de100408b84b907e60d2c1f4847b0f890d2e426846f0802045c3e284e307e611ec25c8b2f057a11541f381b506950d7e45d800511250bae08b84e30f9506961cb846f0596045c4268b830b3218142e385f7026a08dc120871b0eee22043e2411382260694175823711390bae23781a50226213444586030b8a323411b886c834b044c42684e311962284002887e8227138c08984b9022e235424181d90ff9044e08b84b9034a0bac2418c39022e0bac1c7884d08de0e4c08987bc85d7312446641a5834a045c3c3428788f61fe20d2c46f109a06945c186030b8a083e6468750834b12e42418c39109a11bc09281138d46091c42e8879138a0904464883708ae044c5d04187827a220208bc187022e0bac271820f097a0694143839f1029069617584e3022e201c107418785d6045c4268187041e11bc271882106be0692175c4cf08de21340c38273022e083c275852b09c612f425d82eb070e2e0c30185fd0b8a299c63983ed0a920e7c42f8153164e0fcc1dd83fd100620742468c6c87db213423784bd030e045c1758387170618142e384cf07da2d5c2fd84f30fc60ff608b84bd0fbe0a1c3ed43ed822e138c25e88170fed0e1e1c78397070a0af416187f685d70e841074117841e0e8427184bd0a6a0bac1c383ed022e233c463828706be234208bc5350a56138c2a48531109a061c25e837308de138c1fe811711f20d7c2b84117909a) (ReplayFast.packedGroup 6 0xeec10c802d00621aac333817f13390eee11e837a8593117c016803305910dee028804f00a601545b3861e86a3299c0e5433f847a0cae5b3867285930af41cc82e885470a143364219843209f431a82a3059209bc33242a3854609940298051043600cc02a837f06e62832164c2a304ca014c028821b005a00c401989d5032a265a151c27d000e221c35e86b90d06134c142869503c619c459d86bb166608f432e42198d7e1b7c165805100a610540f1821900a201541bf839b067d09fe33984010ce9083e0e5858b1611078e0f3820e839b29cc53e84e483970e8427240f588a20f62006cb330da1002611b8c2a800f0d44151835101ea072c0f18695000e1ab435e8051009e014c02a821b00121afc2a2827d0d760cac35c841b0626100450a40098a2e08d42a68b330cb9001e0048007022a122c028804f001a014c02a824b013e049413f8a910876073213fcc530496049416441e38776193402a805118a60dec1dd827f06a2078c1b7805300a2086c1258c53009e003402a812515220a341a08681073a286a1ddc27f06a2014402a800503c6193c1a6837b06de092c1a68051009e00340298055024a2a443b7828d06821a4c1ce8a188683027c48f895a84ff0d44027800d00aa1a741e683410ca6314c125809f024a0a3427c827e876b14045f541e3876a00141dd41cb8012001c423811481eb0d440e580f5108e194207ac05100aa0dfc07a837300a2014c0f143b58d2e314c32741e38436287a07ac69d01ea122c0f18af70d99078e359804f00aa0db411a866516661f041958313148d072e1a883b503961a743468341079a122c2a681e314da1b320f1c27d0da6078c28a833109fa0db41f882350d52199415c8bb486831acc1e68051009e01541bf832b079a1f0418983410496194a1a0c02f00662894513834113710f3659982350cc9072e1a883b503962ccc2a28415079a00141208658879b090432b41cb86a20ed40e5869b000a1a2a0e5c351076a014c02a81cb0c061ebc1f4841b078a0f321f4c351076a072c30187af00a201541bf8373079a10041f444158d1e001434f43e980a2014c10d8a1c83970ed42e281cb080211c41e6c3c1000a0f2634c827d0d3d0f06344827d0d1d072e26a8b27039613c41ddc68518a619321dac3b5049619421dac69500a2014c10d83b5046e1afa1dac6bd00a601542a2827d0d761ae420d840114110d4657382998d861a44370829901510a8e34886c30dc2001435042998dc21a44107870903ce1a8213fc09f091a0cb4591427d89c21082137c17f08c215920eec2a304dd049e08381ef0aad044e089876b04fe1d9c14c877503ba29ea089c11306e21dca089c1130eee13d41cf827f0ece133c13e87710bfe183c2e287730fa6141c3b683fb0ede1214093427d8ee6044c3bb84f5073e133c13e876f0dca2c0a13ec1130eee09fc3b3847f01861ce426781270eda0ed413e8768824f044c3bb84f5073e12e427087750ed2049c301860f16f20b8213fc27f0ee50d3e0cb8b7e84ff09fc08987770742133c27586e509c909fe13f8772864f13dc3a7427f86e61da2089c0c30e7209fc089893b0ee1044e089877285b72f043b74113891e12e416d87670ed2044c3b684e11035044e1b980c30e72133c25d8441080208f4089850f0e0e1d942fa82d50bbe2aa439042db8ed2123c267837305b61db4270834a85b711042008bf5079909f6289833104f90a66061823f0e7109fe11f877484fb0dbc4d2874e83bb077413e87730ed20dcc28d84e10eda030c25c8a5707ee10043b7877108f62cbc1f482091316276c1e38a3683bb09f428f851b0ee61da4270876d099e12e41ba81dd07ee10043b78771178211ec13f8399064d09f627083f30ee61da43b684cf03b909e622583c883bb044c1cc8764835714fc1cd40b9856602e20cdc25504f501b61de83bf00d905de14c855e800300044c28001178e17944bc4163894e15320b0c757050a1daa0a3c177154d034e218842b01a503fe39b82850e71039e3148647050a1892069c4a911e902e61de83bf094a105205ac931016a0d3c1a8892c816b25cc1aa892e81070b6c1cd408181fe17a2037c76f116e09e4453406d89421042022c2db124d00064b6800112422fa40fd808280730efc1e083ba804f130426384c9097607ec1af400192aa252c01c80450aea0ef41e18001120e00b403789df127a07d406980b5016e2b1401f892a8003009c022856300022454033806d0101020e1d4896a80db064c0b980b303ba129c4b84039926e02e402285750355009e4a58001122a01b44838067008a17844a1803902c625a42b180270b2224f404181610aba15b4187809480db0f0c1de89df127a17844a180450b0615d40fa80e703260fbc03789370172034a000c0450aea00f4000893d028e00b40368ac5016a07d406941478bc2250c0228583000224f40cd8906800305cc02283bd078630340a389df03e6064c0008906833706540734163852209f2022c5e10af2009c4a180390336058c022892b077e0f04148827d0a6a25bc14c8967051a0d342eb427d877a0efc13e419b8336252a13ec57704f9066e0b98ac682c7058c4a5819b12dd0d9626484bb04060d920cdc3bd077e066c4b845918ae2064c040416b97962fa20acc16b02b111ce27d84730b2117be3e485e78ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x1baa1ebc1e7098a2bec01487708367132c0f381eb03d2084c244862901561d3c26481df03661dc43b984d104821c1c58c84570e4210f40c28023005a180c5a28b830eca31843b6402d89e2163c2e2820b154a05340a8802c8367079c0d982410e0d06ce0f381b306f3136c3b44275830a0cfa0d9c4cb03ce07ac0f48231042618a4055874f03661c8412586ea842718a41c783d6836711b422184890426174c1f9860505c616242e785df0eda09d4628876f061a2acc0d94231898a0de439081e7098a1d3c31481e903d6132c092854307ae1dbc23e838f02a21dc411887728843314c3bb862907421d9c1f68a7687c71d7c1b9875485570aac19642cf86e2080a06fc4450bbe169416780df092109d623384fb07ea12445a7813a84db183c136839f07c6204c07c8ad7103d09b630783df0fcd001e01e8006828b007400b8190812f2d6c04b8061065904ae0f8814504da04aa0eec1dd18fe09d201ac035149d106e18a830f0f1d10560ca83c70e21102e44f83150626226a1ecc3ab0752291a095c12b07b107c600f802103e1100e16c803286670ccc63541af829a06ba115c0c3126907be0fe80c300ba05bc06081f4820f07bc083822a863f017c5c9427384e617fa169c07105a507361d081cc81330c7c04c431185660cb2157c2bb04bd09be188826e800f001c15743f1800e12d2175c00705d50fb600384028423001c10843e9800e2a221ebc0070bf10f560038a2087a7001c62043cd800e16d21e4c0070e550f060038acc8773001c5d2437b800e2d7a07bc00701ed02ae00380aa867f001c48c4337800e244a19ac00712510cae003855885ef001c4ba42c7800e2bd2151c007066d0a6e0038ada8533001c565427f800e297a011c0070045018e003806284a711f4129427d88ea13d41ce852d14fa1cca0a4c1490a4509ee16583ec84df11343c541a588820692126c4570e15027603d809c84870ae4126423b87261e12118c4d10a31075e27081d680a302b4028419b8526066a018c2c50061087619a84868433030c5c842078186081a102c0c309cd080e26b89a48113030c04440d189da0342100c4fb162103ce06180f280f311fc03c41f58186080a0f1c42d058d075e1e98bc28377134c2c0418b81862782001c0b706aa000c60d41378a961482051c7af0b1617fa04ec007031a14f202ac0c30409014e2058b36800715bc2cf8095000609ea028c2fb0145013e23585df0b560c4417b403780ea17c2019c0c3040100c60c5809d00fd001e5b38006805f0924118402d8ede0fcc4da4007805a001c027805303b600cc028802f006208744e681f5135900ce0168037000e00c401986790cd219d4221846d0cda19dc1f484f1138a09044ee86730caa0fcc61b402d8376015433d847d006e19e40168031048208dc32a829b185219bc22b8aa280ab08fc01b8007006200cc33580550daa11441dc83d50dae0fcc31083c080ab00dc0298051043a01543338457006e08cc34f81830ac901560038031032604dc2aa89cc806f001c027805303c6076c22981d700aa00da0f1c1e300aa00b40188995032a274a0f1c02d0062068402a805100a62d9c10e82430ca901560eb827d0a2e001c028804f005a00c402980550a8a2d9c20d81db043a06840f1866504de198c20089ea83c72d9c0f1823d0ced078e02981d700aa09f42a2841b000e013c0ed8b6703c608f413f41e3805a00c44e881951325075e14c81bb83c608ec003804f00a608640ed81d704fa06ec018837705460f24564833f0cc10a8e11d837703ae09f4119832a8477075c003804f00a608640ed803105461a745648665047a08ea151c2330475078e10c863e83af06ec36f81d7184e199c27581bb04321b640f1847706ee08f463986d50cf2184406185df0545075e0dd82190db2075c1bb86d483af013c10c800700a6075c0dd86d9006200cc22e83d907aa133c1f98ab50d1d0a8e0188033189e0f5c21f899e848700bc01889d703ea26da10cc21906f508ee5b38676843308f40dd821908a608ec12185650306189a121c1e316ce195433284eb18e6183c2e28a6906e6197211dcb6704660a8c33b42198cce115c2b28b67030619e4119869e83c7001c30d41bb800e186c311823b0376133c26d84d904321ae20ddc23b03c6110c234802d00662b7c3088c850bbe0e3c0dd84948477078c318823b0cfe1a346388250847708ec0f18469128e0e5c315423b89a2136c35e41e387e20f3420a81e30ce2090c32e41e3882a078c11d82370cb108ee11d8626882b2d9c11b84570aca060c11f866e87e30f3435d43e989a2137433b43b988a20ee21e6c3cd0c450ee6018803307710f3627b84db10be190a1ddc15108f10b262ea82738b16174a137c66704fa198210cc0310066116c1ec400d88d2124a003c2190482086400382c904de195c002865903c608fc32a40078592001c10c85170a56014401980531666151c13983bb08c61174353800d04ca086c50843bb82fe1592139c17f0aca0b24003821904de118c22e82730592001c10c86a504a217f4533852f0d110b261378219000e00c4019865d16661aec25b83f3080230dc35c400d801a1982137c21904de0904332426f84321af4016803102fe09bc128899d0d5109be59987c1000e17f4533852f0d19086610c83bb079a09bc32d82c9079b) (ReplayFast.packedGroup 6 0x46408d8307076a153464182fe81b7037406d8bd501d106de057834f036d0b1e2a68a4a82470b0c51f847f02460b1c26382eb087911361cc847a87c30e741898932849f0fec2e98ac1049d08b62718489058610f40c2818104fe08b41f44341813e2c5a163c03d0086113212cc3fb096503de08782c701ed07761f4827e829b09640ee413b88ce0fec1f0813b029a09dc1a044b3973612cc57444d98bd6182c1ae43c9848a048e08781230791013e222804e892b115459e850306b90976282825c875b0b4422d43a5892a0e941d641df800209840ef445d899215c41034433906a0dc4418422391620dc445640cf82b6088c0c780cf004510b6216843309590eb61d68a00885f014400d842e85430b0c150845c87830f040fa44cf8802164a262c37306da1ea225ac4b50f3d12de1b984b586e21e5a045c0b10116249a1d6c3ad13f9125650083a913f5106e13a841a890f125424344b188be30020b0c1610f51129627a84f70ead126602d8572892f0fec3b7449587520e9c514449382220644098803284fb09f43c843b1887a01c408843af875e0ec2246c39106e60732243ca2b075a28ba23dc54b0a4d11e64248235116511c6238847887630ec41d483ab14810ebe1d383ae876f0c8c190806280bf017c1db43b194920ec4528447994a60ea452c4471874e11c21d7c3ad075e290a238c3ad14a9116e24d845a88bb115c56e43d5848a0f520ddc3ff18f9029e0dd80a7095d106e20d878088b7127c21e444d88fe0c2a17bc43705ee085a09cc03d008604e2225c2d1095d110622a8c7485030a041ae43178b5a0c5a21fc2b114dd06f60de8a8a88431e543c88767050a1d4a20ec2b90f19106652d839a87db1bec37f86eb050a1ba2160c3ed14d9026623f8098849f110c127417d858205f215dc2bb15290d7623f835c843b0b0410e43d381860f4a1f1c76907261dd21efc3930de10f6638b8707050a1c12073c0e70c950c263b282330e7502865f380a10c760ffc15c8ba685bb2aec55f800c83ff1b9c11986ea815707fc05581f481170b7404542e98612125214cc441088e1c42099c2e9087604cc14c43d78c02130c53c43d182e62cfa1e6c6fb0de21ba400286ea87972b3c38382410ee90afe0968154811701c404541bb837a2a5a03fc2bf00fd041e0f6810703750bc60fa81ff0992066202ac1e900a90aae0808b0b029d0a860c0827e853710ac21c81a8832f065c0ce843c84db123c1364275891e106c189877884db308c609419f8a1a12c42874199833e0662042c08513c5068600081a1120a254420a893884d31224183813905820a32118c12509162d6a01ac3d9006908b614189568243092c09042218932107424b420b890601f41bd4177807605da0f1c0ad0555077e215843705c901ae178806b0542066a0b3c16702a906ee11680228367138422c841916a505465ee8739046a1c0a001c2f50005038e07181510f3905f6244880c82a300b4071817d000a1f02071c17d005a06ec6218c0508c207a40f581e7099213140ef854503661c2407384f70f3e038c3c8847f053608445da81850e62008c639820b02a21eec141818681c70e3c23a83a115ca184430983990b56154c3c1873314e628c43d4836b04ee038a0bec02d0376310c602875d0a8a06cc1cc87510ebe13ac312838f005a07a40f584cb0992077c1f181e3039a2c643a9871f14ee05f4639810314e907e60028788837700b40dd875d0f8200143ce41bb837612fc2298522837700b40a1854503f200b43848178828708d438a40ab828600b40fc802d01560a140a18179846a1c5a0a1c0ab02f2310c09ac52b0a9502ae0bc8135037618943ae822102861d643af84d3080211041e585a10bba01a455487530e3e02ac5d34221837600b40fcc2350e0907de28a817d03f106ee01681bb0f9208d438b8143005a08d438b8c050f6609a401682350e2e07dc32381df046216541108103078107e623681f918a107de32384c50992132c0fb802d03d612fc0be873109160f345da426987321e0a118c5c7026a09a20ddc179005a001427881350f3a08d438681bb02861e620bcc02d097e114c291854502f206ce3b187090f9105e625f84530a520e3c09a802d03d207ac0f384cb099213140ef80e703661d7c1cc87510eaa0f8c0e68753042229dc0bc8103044216542cb85c70c2a17dc56b875907a21d6a0d9c4bf08a614a41cc84bf08a6148c2a2802d0e1206cc2d081350f0608c438b81430f6609a62fb879e846308d401641b389ee079c073802d03d2183c2db8c73073e0e84136873107821ea41f68790805b079c3a78773005a1dd4134877108a607a426584bf0a4615143bb81b30462183a134c1e70e9e1dcc26282690eca13c43b48c8d062a11142fa85ed0bbe299c0f28c5115761d9c3908c5f0eed09a60f3802d0eea12fc50b42318b8a084e6468768805b132c0f381e90e9e00b43bb81b30c1a154430785c503d6084c118420b8c1e163c105423184822e0c383876d05c60fcc3b984d1154906ce27b8c7307be1c841cf86eb08421daa016c1e7046206cc3b3843f04961c84016877108860c4c62885db0aa21ebc3b4402d846210fc125872103ce132c0f581e907ae084c29c874f0c5213240ef877309a200b412086030e0e2d1c5c184570eca1db414c8983087a09a413a443f83ce)) (q (ReplayFast.packedGroup 6 0x26004805080c711f40b5406188ae000414e40518eea08fc11b87388077314416f403180e200c2012c1d50005001e22981a08007153c03089c7000e27fc0018025135626f2012c025000e27fc03089c703f626bc05d89950006281401d834d06aa0e744fa8bed02ed00ee05b80e500ca15e411e8086804b001c4ff8061138e07ec4d782b10176265401280030596019c4d1803d00ea02b40288a0513ea01ac4de80b706aa03942be803b0122018a033c0bb132a01844e3800713fe000c03389bd080a031407d80ef140a0d344fa82f50c8a15b42ce819b077d019e05d899500ce0b2c00389ff00c2271c0fd89af016e04041a680e50afa15bc04a82ed0606156a080c2b116c627b205dc3ad00c2271c48e854e80c3040c00389ff000604144f6810100d626f405d837506fe31bc612834d056227cc4fa806101ca27e412a8be70afa0bb42cf88a4820b265400389ff00d626f44f6815f0522053c082415f800e2d844ff414f82be053c4f64177885e268a001c00302ed001e1d48a048007153c00189a3077a001c048c10113d9000e04889c7000626f408c89f08007281404889c702ee07ec4d789ed02020dfc14882a7000627d20bbc9991409024603581030122047a035ca0507560ea44fc843f13fd018615882ad054e01aa01dc03b02be016403081770abe281c14b8293052a27fc4f989f918aa103c19643bf98de27ca1deca0507522e544ff43ad875a280a1d1c7390e9a0e8c39b43b188ae00021d6c3a7140900d61ba80348317114c0c5420984121f521d2c455057211fc59c8071032e0fba1c6c4a703a902be1fd83f5117d021605781b701090c2e152853a860300fc5a041e38616078c1804381907a08dc417437d8a962a3a1b2c4cf1739057616f847702b90d7e3dd875b000a1e6a16fc2df0e610d3e25287ad09de1f220dac42908b206d4103428d824a23b4146433589a22dca14fc0c3053d0cce4d9840908290c6e11f873685ef1dc43b9874f04b21dba16dc3f307f60b6a166c7bb0ebe1dcc3c882cd0f5107e63a981f90ecd0b7e3938721000a1c7a16cc7a90eae1e5c002876a801f003c3d542d584b21bea169c2370fe5003e11b876a8003000400742b580020b4a150c0010759029600080a4836f00040db40af800202ba058c001016108b6000822c853b0004150429b800216c20cbc001032d022e000808a850b000422d425380022be2108c0010635082e000891a83fb00045ef41ef800230ca064c00101910666000819883db000410541df80020cca0e8c00103dd06f600081fc834f00041c041a1800208420cec00115a5062e0008aec82e7000454f407d800201f20b7c00105a905ae0008a9c82cf00045b841638002245a03cc00100f101c600080708197000406540c1800203020a5c001031504ae0008560820f000455e40fd800210f2079c001099903b62218c68817302e43cf40e18ea20a143c140db89d613dc3af40d583da041a069c4571702094c07640c797e22d7205ac4ed016902e63aa82850ed102d62338c3c81671b9c11f86fc811f17145528754810b0674047405382ce014a041c36b0749011606380f280730e642584027897e04aa000c437098e0e1400082f7008600fc26084c7077a0efc237837d016a1b3c36286c707ee0b7a000c0450002130421884370992009c04180d50ae202e40b984a70066036c01c81d50a9602140de85428107009c02281630171009e01385d080db01842c2404580da035405c8045010602ca05cc979004f009c0004083800201b405c834f01fa020a05ccc211291020e0008437098e0e32036c08300da02ce00083b1077a0682036c083082201b414d408382d6000604180e10172000406a857108ba02cc14e83bd077e1d0c3a287490e060fdc19a40b381aa11740b983d112f1000604180e10002058c14d40018172034c2e880b306ca0002070c083077a0f0c4ef84c9040e03842b48439099208bc0a840e181060ef41e189df01721324103838f01aa085414e80e08173161c05c8978810710e41de842b03be020c0d3814b0341020e0ef840d086210ac0e8814b01aa020c0b741d183be10c421c842b034601140e841df881a01b415a81df05b20e6a15ac40d00da0ef41df835f02e2105c15a897886bf152426084c70872132425d83f906bd1036208844a82e710ac25d817281c30ef41df874b0e921d0c3a2873701c210340e7871c82e703540b98522866b24fc0ca890e816702cc158833482df12b42a6414b89920ef41e1816f0295112e218842b095623d216cc0d505b22522208c3bf077a16a4208438d8ad60e3216cc4c9077a0f0c16c8207184105be0b781f4882b307401944038dfa08dc37543b58e6e00143a4429b83be0e6a000c29b00020ef44c78911082a25020b9c173094e278a0b7c00104c210ac1e1816f12490ec64bd8948869f13241de83c301aa100a041c08301aa011218dc19907610bfe1b9822285ef0134025831a849f134412742d388fa1154225843c80ab044402a8190801f00640078017030a0842160c36d111d042e1df82c3179d041e083810b0045057627585c90a1501ae4fc89f5134627cc03589c680a70554029815c815f02bc0db8bde8163114c24d80b105a50a8e17b85b10581070601182a30f7102960528191038103a60c082a281bb12244768a6d0586) (ReplayFast.packedGroup 6 0xee2010c46905d1004e194852c802300a401386490092011c021801300960134312801108c200fc0108a8f1786310c0a4852713da18e425c86470c3e01440f082df03b608040c3863c804300440138649008200f4010854501ce060c02a8481038d015631280270c92008432385450c9613dc16f8adf0c1e1714644863280431894320864700420b7c12c863d09c6152a010c0290042039c122861680a305fc0d181a9037e021201fc0490096086a008c6190092011c025804d002208f430f40118096012401386490436004406c80aa80532c7430b40278c2e00f401f811f046e043c31440218c2e00f401f8120803f312c16940098016092c1a0400180021514014400186ba13cc24482b90016024422b8001003e00241ae84f300160ae42448107012201ac0b784570002066401080270c16095c2808066804f002c22b800102de122415c809106ba00240cc8021032e110415489830aee105c01982f100ba07ac06c402189fe0a0c0a5837a8013002c15c8489020e002200fc5eb04ae077200dc4071369002e244801b0486007c5758b3d08aa058c1ae809b005e0294098800b004e0542005c01b003e2bac59e809b0912090c1ae845500a200bc052802106862fc4005844080a3007c00d80298b7602ea005c28d001601da013c1110065007e028801b8036009c014808d03aa007c02a81250492050c3e088b506e210d44f482ab13f90156015801b004e00a404680550492016411a877080b3208c419847310a1015600d8027005202340ea801f0f82015415589e480ab1e9c1b889ee8053007c00d8c5d108e13fc2a28029161a01ea00fc01b1656151406e401b805600bc00d8853046e001423c401b8b9a007c017802b003600bc5fd401f805e1dd200ac3710029006e1a68853048208dc2688381086600566318b46800f005400d801f0042064400340298496027c118806d0391009e24780870912009c591802706ea0ebc01481250136123c03885bb0492092c27184ff0912147428d815100aa132c0de811102150156079809503d21f82013c48f0052019404b80ad091e01c40328029012e2f6c02d831f024a092412584ff00b2126427080c9023e031422c848900fa138427f81a70216009c0608054818b123c03880650052025c02c857f0931020e04189fb074e27f202cc48f00ca00a404b8059024a092c12484ff09120fac0b28155025e0a7c0a84097865a0c44185402980ca123c24480290496027c03d8b0d012d01ee04f824b0392283c1344029858600a458a848f00ca00a41eb8375075e0c7c29b824902a20e141c4856b099607d40e8821a80530b0c244802b0052076416f848f00f6123c17b823504b21c4a03dc17905ed00a6247807100f6147401440b58c16078a03dc48901fa130c03281bb091e07540178a77021a04441ba80290a6e26444e789ef032a15ea032c48f00a31c8c038402b80560394247807100a22eec03282351059019602882350056314c1258c5d09fe03942478071177613a404f882b00ca111414c882709f2182c0d940518ebe03940158c5d09fe00bc39a8c310ede09dc18680b48057039403d805100e200a406e87510eaa0b7c3ab875f088a0c541c884ef06622d2462887590056177203dc05100e2300c03d40558432015203dc07b018a014410a80e506ea1d543ad87570ebe0fec1b789e7143a302455040e580a21d7203dc05100e2117c116805100e2049412480e50912117c15c80fd032201ec53f40e580a201c427f848908be0ae407e8243004200740968181025204c41f583990afe0e64271845f04e22dfc09940c580a2320c03840b587f602d42e0822080cf025419f81bd00ce044205dcb3d0572122438c854116722cac0ba8bd7032e1362028c08d00a21d8205bc25b1305014628b8051005e02dc28b8071049600bc04f8b17046e0d2205bc23710a90146028802f046e21c2028c0b711da14040388051018a112401782e10c0616cc05d84a106322f04072836b06e60c0407440bb816e23b42808071091205f405d40e990ee08e41e98748817702ec1618139067a0c1c1ad809b012a0c6a05dc2c3060e046c20c83ae816f01c40d68051078a0314102802f09120dd405d80b7024a03a41e2848f05da0b0c19e830701de262c08d811d0756270c4e58a3517de098c13283170af903be1e2833d060e262c08d811d146627244df826517de15e42b188ef133603bc22a8457179903be10889d9078e291425189f681d313fc250849f165e14ec14182f905f60a1409682bf00ba032408f80cb03d902de028844900e20b8430185b3017602dc18c80e4816f06b402883c5089201c417086030b6602ec1ba802f091204e41d780e5057213640b1835d08aa084424a81b7016e248c17e82a90aee200400440e58726136c40b832f068a099443e815310f5031659585bb00e20dd405d839314a60e6c1d284d881770dcc1604051805e08dc43a807108a200bc33e84890586014407e8349016f01840c0811b16860fc2028c2c300e2122417e812511da2c5425c84c3102e136424a8051033203d2038c48900e20d2c3e1834b005e08dc45a88af086a0db42a687b480d70ae4035409581860cfc079409188c6060407e4087891201c606e8af680d7118c07e406788c603f40c280e880cb04ec55c85dd161d014630582d70839))) (q (q (ReplayFast.packedGroup 6 0x15c235805100b21f24010879f00ce1ecc145883b0b45019e3cf8391056e11ac06f861101b6175202cc48f06fa015c02c8799091a1eda02ccb4900d21e8c1a885d880af1e4402b879509d6009c30785c519121e2202bc01b005e07e2028c2cb04e900fe2fe8a67004f2e7402b402187421e42006c241001a014422384f5073e0084189830d003600fc16f8059048a30c4087802704ea0e2c3c94059803630c411a8766807f064c247852b007d014602587a8807f06b42a58066801b0034025848f0a5600fc1ed82410f8e0df4136403f807e00341f9804b0f222f043dd403f8096064c234848f0a2600fc16f81d500a2184402bc52f0ebd01460bd84470b12177c0d88b0705de0bcc4a78426807f006c01f804b046a1dca006c447001a1764533852f0ebe012e22384eb05ba1004028823500ae2a3c3b6805107f610041f98193047a015c033804b0035015e2478134809709140938bb916b2012c3a1874508b208a2028c193091e14ac2a38067000601442098a0b048a006a028c1930795003e00782870f4a14ac3d4834f06c9003e007876b08d201442ef82350e1e321c60283990ef9013e3a0804f0c2208fc3d585df08d214ac247823d190e1c3c3be846108990146308804f8a5e1d5a00fc21d0e49002600f80090ee9007e00f854500ae10d418a877300a2013c00f854500ae10d4222824b024a1dbc23383fb092217742e282ff033d015e027801f0a8a0024165805908160c9402b84ff02ae1fcc03682ff148501b6027837480af15143b7806d00ae22dc453806f0a6228e41f980af12fa2d4a036c76f00da22d41fd8a13018e2932036c37106ea290a02cc0591776002a02cc01f0a8a1fc41618ba700b1013e00f848b18a61404027806b94da29ec28d851d03dd013e02782cb003e15142058c53086a1fcc3ec87eb0fda323415b846b0b320e442fa80df0fdd013e00f85450a02314c24587f10fe61f643f5804f09e217d464487ec80af1f042a288c48013002462987f31612180c2e28c530fe61f6464687ec8013002445b8b090c0617142688873191a088c62540098a2e015c3b380090035015e0358772803f211c00f80570fe9007e00f88470fe5007e42384d100da0dc458486030b8a007c3ec406b89a20dc4035406d83721daa027c4450bbe013c24b8c2e80d70e745944067891e0092032c4c5096901860c282c501f90176280898317fa02dc478826706d203ac6264009801201c202dc7c90f8a0d5c3db404d847e1cfa00dc6e900a21bf400d86ff00b618dc026405b80b61bdc02886fd009a17f4533801b0dfe0174377847516de1bea02ec01b0dfe03e41cf86f280b7014437e804d0bfa299c00d8ad70dfd014600d86ff00a21bbc1d08ae50c1e171437d84eb19121bc2028c6fb00361bfc02b82df08ee0174299860f0b8a014437384eb0a1229ac1f986f31782016a02ec01b0dfe0e7c37980f900b7006c37f86f700ae0b7c02886e715ae183c2c783bb0dd1015e1e6801b00ae1b8c02d8a8f0a962a3c0c484810316073c08b81d70162028409f842d0c5a05643ea405b80ae1b8c02886f500b61be4240818b039e045c60380a10411016e00d86ff06ee1bea02bc051047a1b9a028c0510dc6310c23080c300ba0184106817f022e073c240824d016207f42e1892300b6015c5ed83e5018202aa030c0510dc6006c61d83ec80bb030c00d86ff0df211a4374852f0c22177c6438a170dd9014600d86ff18061bb402886f908d2321c2ec8a670a5e1ba2028c01b0dfe114c02880c3046a14a437586fb170e0e0c378818b06e60572028c6fb09aa1bc2026c51707be09045c186e30dea01341438402809b145c059401b80a21bf412080b308061b8c0f3828718b21ba437a82df00361be44e286fa8037006c026405180a21be42a2805d0a021bec379837106ea287c30e821480bb01445de86f880a31bc437d83730df6135402c80510dde0c4c23580610dee120c02e86ed07222d2415b86f501be17d462586e880c31bec18984d515360344379844519061bb202ec39902ce30140ff40598dc6016411a86ea80b3016437d821f047a1b9c061802d0e522a6416f86e904b21bda02cc0590df6132c25e81df0de60dd425b86f1091e01443778313073a290c60589fc80b3130c5d983cc80ab0dd41d7405388be082c53f40518dd20f34412848908da0b5437b84ff0df632342fa85df0b7e321c371819d0dd900460088060809b0044069404b80220352024c0110781011e00882a2808b00440e0404380220772020c01101ed00fe00883d4807b00441f8402980220fa2013c0110655008e008827e8037006c23e854300220bac0b5401b88fa05ac008801b0a020dd40118537170213fc2618545031a0ebc24a81ab013a0224135828f0575008e00d84ff0a02130c18c8321051e008c00882d705a20a8412f818f031a0cda011c4c300c610ec1c2401b8036079c06181df15c6004423e8b3908aa12ac25782b30646079c62c80c3049201140538027153226ec0148023028e15dc15d8471056a089c067402380220acc0f3845503ea00cc0b883cf076e105c4c182af01ae0504011808b00fa063c03f4029855602040fa402789862bea00dc01103ce316423e8455004e056c5d0822f00a626cc199843b183a006c019816d03a60edc39683cf0951009e0088ae308fa) (ReplayFast.packedGroup 6 0x44006852b0006013c00780068007003400e80110a56000c641832504ea00641d083fc803b004c008800d0a56000c00e83a10f4e320c192841b07f9007600880030f1d0066008800d0a56000c010877880270044006852b0a960e7c1a6837500ca2952008c011001a087c2958013003207cc00e801f09d61c240b0839f178a183c2d9859b06b2024c1a3838f0455007e00e800d0026004410f8003003e0e643c1827d02c1007e006852b0456006200ec79f0026019400c801d180a007c386401d803a00341c78399039a1dea00fc235002100760018788803300e400840138022000c009823300cd004e0088003001a14ac10f8421001a0044641852b04560e3c0708019043e123c1d08475061e2b9430880e30172036c2d285ab091a004c1458a3106d61ecc13b8361017a2ec200cc21f046a0f62008c077001a000c03f87670eca1dcc2468768801b003403b85ee801b003400d802f000600445f988470b760c9402f82df16fa17a416682d900ca210c0fc4011801a000c2a2872306490036006801b005e000c008807d003200ec1b9805b018600743c780e30f02077c16c837504f500760178059007d006600e87c080230e646418054801b15145be8034800f1e9c00687ac8007006c01b802700b6030c1cc80071886148c229802518622c340014007804e00dc02d80c300460b0c28e854b091e11fc07180fd0022001c6188735008e00c418e825c800f0104013805b028a001c00c81290926172c10340078082051400382c3004e016c0358029042e047c078804880230b0c01b851d0046152c23f802700b6123c071809901860e645788011006600a40d3814d003e0142019c98305c617cc0664023806e0e6401382c300ae122400d805b011a002c017802b08c22e9c0308033009a008c05a810313060b7c03482f716420d7a01bc01b14f6009c161805b14f230d401e8b850a4a130c01b845308fe026414d80fd06ea04b41d7831d094201cc48f8567090d00de01b8a7b0a960dd4238403794f6009c1eb8a79162a0dd425e8053006e0ebc1238425071a020a029c05b180a002a01bca790676130c26584bd07ae151453d837505860e2424481150416014c1d7807508c20c7c1f380c1054a05440da8036804f006c013803b0f8200ec229812304661dca013c2c30036009c5d383c917b9009e02e801b05be010401382330eed009e23680270c22177c64382330eca01fe0898a1680bb00ec119801b005e1dca01dc01b00fe00bc11981f300760b641ba837101021d9c1ce805c810307cc00d803b05b20dc4119807f06ea00ac10a895912ba080c19887688077020411981f300361dc403f84d718a60b7c236803b0ece00ac16d82f703c213c44ee8ad5083e06ba01dc2ed190600ea040c08503e601fc1b88080810b01fc2a289a700ee0b62040c545134e085463c407f80ee135c2f3807f05b212dc1cf82330e021d3a03fc5e709d6006c64182330ed21d94644848d0bda1d9c533802718e61dc416f8453008d015e02b8a7b1656146c0ef403b80760c2203ec79d00761dea006c00d0e1d00e628b82330071007601d8782802f007400b80cb004500fe3a8803f0f0500ce0f48b51027a00cc0b4829e80f7082c113838301f900c624282c305361cd4018828300850086010878e809302f402440778082006a02bc22500ad01be301860f16f501b62d785b314ce180c5bd406b813e026c0c8406984da30643e0405b8e9200e402d874d09d601a43a08371073e2f1426886e480d3006c02d874d00ce1d24161860901fd00e63a5805b0e92019c161803907321cfc39d806914da03e4081874506a61d0c22c801b0c12011c1d182de80d31d2402d874d0e7e1d041cf837309aa119201cc067058601a43a3847f00b61d3453d8741073e1d241b8873f06ea29441c8873b063200e4173406980b61d340338a7b0e820e7c3a48371091e1f4c09b874280cf1cf402d874d0e92072c30785c50e6e323439f405b80b61cfa02ec2151435016e1da805d0e71015e59584890a021514043806a807304ac16f84eb007231cc0cb860f038a248a028c33904bd0136116800a806301f4018404b891e0d2a01fc0050ec900ee01d8059007e015c02884450f96009c235849d0c2100fe02b805100b600fc02580270c2218342ef8551034a03b412883f30f320b8c026404b804e18342a8825100961c3201fc05b007e1e7a02dc0590f4601643e4848f00ae014422282cb00b6312412886050b4a242413082410e361d8c4c180a8807f00fc128405d805e006a02cc03b05960e6c02c803b0f8e00ec02b805d003600bc3e6405d872e136c247826f00360d8c16f405980a2015c01d8059059601743d08799170a09043868bfd0099017601d80510596123c02e8325058d0176165823a80b301642cc83950f41016620084d3056e09e43d08b831582069201dc05700a2008401d805909a610045a48069011e177202cc0590f32006c017884a80b30adc23584e108b215fc1c780df0b7a0f8402c837303ca2c7c2ee405985961e5c00d80410ed22edc02e80be8077008402b82b708d6014422282cb091e0c9401d87b30afe0e3c06f85bd003600bc3cf87730e661ea462982df046607dc4a6874900ba075201dc03b0b4a0a2c3cf403b8b7a1e7c222873305161ea42d3801b0a02178c0ab803a8043)) (q (ReplayFast.packedGroup 4 0x1dc400e824f0edd003600682d906e200442888769003e0dd419889810e9e0e1c1678bff0eda016c120826113061c1a006c2bd002213440058777022614040ef8a6314b6005c016838f0ed20dcc1d9877108fa11540318b8f00f6001e0988006801700443b4801f09b60c9c00682d9073e09cc198836d0b7201b4540806f0ee20d14186859b04c22a3413b800f0eca115415e800b05ca1c1c1ff8ba3060a17f41448766801f1da400682d9073e0c9c00884db003e01bc2cd8a8d04ee16e4540830d04e61dc439984df0ecd00363b980110ed2136c00f800d0ece083c0e587650c1a002c2a88ba30e0d00363b4801109b6007c07c8a7b0ede00340058707089e2b62005c773002213ac3b4801f001e0dcc3b884430146002c19a82d905b61d9a007c4eb00221da40b982df001e1db42c6888a801f13ac008876902e60b7c00f84630226003c3b3816307620604009860f18e5004e15e85c508462c9c16c83f308820a040218078801f0dcc27584d107420f72002c011001e0014009400b89d61da426d83a107260b22001c5010006002c1d8825314da23b40c0810902320112001c00300e10086001804a803f000c1f1401d80060d9a00cc0030f8d004e00187608023000c3ba400f80061e82006c0030735001e10b860903e200a2001c01d0026) (q (ReplayFast.packedGroup 2 0x1c0058777002200ac00080150ec9000e0058777000e0b64001800b0eee001c00787710f6223b400487650632058c0e1884e801f002c0108776801b0de400840078ee6004400387651612180c2e282130e9d001e3b3800b0eee044c15e800d073a006c16c801f03be00b4007800700c5003e00587770022) (ReplayFast.packedGroup 0 0x1dc00080050031000611b87730036000c0078771001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18247 : (runProg 6 (evenMask 217) (s18247,get4 s18247 0) p18247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h48 h64 h78 h91 h96 h106 h109 h111 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u14 := (R u48 (R u32 (R u16 Z774 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u32 (R u30 (R u16 Z1609 16) 30) 32)
  have u28 := (R u32 (R u30 (R u16 Z1618 16) 30) 32)
  have u24 := (R u32 (R u30 (R u16 Z1620 16) 30) 32)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s18247 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5003 u15 15),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1336 u94 94),(R (R Z7682 u24 24) u111 111),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2677,Z3875⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R Z5458 u91 91),(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,Z1802,(R u117 Z2836 117),(R Z4326 u91 91)⟩,⟨⟨(R u68 Z592 68),Z5864,(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z2024 u111 111),(R u121 Z3037 121),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R u117 Z1056 117),(R Z6677 u111 111),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u109 Z2328 109),Z3488,(R (R Z4845 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5049 u15 15),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1473 u31 31),(R (R (R Z7731 u28 28) u64 64) u111 111),(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u53 Z2726 53),(R (R Z3988 u14 14) u78 78)⟩,⟨⟨Z328,Z5530,Z328,Z328⟩,(R u4 Z1838 4),Z2902,Z4418⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z6138,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,Z2068,(R Z3205 u125 125),(R (R Z4770 u14 14) u78 78)⟩,⟨⟨(R Z1123 u94 94),(R (R Z6882 u64 64) u111 111),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u48 Z2409 48),Z3651,(R (R (R Z4866 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5146,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z7833,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R u53 Z2754 53),(R (R Z4036 u14 14) u78 78)⟩,⟨⟨(R u65 Z421 65),Z5575,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u117 Z1909 117),(R u121 Z2936 121),(R Z4584 u106 106)⟩,⟨⟨Z899,(R Z6398 u64 64),Z899,Z899⟩,Z2151,(R (R Z3261 u111 111) u125 125),(R (R Z4790 u14 14) u78 78)⟩,⟨⟨Z1165,(R Z7282 u64 64),Z1165,Z1165⟩,(R u121 (R u117 Z2550 117) 121),Z3763,(R (R (R Z4898 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5272 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1712,(R u117 Z2788 117),Z4166⟩,⟨⟨Z509,(R Z5757 u106 106),Z509,Z509⟩,Z1970,(R u121 Z2977 121),(R Z4726 u124 124)⟩,⟨⟨(R u4 Z973 4),(R (R Z6530 u28 28) u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2237 u111 111),Z3372,(R (R (R Z4811 u14 14) u78 78) u91 91)⟩,⟨⟨(R u57 Z1239 57),(R Z7626 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2635,Z3830,(R (R Z4960 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5012 u15 15) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1340 u94 94),(R (R Z7703 u28 28) u31 31),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2698,Z3880⟩,⟨⟨Z264,(R (R Z5471 u91 91) u106 106),Z264,Z264⟩,Z1813,(R u117 Z2846 117),(R Z4346 u91 91)⟩,⟨⟨(R u109 Z638 109),Z6006,(R u109 Z638 109),(R u109 Z638 109)⟩,(R Z2028 u111 111),(R (R Z3074 u28 28) u64 64),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),(R Z6686 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R (R u109 Z2345 109) u111 111) u125 125),Z3540,(R (R (R Z4849 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5093 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7787 u31 31),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u117 Z2737 117),(R (R Z3996 u14 14) u78 78)⟩,⟨⟨(R u68 Z361 68),Z5540,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u68 Z1854 68),Z2906,(R Z4502 u124 124)⟩,⟨⟨(R u65 Z843 65),Z6162,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2080 u112 112),(R (R Z3209 u94 94) u125 125),(R (R Z4775 u14 14) u78 78)⟩,⟨⟨(R Z1127 u94 94),(R Z7030 u64 64),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u48 (R u16 Z2461 16) 48),Z3683,(R (R (R Z4873 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5155 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1595,(R Z7837 u111 111),Z1595,Z1595⟩,(R u53 Z2758 53),(R (R Z4044 u14 14) u78 78)⟩,⟨⟨(R u65 Z428 65),(R Z5668 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u117 (R u109 Z1917 109) 117),(R u121 Z2943 121),Z4606⟩,⟨⟨Z914,(R (R Z6450 u24 24) u28 28),Z914,Z914⟩,Z2161,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z4796 u14 14) u78 78) u124 124)⟩,⟨⟨Z1179,Z7383,Z1179,Z1179⟩,Z2581,Z3782,(R (R (R Z4902 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5308,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1744,(R u53 Z2808 53),Z4190⟩,⟨⟨Z523,(R Z5785 u106 106),Z523,Z523⟩,Z1975,Z2999,(R (R (R (R Z4736 u14 14) u15 15) u78 78) u91 91)⟩,⟨⟨(R u68 Z1004 68),Z6606,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2241 u111 111),Z3382,(R (R (R Z4816 u14 14) u78 78) u106 106)⟩,⟨⟨(R u121 Z1270 121),(R (R (R Z7640 u24 24) u28 28) u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2660,Z3840,(R (R Z4964 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5024 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1367 u31 31),(R (R Z7711 u28 28) u64 64),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R Z2713 u124 124),Z3884⟩,⟨⟨Z281,(R Z5479 u91 91),Z281,Z281⟩,Z1818,(R Z2880 u64 64),(R Z4366 u91 91)⟩,⟨⟨(R u109 Z644 109),(R Z6026 u64 64),(R u109 Z644 109),(R u109 Z644 109)⟩,Z2033,(R u57 (R u53 Z3110 53) 57),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨Z1070,(R (R Z6820 u24 24) u31 31),Z1070,Z1070⟩,(R u48 Z2359 48),Z3577,(R (R (R Z4856 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5106,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1499 u125 125),(R (R (R Z7795 u31 31) u64 64) u111 111),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u117 Z2742 117),(R (R (R Z4010 u14 14) u78 78) u106 106)⟩,⟨⟨(R u68 Z373 68),(R (R Z5548 u106 106) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1862 68),(R u57 Z2914 57),Z4540⟩,⟨⟨(R u65 Z854 65),(R Z6222 u111 111),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2086 57),(R (R Z3234 u31 31) u64 64),(R (R (R Z4781 u14 14) u78 78) u124 124)⟩,⟨⟨(R (R Z1153 u24 24) u31 31),(R Z7120 u28 28),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R u48 (R u16 Z2472 16) 48),Z3708,(R (R Z4890 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5183,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7843 u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u117 Z2780 117),(R (R Z4082 u15 15) u106 106)⟩,⟨⟨Z440,Z5700,Z440,Z440⟩,Z1952,(R u57 Z2947 57),Z4678⟩,⟨⟨Z935,(R Z6486 u24 24),Z935,Z935⟩,Z2196,Z3331,(R (R (R Z4801 u14 14) u78 78) u91 91)⟩,⟨⟨Z1221,(R Z7510 u24 24),Z1221,Z1221⟩,Z2607,Z3792,(R (R Z4927 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5421 u91 91) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,(R Z1762 u106 106),(R u53 Z2818 53),(R Z4274 u106 106)⟩,⟨⟨(R Z543 u91 91),(R Z5804 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1984,(R u57 Z3003 57),(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106)⟩,⟨⟨(R u68 Z1012 68),(R Z6626 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u48 Z2248 48),Z3390,(R (R Z4822 u14 14) u78 78)⟩,⟨⟨(R Z1282 u91 91),(R (R (R Z7659 u24 24) u31 31) u64 64),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2665,Z3860,(R Z4975 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5043 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z7723 u28 28),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R Z2717 u124 124),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z316,(R Z5497 u91 91),Z316,Z316⟩,(R u4 Z1828 4),(R (R Z2885 u24 24) u64 64),Z4398⟩,⟨⟨Z743,Z6102,Z743,Z743⟩,Z2059,(R Z3179 u64 64),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1108,(R (R Z6838 u28 28) u64 64),Z1108,Z1108⟩,(R u109 Z2382 109),Z3613,(R (R (R Z4862 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5129,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u30 Z1507 30),(R Z7820 u111 111),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u117 Z2748 117),(R (R Z4028 u14 14) u78 78)⟩,⟨⟨(R u1 Z392 1),Z5557,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u117 Z1900 117),(R u121 Z2930 121),(R Z4566 u106 106)⟩,⟨⟨Z885,(R Z6354 u24 24),Z885,Z885⟩,(R u121 (R u109 Z2126 109) 121),Z3246,(R (R Z4785 u14 14) u78 78)⟩,⟨⟨Z1158,(R Z7139 u31 31),Z1158,Z1158⟩,(R u57 (R u53 Z2524 53) 57),Z3758,(R (R Z4894 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5220 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u65 Z1692 65),(R (R Z7850 u64 64) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2784 117),Z4134⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5715 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1964,(R u57 Z2951 57),Z4714⟩,⟨⟨(R Z967 u91 91),(R Z6513 u28 28),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2212,Z3351,(R (R (R Z4807 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z1232 u96 96),Z7552,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2611,Z3826,(R (R Z4952 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5444 u91 91) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1782,(R u53 Z2822 53),Z4306⟩,⟨⟨(R u68 Z580 68),Z5812,(R u68 Z580 68),(R u68 Z580 68)⟩,Z2004,(R u57 Z3013 57),(R (R (R Z4747 u14 14) u15 15) u78 78)⟩,⟨⟨Z1023,Z6654,Z1023,Z1023⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3424,(R (R Z4838 u14 14) u78 78)⟩,⟨⟨Z1328,(R (R Z7677 u24 24) u64 64),Z1328,Z1328⟩,Z2670,Z3866,(R (R Z4992 u15 15) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5007 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1337 u94 94),(R (R Z7684 u24 24) u64 64),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2678,Z3876⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R Z5462 u91 91),(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,Z1803,(R u117 Z2843 117),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨Z599,Z5865,Z599,Z599⟩,(R Z2025 u111 111),(R u121 Z3039 121),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u117 Z1058 117),(R Z6678 u111 111),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u109 Z2330 109),Z3489,(R (R (R Z4846 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5069,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1484,(R (R Z7732 u28 28) u64 64),Z1484,Z1484⟩,(R u53 Z2729 53),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩,⟨⟨Z329,(R Z5532 u106 106),Z329,Z329⟩,(R u68 Z1848 68),Z2903,(R Z4474 u106 106)⟩,⟨⟨(R Z757 u111 111),Z6142,(R Z757 u111 111),(R Z757 u111 111)⟩,Z2072,(R (R Z3206 u94 94) u125 125),(R (R Z4772 u14 14) u78 78)⟩,⟨⟨(R Z1124 u94 94),(R (R Z6981 u24 24) u64 64),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2418,Z3671,(R (R (R Z4867 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5148 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1518 30),(R Z7834 u111 111),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u53 Z2755 53),(R (R (R Z4038 u14 14) u78 78) u124 124)⟩,⟨⟨(R u65 Z422 65),Z5582,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u117 (R u109 Z1911 109) 117),(R u121 Z2937 121),(R Z4586 u106 106)⟩,⟨⟨Z908,Z6418,Z908,Z908⟩,Z2154,(R (R Z3263 u111 111) u125 125),(R (R Z4793 u14 14) u78 78)⟩,⟨⟨Z1169,(R Z7284 u111 111),Z1169,Z1169⟩,(R u121 (R u117 Z2551 117) 121),Z3776,(R (R Z4899 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5275 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1726,(R u117 Z2789 117),Z4174⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5777 u106 106),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,Z1972,(R u121 Z2979 121),(R (R (R Z4733 u14 14) u15 15) u78 78)⟩,⟨⟨(R u4 Z980 4),(R Z6581 u31 31),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2238 u111 111),Z3373,(R (R (R Z4812 u14 14) u78 78) u91 91)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7631 u64 64) u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2639,Z3831,(R (R Z4961 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5016 u15 15) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z7704 u28 28) u31 31) u64 64),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2699,Z3881⟩,⟨⟨(R Z275 u78 78),(R Z5475 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1814,(R u117 Z2847 117),(R Z4354 u91 91)⟩,⟨⟨Z639,Z6009,Z639,Z639⟩,(R Z2029 u111 111),(R (R Z3075 u28 28) u64 64),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u117 Z1065 117),(R Z6702 u111 111),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R (R u109 Z2346 109) u125 125),Z3543,(R (R Z4850 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5097 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7788 u31 31) u111 111),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u117 Z2738 117),(R (R Z4002 u14 14) u78 78)⟩,⟨⟨(R u68 Z366 68),Z5541,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u68 Z1857 68),Z2907,Z4506⟩,⟨⟨(R u65 Z845 65),Z6202,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2081 u112 112),Z3211,(R (R Z4778 u14 14) u78 78)⟩,⟨⟨(R Z1128 u94 94),(R (R Z7035 u64 64) u111 111),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u48 (R u16 Z2463 16) 48),Z3684,(R (R Z4874 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5159,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1599,(R Z7839 u64 64),Z1599,Z1599⟩,(R u53 Z2759 53),(R (R Z4048 u14 14) u78 78)⟩,⟨⟨(R u65 Z430 65),(R Z5670 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1924,(R u121 Z2944 121),Z4608⟩,⟨⟨Z915,(R Z6462 u24 24),Z915,Z915⟩,Z2162,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨Z1180,(R Z7389 u111 111),Z1180,Z1180⟩,Z2582,Z3784,(R (R Z4903 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5417,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1750,(R u53 Z2809 53),Z4246⟩,⟨⟨Z526,(R (R Z5786 u106 106) u124 124),Z526,Z526⟩,Z1976,(R u57 Z3000 57),(R (R (R Z4737 u14 14) u15 15) u78 78)⟩,⟨⟨(R u68 Z1006 68),Z6610,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2242,Z3384,(R (R Z4817 u14 14) u78 78)⟩,⟨⟨(R u121 Z1271 121),(R (R Z7641 u24 24) u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2661,Z3854,(R Z4968 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5026 u15 15) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7720 u28 28) u111 111),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R Z2714 u124 124),Z3885⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R Z5480 u91 91),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,(R u4 Z1822 4),(R (R Z2881 u24 24) u64 64),Z4378⟩,⟨⟨(R u109 Z645 109),(R Z6054 u24 24),(R u109 Z645 109),(R u109 Z645 109)⟩,(R u48 Z2038 48),(R u57 (R u53 Z3116 53) 57),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z1076,(R Z6827 u24 24),Z1076,Z1076⟩,(R u48 Z2360 48),Z3591,(R (R Z4857 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5111,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z7803,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,(R u117 Z2744 117),(R (R (R Z4012 u14 14) u78 78) u106 106)⟩,⟨⟨(R u68 Z379 68),(R Z5549 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u68 Z1863 68),(R u57 Z2918 57),(R Z4542 u124 124)⟩,⟨⟨Z859,Z6226,Z859,Z859⟩,(R u121 (R u109 Z2121 109) 121),(R (R Z3235 u31 31) u64 64),(R (R Z4782 u14 14) u78 78)⟩,⟨⟨(R (R Z1154 u24 24) u31 31),(R Z7123 u28 28),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R (R u48 Z2475 48) u64 64),Z3710,(R (R (R Z4891 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5190 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7845 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u117 Z2781 117),(R (R Z4110 u15 15) u124 124)⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z5704,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,Z1954,(R u57 Z2948 57),(R Z4682 u124 124)⟩,⟨⟨Z940,(R (R Z6498 u28 28) u31 31),Z940,Z940⟩,Z2198,Z3337,(R (R (R Z4802 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z1229 u96 96),(R (R Z7511 u24 24) u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2608,Z3801,(R Z4928 u15 15)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5422 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,(R Z1763 u106 106),(R u53 Z2819 53),Z4290⟩,⟨⟨(R Z544 u91 91),Z5807,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1986,(R u57 Z3010 57),(R (R (R Z4742 u14 14) u15 15) u78 78)⟩,⟨⟨(R u68 Z1013 68),Z6634,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u48 Z2254 48),Z3412,(R (R (R Z4823 u14 14) u78 78) u124 124)⟩,⟨⟨Z1288,(R (R Z7666 u24 24) u64 64),Z1288,Z1288⟩,Z2666,Z3861,(R (R Z4976 u15 15) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5045 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z7724 u28 28) u111 111),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R Z2718 u124 124),(R (R Z3982 u14 14) u78 78)⟩,⟨⟨Z322,Z5521,Z322,Z322⟩,(R u4 Z1831 4),Z2893,Z4406⟩,⟨⟨Z745,Z6114,Z745,Z745⟩,Z2060,Z3196,(R (R Z4767 u14 14) u78 78)⟩,⟨⟨Z1114,Z6869,Z1114,Z1114⟩,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3620,(R (R (R Z4863 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5132,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u30 Z1509 30),(R Z7822 u64 64),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u117 Z2751 117),(R (R Z4031 u14 14) u78 78)⟩,⟨⟨(R u1 Z398 1),Z5558,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u117 Z1903 117),(R u121 Z2932 121),(R Z4574 u106 106)⟩,⟨⟨Z887,(R Z6358 u28 28),Z887,Z887⟩,(R u121 (R u109 Z2128 109) 121),(R (R Z3258 u111 111) u125 125),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨Z1160,(R Z7162 u64 64),Z1160,Z1160⟩,(R u57 (R u53 Z2525 53) 57),Z3759,(R (R (R Z4895 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5233,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u65 Z1694 65),(R (R Z7852 u64 64) u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2785 117),Z4142⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5741,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1965,(R u57 Z2952 57),Z4718⟩,⟨⟨(R Z968 u91 91),(R Z6514 u28 28),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2217,Z3352,(R (R (R Z4808 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z1233 u96 96),(R Z7560 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2613,Z3827,(R (R Z4955 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5449 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1787,(R u117 Z2833 117),Z4310⟩,⟨⟨(R u68 Z581 68),Z5813,(R u68 Z581 68),(R u68 Z581 68)⟩,Z2010,(R u57 Z3014 57),(R (R (R (R Z4748 u14 14) u15 15) u78 78) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R Z6662 u111 111),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2292 u106 106) u124 124),Z3425,(R (R (R Z4839 u14 14) u78 78) u106 106)⟩,⟨⟨Z1329,(R Z7678 u24 24),Z1329,Z1329⟩,Z2671,Z3868,(R Z4997 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5009 u15 15) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1338,(R (R (R Z7686 u24 24) u64 64) u111 111),Z1338,Z1338⟩,Z2681,Z3877⟩,⟨⟨(R Z251 u8 8),(R Z5463 u91 91),(R Z251 u8 8),(R Z251 u8 8)⟩,Z1805,(R u117 Z2844 117),(R Z4334 u91 91)⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z5982 u24 24),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,Z2026,(R (R Z3050 u91 91) u124 124),(R (R (R Z4753 u14 14) u78 78) u91 91)⟩,⟨⟨(R u117 Z1059 117),Z6682,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),Z3491,(R (R Z4847 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5088 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1485,(R Z7770 u31 31),Z1485,Z1485⟩,(R u53 Z2732 53),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩,⟨⟨Z330,Z5538,Z330,Z330⟩,(R u68 Z1851 68),Z2904,Z4490⟩,⟨⟨(R u1 Z814 1),Z6146,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2077 u112 112),(R (R Z3207 u94 94) u125 125),(R (R Z4773 u14 14) u78 78)⟩,⟨⟨Z1125,(R (R Z6991 u28 28) u64 64),Z1125,Z1125⟩,(R u48 Z2455 48),Z3675,(R (R Z4870 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R Z5152 u106 106),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1593,Z7835,Z1593,Z1593⟩,(R u53 Z2756 53),(R (R (R Z4039 u14 14) u78 78) u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z5584 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u117 Z1913 117),(R u121 Z2938 121),Z4600⟩,⟨⟨Z911,Z6426,Z911,Z911⟩,Z2157,Z3292,(R (R Z4794 u14 14) u78 78)⟩,⟨⟨Z1176,(R Z7286 u64 64),Z1176,Z1176⟩,Z2560,Z3778,(R (R Z4900 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,Z5283,Z175,Z175⟩,Z1729,Z2806,(R Z4178 u124 124)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5781 u106 106),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,Z1973,(R u121 Z2981 121),(R (R (R Z4734 u14 14) u15 15) u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z6594 u31 31),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2239,Z3375,(R (R Z4814 u14 14) u78 78)⟩,⟨⟨(R u57 Z1250 57),(R (R (R Z7634 u24 24) u28 28) u31 31),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2648,Z3833,(R (R Z4962 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5017 u15 15) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z7707 u28 28),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2704,Z3882⟩,⟨⟨(R Z276 u78 78),(R Z5476 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1815,(R u117 Z2848 117),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u109 Z640 109),Z6010,(R u109 Z640 109),(R u109 Z640 109)⟩,Z2030,(R (R Z3077 u28 28) u64 64),(R (R (R Z4758 u14 14) u78 78) u106 106)⟩,⟨⟨(R u117 Z1067 117),(R (R Z6706 u64 64) u111 111),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R (R u109 Z2347 109) u111 111) u125 125),Z3572,(R (R Z4854 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5099 u91 91) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7790 u31 31) u64 64),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u117 Z2740 117),(R (R Z4006 u14 14) u78 78)⟩,⟨⟨(R u68 Z367 68),(R Z5542 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u68 Z1859 68),Z2908,(R Z4514 u106 106)⟩,⟨⟨(R u65 Z849 65),Z6206,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2082 u112 112),(R Z3232 u64 64),(R (R Z4779 u14 14) u78 78)⟩,⟨⟨Z1129,(R (R Z7107 u24 24) u28 28),Z1129,Z1129⟩,(R u48 (R u16 Z2467 16) 48),Z3692,(R (R Z4875 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5161,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7840 u111 111),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2761 53),(R (R Z4062 u15 15) u91 91)⟩,⟨⟨(R u65 Z431 65),(R Z5671 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1937,(R (R u121 Z2945 121) u125 125),(R Z4610 u124 124)⟩,⟨⟨Z917,(R Z6469 u24 24),Z917,Z917⟩,Z2189,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z4798 u14 14) u78 78)⟩,⟨⟨Z1181,(R (R Z7501 u24 24) u28 28),Z1181,Z1181⟩,Z2585,Z3787,(R (R Z4911 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5419 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1760 u106 106),(R u53 Z2810 53),(R Z4254 u91 91)⟩,⟨⟨(R Z540 u91 91),Z5802,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1977,(R u57 Z3001 57),(R (R (R Z4739 u14 14) u15 15) u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z6618 u111 111),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u48 Z2243 48),Z3385,(R (R Z4820 u14 14) u78 78)⟩,⟨⟨(R u121 Z1279 121),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2662,Z3858,(R (R Z4969 u15 15) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5027 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z7721 u28 28),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,Z2715,Z3886⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R Z5494 u91 91),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,(R u4 Z1825 4),(R (R Z2883 u24 24) u64 64),(R Z4382 u106 106)⟩,⟨⟨(R Z646 u78 78),Z6070,(R Z646 u78 78),(R Z646 u78 78)⟩,(R u48 Z2044 48),(R u57 (R u53 Z3123 53) 57),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R u30 Z1093 30),(R (R Z6828 u24 24) u64 64),(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u48 Z2362 48),Z3594,(R (R Z4858 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5112 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z7809 u111 111),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,(R u117 Z2745 117),(R (R Z4026 u14 14) u78 78)⟩,⟨⟨Z387,Z5555,Z387,Z387⟩,(R u68 Z1864 68),(R u57 Z2921 57),Z4546⟩,⟨⟨Z864,(R Z6246 u24 24),Z864,Z864⟩,(R u121 Z2123 121),(R Z3237 u31 31),(R (R Z4783 u14 14) u78 78)⟩,⟨⟨Z1156,(R Z7124 u28 28),Z1156,Z1156⟩,(R u57 (R u53 Z2512 53) 57),Z3713,(R (R Z4892 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5208 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u1 Z1663 1),(R (R Z7847 u64 64) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2782 117),Z4126⟩,⟨⟨(R (R Z466 u12 12) u14 14),Z5707,(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,Z1959,(R u57 Z2949 57),Z4686⟩,⟨⟨(R Z964 u91 91),(R Z6502 u28 28),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2207,Z3339,(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106)⟩,⟨⟨(R Z1230 u96 96),(R Z7514 u28 28),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2609,Z3806,(R Z4932 u15 15)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5425 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1764 u106 106),(R u53 Z2820 53),Z4298⟩,⟨⟨(R Z545 u91 91),(R Z5808 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,Z1995,(R u57 Z3011 57),(R (R (R Z4745 u14 14) u15 15) u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z6642 u111 111),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3413,(R (R Z4824 u14 14) u78 78)⟩,⟨⟨(R u30 Z1305 30),(R (R Z7672 u24 24) u64 64),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2667,Z3862,(R Z4977 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5047 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7725 u28 28),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u53 Z2721 53),(R (R Z3984 u14 14) u78 78)⟩,⟨⟨Z323,(R Z5522 u106 106),Z323,Z323⟩,(R u4 Z1834 4),Z2894,(R Z4410 u124 124)⟩,⟨⟨Z748,(R Z6122 u24 24),Z748,Z748⟩,Z2062,Z3198,(R (R Z4768 u14 14) u78 78)⟩,⟨⟨Z1118,(R Z6873 u64 64),Z1118,Z1118⟩,(R u48 Z2406 48),Z3645,(R (R (R Z4864 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5136,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z7824 u111 111),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R (R u117 Z2752 117) u125 125),(R (R Z4032 u14 14) u78 78)⟩,⟨⟨(R u65 Z415 65),Z5573,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u117 (R u109 Z1905 109) 117),(R u121 Z2933 121),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨Z895,Z6370,Z895,Z895⟩,Z2147,(R Z3259 u125 125),(R (R Z4788 u14 14) u78 78)⟩,⟨⟨Z1163,(R (R Z7237 u24 24) u64 64),Z1163,Z1163⟩,(R u121 (R u117 Z2538 117) 121),Z3761,(R (R Z4896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5248 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u65 Z1700 65),(R u117 Z2786 117),(R Z4150 u106 106)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5748,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,Z1966,(R u57 Z2953 57),Z4720⟩,⟨⟨(R Z969 u91 91),(R Z6515 u28 28),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2224,Z3353,(R (R (R Z4809 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z1234 u96 96),(R (R Z7565 u64 64) u111 111),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2623,Z3828,(R (R (R Z4956 u15 15) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5451 u91 91) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1796,(R u117 Z2834 117),(R Z4316 u91 91)⟩,⟨⟨(R u68 Z586 68),(R Z5860 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,Z2016,(R u57 Z3015 57),(R (R (R Z4749 u14 14) u15 15) u78 78)⟩,⟨⟨(R u53 Z1038 53),Z6666,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2293 u112 112) u124 124),Z3427,(R (R Z4840 u14 14) u78 78)⟩,⟨⟨Z1330,(R (R Z7679 u24 24) u111 111),Z1330,Z1330⟩,Z2672,Z3873,(R Z5000 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5010 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1339 u94 94),(R (R Z7687 u24 24) u64 64),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2693,Z3878⟩,⟨⟨(R (R Z254 u8 8) u14 14),(R (R (R Z5470 u91 91) u106 106) u124 124),(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,Z1808,(R u117 Z2845 117),(R Z4336 u91 91)⟩,⟨⟨Z637,Z5998,Z637,Z637⟩,(R Z2027 u111 111),(R Z3073 u64 64),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u117 Z1062 117),(R Z6685 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3498,(R (R Z4848 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5090 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1487,(R Z7782 u31 31),Z1487,Z1487⟩,(R u53 Z2736 53),(R (R Z3994 u14 14) u78 78)⟩,⟨⟨Z332,(R Z5539 u124 124),Z332,Z332⟩,(R u68 Z1853 68),Z2905,Z4498⟩,⟨⟨(R u65 Z840 65),Z6150,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2078 u112 112),(R (R Z3208 u94 94) u125 125),(R (R (R Z4774 u14 14) u78 78) u106 106)⟩,⟨⟨(R Z1126 u94 94),(R Z7026 u64 64),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u48 (R u16 Z2458 16) 48),Z3677,(R (R Z4872 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5154 u106 106) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1594,(R Z7836 u64 64),Z1594,Z1594⟩,(R u53 Z2757 53),(R (R (R Z4040 u14 14) u78 78) u124 124)⟩,⟨⟨(R u65 Z427 65),Z5661,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u117 (R u109 Z1914 109) 117),(R u121 Z2942 121),Z4604⟩,⟨⟨Z913,Z6430,Z913,Z913⟩,Z2159,(R (R Z3312 u96 96) u124 124),(R (R Z4795 u14 14) u78 78)⟩,⟨⟨Z1178,(R (R Z7342 u24 24) u64 64),Z1178,Z1178⟩,Z2576,Z3780,(R (R (R Z4901 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5301,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1741,(R u53 Z2807 53),Z4182⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5784 u106 106),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,Z1974,(R (R Z2998 u106 106) u124 124),(R (R (R Z4735 u14 14) u15 15) u78 78)⟩,⟨⟨(R u68 Z1002 68),Z6602,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2240 u111 111),Z3376,(R (R Z4815 u14 14) u78 78)⟩,⟨⟨(R u121 Z1268 121),(R (R Z7638 u24 24) u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2658,Z3835,(R (R (R Z4963 u15 15) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5019 u15 15) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z7708 u28 28),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,Z2705,Z3883⟩,⟨⟨(R Z280 u78 78),(R (R Z5478 u91 91) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,Z1816,Z2859,(R Z4362 u91 91)⟩,⟨⟨(R u109 Z641 109),Z6022,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u48 Z2032 48),(R (R Z3078 u28 28) u64 64),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u117 Z1069 117),(R Z6710 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2348,Z3575,(R (R Z4855 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5103,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7791 u31 31) u111 111),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u117 Z2741 117),(R (R Z4008 u14 14) u78 78)⟩,⟨⟨(R u68 Z372 68),(R Z5547 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1860 68),Z2909,Z4538⟩,⟨⟨(R u65 Z851 65),Z6214,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2083,(R (R Z3233 u31 31) u64 64),(R (R Z4780 u14 14) u78 78)⟩,⟨⟨(R (R Z1151 u24 24) u31 31),(R (R Z7117 u24 24) u64 64),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,(R u48 (R u16 Z2469 16) 48),Z3707,(R (R Z4889 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5162 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z7841 u64 64) u111 111),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2762 53),(R Z4066 u15 15)⟩,⟨⟨Z436,Z5678,Z436,Z436⟩,Z1945,Z2946,(R Z4612 u124 124)⟩,⟨⟨Z922,(R (R Z6481 u24 24) u111 111),Z922,Z922⟩,Z2194,Z3317,(R (R (R Z4799 u14 14) u78 78) u91 91)⟩,⟨⟨Z1212,(R (R Z7503 u24 24) u31 31),Z1212,Z1212⟩,Z2602,Z3789,(R Z4926 u15 15)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5420 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1761,(R u53 Z2817 53),Z4258⟩,⟨⟨Z541,Z5803,Z541,Z541⟩,Z1981,(R u57 Z3002 57),(R (R (R Z4740 u14 14) u15 15) u78 78)⟩,⟨⟨(R u68 Z1010 68),Z6622,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2245,Z3386,(R (R Z4821 u14 14) u78 78)⟩,⟨⟨(R u121 Z1280 121),(R (R Z7655 u24 24) u31 31),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2663,Z3859,(R Z4973 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5042 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z7722 u28 28) u64 64),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R Z2716 u124 124),(R (R (R Z3976 u14 14) u15 15) u78 78)⟩,⟨⟨Z315,(R Z5495 u91 91),Z315,Z315⟩,(R u4 Z1827 4),(R (R Z2884 u24 24) u64 64),Z4386⟩,⟨⟨Z742,Z6094,Z742,Z742⟩,(R Z2053 u8 8),Z3158,(R (R (R Z4765 u14 14) u78 78) u124 124)⟩,⟨⟨Z1105,(R Z6831 u28 28),Z1105,Z1105⟩,Z2365,Z3596,(R (R (R Z4859 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5128 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z7811 u64 64),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,(R u117 Z2747 117),(R (R Z4027 u14 14) u78 78)⟩,⟨⟨(R u1 Z389 1),(R Z5556 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u53 Z1874 53),(R u57 Z2929 57),Z4548⟩,⟨⟨Z882,Z6262,Z882,Z882⟩,(R u121 Z2125 121),Z3244,(R (R (R Z4784 u14 14) u78 78) u91 91)⟩,⟨⟨Z1157,(R (R Z7127 u28 28) u64 64),Z1157,Z1157⟩,(R u57 (R u53 Z2518 53) 57),Z3719,(R (R Z4893 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5213 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u65 Z1689 65),(R Z7848 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2783 117),(R Z4130 u91 91)⟩,⟨⟨Z469,(R Z5708 u106 106),Z469,Z469⟩,Z1961,(R u57 Z2950 57),Z4702⟩,⟨⟨Z966,(R Z6510 u28 28),Z966,Z966⟩,Z2210,Z3341,(R (R (R Z4804 u14 14) u78 78) u91 91)⟩,⟨⟨Z1231,(R (R Z7521 u28 28) u64 64),Z1231,Z1231⟩,Z2610,Z3823,(R Z4935 u15 15)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5428 u91 91) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1765,(R u53 Z2821 53),(R Z4302 u124 124)⟩,⟨⟨(R u68 Z574 68),Z5809,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1998,(R u57 Z3012 57),(R (R (R Z4746 u14 14) u15 15) u78 78)⟩,⟨⟨(R u68 Z1016 68),Z6653,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R Z2290 u106 106) u112 112),Z3417,(R (R Z4825 u14 14) u78 78)⟩,⟨⟨Z1316,(R Z7673 u24 24),Z1316,Z1316⟩,Z2668,Z3863,(R Z4991 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5048 u15 15) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1447,(R (R Z7726 u28 28) u64 64),Z1447,Z1447⟩,(R u53 Z2725 53),(R (R Z3986 u14 14) u78 78)⟩,⟨⟨Z327,Z5528,Z327,Z327⟩,(R u4 Z1837 4),Z2899,Z4414⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z6126 u28 28),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,Z2066,Z3201,(R (R (R Z4769 u14 14) u78 78) u91 91)⟩,⟨⟨Z1121,(R Z6877 u64 64),Z1121,Z1121⟩,(R u48 Z2407 48),Z3647,(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5139,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z7826 u64 64),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,Z2753,(R (R Z4034 u14 14) u78 78)⟩,⟨⟨(R u65 Z418 65),(R Z5574 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u117 Z1907 117),(R u121 Z2934 121),(R Z4582 u106 106)⟩,⟨⟨Z897,Z6394,Z897,Z897⟩,Z2149,(R (R Z3260 u111 111) u125 125),(R (R (R Z4789 u14 14) u78 78) u106 106)⟩,⟨⟨Z1164,Z7278,Z1164,Z1164⟩,(R u121 (R u117 Z2544 117) 121),Z3762,(R (R Z4897 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5266,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1706,(R u117 Z2787 117),(R Z4152 u106 106)⟩,⟨⟨Z493,Z5749,Z493,Z493⟩,Z1968,(R u57 Z2954 57),(R Z4722 u124 124)⟩,⟨⟨Z970,(R Z6526 u28 28),Z970,Z970⟩,(R Z2236 u111 111),Z3355,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124)⟩,⟨⟨Z1235,(R (R Z7577 u24 24) u64 64),Z1235,Z1235⟩,Z2634,Z3829,(R (R Z4957 u15 15) u91 91)⟩⟩,⟨⟨⟨Z225,(R Z5452 u91 91),Z225,Z225⟩,Z1799,(R u117 Z2835 117),(R Z4322 u91 91)⟩,⟨⟨(R u68 Z587 68),Z5862,(R u68 Z587 68),(R u68 Z587 68)⟩,Z2022,(R u121 Z3036 121),(R (R (R Z4750 u14 14) u15 15) u78 78)⟩,⟨⟨(R u117 Z1053 117),Z6673,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3441,(R (R Z4843 u14 14) u78 78)⟩,⟨⟨(R Z1335 u94 94),(R (R Z7681 u24 24) u64 64),(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2675,Z3874,(R (R Z5002 u15 15) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18247 ok18247)
