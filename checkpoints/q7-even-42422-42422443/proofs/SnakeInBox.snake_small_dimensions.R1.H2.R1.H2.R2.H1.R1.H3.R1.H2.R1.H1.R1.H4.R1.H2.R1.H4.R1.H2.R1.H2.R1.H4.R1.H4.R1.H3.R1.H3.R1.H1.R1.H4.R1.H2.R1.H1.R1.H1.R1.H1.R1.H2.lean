import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 3959775267) (lf 1035953265466703900) (lf 3959775267) (lf 3959775267)) (node (lf 7047094345) (lf 124806381305878) (lf 7047094345) (lf 7047094345)) (node (lf 8707908163813707907236) (lf 7674701299961603538964) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1812045835) (lf 3359063) (lf 1812045835) (lf 1812045835)) (node (lf 1369121227842846736) (lf 8855401021365870575662) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 131405666967695) (lf 1044959920737026108) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859755) (lf 846764701211131930) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 139647037456389) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262892568) (lf 9372062984415078187066) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1761367) (lf 990895281510252556) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 1044936279357980728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636696870927) (lf 15301927012) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819243169) (lf 126458870415456) (lf 12819243169) (lf 12819243169)) (node (lf 15034196186) (lf 999902480899211278) (lf 15034196186) (lf 15034196186)) (node (lf 1007707) (lf 7674692308155511570480) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597575) (lf 3260721) (lf 1597575) (lf 1597575)) (node (lf 12684976269) (lf 12080021534) (lf 12684976269) (lf 12684976269)) (node (lf 5167996939) (lf 124805711134758) (lf 5167996939) (lf 5167996939)) (node (lf 9076843046387410583718) (lf 936833390257324054) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289668610479358230546) (lf 7600977391653600460852) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750412361) (lf 122060287008856) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211047) (lf 990888685379911706) (lf 7584211047) (lf 7584211047))) (node (node (lf 98966248267908) (lf 1105950) (lf 98966248267908) (lf 98966248267908)) (node (lf 1531963) (lf 126457528238156) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101266) (lf 990873291411587086) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9224480056518695862450) (lf 120959433703492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8338730055520019054755) (lf 17046741118) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 139654083887216) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479630) (lf 122060555796494) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 2089209) (lf 999917876880801848) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 1062952877964951692) (lf 136347495596062) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12249124497688531386380) (lf 127558583844968) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136904835899593) (lf 127554087092246) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370723245044590043142) (lf 3359083) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93091568025198314593337364) (lf 9150611980239078457396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595529) (lf 6936642381429482881036) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 990900780007997466) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877013) (lf 927853682484691020) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 14362001492) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930391) (lf 6493947546356924235790) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800679) (lf 6936723459416915230756) (lf 8523800679) (lf 8523800679))) (node (node (lf 10846892702916925472774) (lf 1144013269854748700) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 125907840344261) (lf 124809469067276) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 891800697082265620) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227913) (lf 7969930293024530235454) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253511) (lf 3391821) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 1144046255204073502) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 1022425978875985968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 120959030247446) (lf 909355) (lf 909355))) (node (node (lf 10805715087) (lf 3375481) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 113262180548666) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 891800696545394700) (lf 6107603027) (lf 6107603027)) (node (lf 16175177961) (lf 120957420437542) (lf 16175177961) (lf 16175177961))) (node (node (lf 120409073868939) (lf 1026938371845161046) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705567) (lf 119861129461846) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610379350227) (lf 122056529264654) (lf 122610379350227) (lf 122610379350227)) (node (lf 13872496543863466164280) (lf 990910676283883556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825606697) (lf 13825064988) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 124805308383252) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 7674638249566820237332) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 999913479773749318) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 155659) (lf 155659)) (node (lf 1532075) (lf 1080990361923141660) (lf 1532075) (lf 1532075)) (node (lf 14564270279) (lf 15235530774) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 7305793440084505690132) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9597722763) (lf 3178841) (lf 9597722763) (lf 9597722763)) (node (lf 16174686383) (lf 8855446057362144362542) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 1022431477776384068) (lf 122609439662223) (lf 122609439662223)) (node (lf 9224444023323630321834) (lf 936836693758705690) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 945853788618653843) (lf 1105948) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1515701) (lf 1008918473160163404) (lf 1515701) (lf 1515701)) (node (lf 12618104419557713788950) (lf 7969876222341210996748) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007251) (lf 120958896832572) (lf 2007251) (lf 2007251))) (node (node (lf 15100813457) (lf 16107044869) (lf 15100813457) (lf 15100813457)) (node (lf 1548473) (lf 126459138850916) (lf 1548473) (lf 1548473)) (node (lf 123710025195735) (lf 999903580410855438) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056379) (lf 8560136023695180660784) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 12685025421) (lf 1144016568389681182) (lf 12685025421) (lf 12685025421)) (node (lf 13893214411) (lf 138001058627640) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 1044919782924828694) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13758472331) (lf 3490145) (lf 13758472331) (lf 13758472331)) (node (lf 12148170899) (lf 8265069185507607035956) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 127558584336488) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 7010609509406131847194) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517438318590189256710) (lf 11678031918) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064422427) (lf 13825114190) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 747675606019391502) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 120959567921222) (lf 8121131061) (lf 8121131061))) (node (node (lf 10773348921001831055364) (lf 102258473943068) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14161600707) (lf 124803965173772) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769360) (lf 122055722975252) (lf 193520556769360) (lf 193520556769360)) (node (lf 2040033) (lf 990896384243122236) (lf 2040033) (lf 2040033)))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 14362001438) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1022418281489170468) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 855780690384781334) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927820697673220230) (lf 3375473) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 87970325643276) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 999913476820959258) (lf 1974385) (lf 1974385))) (node (node (lf 972878685320454292) (lf 1144026464598868044) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9224218816401005428890) (lf 1035953265466703956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117015867454570696) (lf 990876589946519566) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130775) (lf 8560081973902582349860) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745419427) (lf 112155823800348) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878448541828) (lf 124805308334094) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890896033) (lf 122056529313812) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195149) (lf 122060556189758) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3408207) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 98967723868206) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 138003474677808) (lf 44535523139655) (lf 44535523139655)) (node (lf 614443) (lf 122058944577558) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 3473785) (lf 11879456909) (lf 11879456909)) (node (lf 16577405095) (lf 9150548933142830039098) (lf 16577405095) (lf 16577405095)) (node (lf 5839151171) (lf 122056529248268) (lf 5839151171) (lf 5839151171)) (node (lf 16175145137) (lf 855780696961564720) (lf 16175145137) (lf 16175145137))) (node (node (lf 119859250946186) (lf 1117010364392734806) (lf 119859250946186) (lf 119859250946186)) (node (lf 12819325103) (lf 126458199326806) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 990883187016384526) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130777) (lf 8560081975002093977638) (lf 16712130777) (lf 16712130777))) (node (node (lf 11879653543) (lf 126450682986524) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1022418280415428628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 6936804515414115024916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 8560262142076933308496) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3227943) (lf 548883) (lf 548883)) (node (lf 11745452171) (lf 16107044892) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1022413882771505178) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777063) (lf 990910675210141716) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403045515) (lf 3342681) (lf 10403045515) (lf 10403045515)) (node (lf 1450153) (lf 9150666020136072118318) (lf 1450153) (lf 1450153)) (node (lf 8191291231262545068174) (lf 124809335324742) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315693645) (lf 1044923084815794202) (lf 7315693645) (lf 7315693645))) (node (node (lf 83417800140907063963435012) (lf 125353386082334) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515689) (lf 13690896460) (lf 1515689) (lf 1515689)) (node (lf 119311441748167) (lf 666610811652964366) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 936853186835775550) (lf 2023635) (lf 2023635))) (node (node (lf 2885984291) (lf 1144046255204073479) (lf 2885984291) (lf 2885984291)) (node (lf 12416589985) (lf 9372063007504822370404) (lf 12416589985) (lf 12416589985)) (node (lf 140202833862871) (lf 7969885230639977381902) (lf 140202833862871) (lf 140202833862871)) (node (lf 1720444884832141374) (lf 999917876343930928) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 106501) (lf 3227961) (lf 106501) (lf 106501)) (node (lf 15906349221) (lf 13690830878) (lf 15906349221) (lf 15906349221)) (node (lf 13893198019) (lf 124807724400708) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642341) (lf 103364830920726) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 25840603766799) (lf 3457381) (lf 25840603766799) (lf 25840603766799)) (node (lf 12550824099) (lf 1144013269855010868) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 6124958620587021942796) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449731119) (lf 999902481704517658) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 12080685108) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 123159127523406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769429) (lf 891790796242731022) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114405) (lf 120960239009872) (lf 16712114405) (lf 16712114405))) (node (node (lf 15369281699) (lf 245788) (lf 15369281699) (lf 15369281699)) (node (lf 55531042021443) (lf 1022413881831981068) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212121) (lf 999883789603913748) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195139) (lf 8560172059089269456956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335877) (lf 3342661) (lf 335877) (lf 335877)) (node (lf 91277957943850287122169894) (lf 15033171998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960662733) (lf 124809469263908) (lf 130306960662733) (lf 130306960662733)) (node (lf 909421) (lf 855787287454646294) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 9372062981116543303732) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609906966728) (lf 720660612170072076) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992464) (lf 1044956070164627482) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50031738724379) (lf 13825515598) (lf 50031738724379) (lf 50031738724379)) (node (lf 1423171021246464028) (lf 1080990361923141716) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 9150593986187843141784) (lf 792721504877281294) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089207) (lf 990893084097576996) (lf 2089207) (lf 2089207))) (node (node (lf 1384489) (lf 1117004865827602460) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 1022418280012775438) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101206689) (lf 7010501419716539875348) (lf 15101206689) (lf 15101206689)) (node (lf 3244303) (lf 7969930296323065118788) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384593) (lf 3260753) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 8265060175009817395246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920480632667160590) (lf 124809335210040) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056429) (lf 122059749982230) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 135252682408114) (lf 9371927876426256826426) (lf 135252682408114) (lf 135252682408114)) (node (lf 14698569923) (lf 6936768482219049484300) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 120958091526192) (lf 974965) (lf 974965))) (node (node (lf 33537051025429) (lf 14630821978) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 139652339056726) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 990888684574605326) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905641238745) (lf 999917875672842278) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416524453) (lf 14362001436) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 1130511268542185492) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 999900282278576148) (lf 130307766132933) (lf 130307766132933)) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 12685025451) (lf 17046683676) (lf 12685025451) (lf 12685025451)) (node (lf 1663051) (lf 124809334964250) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 1044957169273602068) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624369291) (lf 3473755) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 9372062977818008420398) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 124809335406672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 8560036932408750424090) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 136347495153669) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 8412697194487219961932) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 6936642382528994508814) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 1044939577892864062) (lf 2056371) (lf 2056371))) (node (node (lf 11476967587) (lf 16643981319) (lf 11476967587) (lf 11476967587)) (node (lf 855787295642878112) (lf 136354877866086) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 140202699612367) (lf 990906276760911886) (lf 140202699612367) (lf 140202699612367)) (node (lf 17114718431) (lf 8560136028093227171896) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1155205) (lf 3391803) (lf 1155205) (lf 1155205)) (node (lf 1062952877965000868) (lf 13825064990) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698504331) (lf 15235514528) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404901) (lf 114359947362326) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 43433863667727) (lf 3424615) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538930286629) (lf 8855446060660679245876) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085573325) (lf 720657313635139596) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194287) (lf 990896381961420826) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893717) (lf 12482723845) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559979) (lf 131955220676686) (lf 105016045559979) (lf 105016045559979)) (node (lf 103971162662587912732344344) (lf 122055320322062) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023543) (lf 122060287508568) (lf 2023543) (lf 2023543))) (node (node (lf 8412526037914533249156) (lf 11677319196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 1022425976460066828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 828750302298963988) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 122060556173372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335897) (lf 3260743) (lf 335897) (lf 335897)) (node (lf 97318524510351) (lf 1117019159478976542) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 1022418282294476848) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 122058407641110) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 3424627) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 8855355991966666555450) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609906933904) (lf 792721504743063564) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312604388730732592) (lf 846766900637040676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738740763) (lf 1089620) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548469) (lf 16107044948) (lf 1548469) (lf 1548469)) (node (lf 1558312547387064346) (lf 882793497424855054) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2039929) (lf 7969840206738331500580) (lf 2039929) (lf 2039929))) (node (node (lf 7046766631) (lf 1026933971449659420) (lf 7046766631) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 1022435872199081998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811075) (lf 8560027921910960783380) (lf 811075) (lf 811075)) (node (lf 3178773) (lf 8560262135479863541828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646761) (lf 3424597) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 1008901980485746734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967751) (lf 1130507972691607612) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056431) (lf 127558247841814) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (node (lf 12544308436063486623812) (lf 990893082486964236) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974931) (lf 936849888300892216) (lf 974931) (lf 974931))) (node (node (lf 1279055281468424204) (lf 15033491552) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1564861) (lf 131956025983066) (lf 1564861) (lf 1564861)) (node (lf 9224362949183415074970) (lf 999900281875922958) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16711884985) (lf 8560118009296671146032) (lf 16711884985) (lf 16711884985))) (node (node (lf 15637881001) (lf 14630469660) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 138003474448404) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 7674692292762348781588) (lf 128108474179749) (lf 128108474179749)) (lf 3522845))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 3959775243) (lf 1080989262411497500) (lf 3959775243) (lf 3959775243)) (node (lf 7047159881) (lf 124807857881110) (lf 7047159881) (lf 7047159881)) (node (lf 9003074083391570215076) (lf 7969849205141493235732) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812062219) (lf 3424599) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 9150548926545760272430) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609439695047) (lf 972881979761164350) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056395) (lf 855771900465889306) (lf 2056395) (lf 2056395))) (node (node (lf 14161191059) (lf 229381) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 139650460008506) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106587207) (lf 8560136003903971360780) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023669) (lf 855787294031331388) (lf 2023669) (lf 2023669))) (node (node (lf 34636696838159) (lf 15436128358) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 131956428636256) (lf 1564849) (lf 1564849)) (node (lf 123160135155916) (lf 7674701296663068655630) (lf 123160135155916) (lf 123160135155916)) (node (lf 1007675) (lf 7969840213335401267248) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 12685025445) (lf 1144013269854748702) (lf 12685025445) (lf 12685025445)) (node (lf 6107553867) (lf 124806382223408) (lf 6107553867) (lf 6107553867)) (node (lf 9076870067985174806694) (lf 972862187813158934) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482931) (lf 8265060178308352278580) (lf 1482931) (lf 1482931)) (node (lf 62127843434569) (lf 124809469689944) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523751535) (lf 8560081968405024210970) (lf 8523751535) (lf 8523751535))) (node (node (lf 47830836387863) (lf 139647037456414) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638710399027) (lf 131955086458956) (lf 34638710399027) (lf 34638710399027)) (node (lf 1108004270019068102) (lf 999880490666328078) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2007157) (lf 122058945331268) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 17046683655) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 139654620758136) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621446862) (lf 1044956069359321102) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 2089201) (lf 1044957171689521208) (lf 2089201) (lf 2089201)))) (node (node (node (lf 122887) (lf 3309885) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 688158) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 138004279853160) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835899561) (lf 891803990382395414) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113809185431691) (lf 3457387) (lf 113809185431691) (lf 113809185431691)) (node (lf 93091568025196665124454420) (lf 125356405981236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353743) (lf 7010429357724455305228) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718383) (lf 999907979262738458) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416458905) (lf 963882479503720524) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 14630469716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509721) (lf 7010456380421731205134) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800663) (lf 6789194542823244169252) (lf 8523800663) (lf 8523800663))) (node (node (lf 10847144904496058220550) (lf 12482723868) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 918844288368394372) (lf 1044959917515800588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305049) (lf 936836693356052500) (lf 15101305049) (lf 15101305049)) (node (lf 3260681) (lf 990906279982137406) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384583) (lf 3457357) (lf 1384583) (lf 1384583)) (node (lf 131403519221903) (lf 16643981342) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1022431476434206768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 122058541875222) (lf 811083) (lf 811083))) (node (node (lf 11879456911) (lf 3408249) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 1008908577555513402) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933443) (lf 936836692819181580) (lf 5704933443) (lf 5704933443)) (node (lf 132507057856721) (lf 122056932065318) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102264984453258) (lf 1035945571099918422) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216607263) (lf 123159664394326) (lf 69823216607263) (lf 69823216607263)) (node (lf 122610379350219) (lf 1044923084010487822) (lf 122610379350219) (lf 122610379350219)) (node (lf 13872496543863466033208) (lf 6789194543922755797030) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7046832169) (lf 117653516222492) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 137999447916564) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 7969786154746709934100) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 990910678565584966) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286731) (lf 3326245) (lf 286731) (lf 286731)) (node (lf 1400971) (lf 1117019159478976540) (lf 1400971) (lf 1400971)) (node (lf 15638012103) (lf 16846143510) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 8560172037099036901396) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3211609) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 123156980039726) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 124809335308356) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 972865490777735194) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 112159246352414) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 1026932871938080844) (lf 12416622761) (lf 12416622761)) (node (lf 12618104419557713690646) (lf 8560172032700990390284) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007219) (lf 122058408460348) (lf 2007219) (lf 2007219))) (node (node (lf 123156108083344) (lf 16107217008) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685025441) (lf 9371981942711529554020) (lf 12685025441) (lf 12685025441)) (node (lf 123710025195727) (lf 8560145012202737745934) (lf 123710025195727) (lf 123710025195727)) (node (lf 2089087) (lf 990896383437815856) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 15906349233) (lf 927853678659469342) (lf 15906349233) (lf 15906349233)) (node (lf 13758980291) (lf 124807187529788) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498665) (lf 91270202834966) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13758505101) (lf 3514795) (lf 13758505101) (lf 13758505101)) (node (lf 1532083) (lf 8855364995867386429492) (lf 1532083) (lf 1532083)) (node (lf 62128917192781) (lf 127558584352872) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 7674692296060883664922) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777027746147745798) (lf 11678048302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576050203) (lf 8265105228598277226574) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 792711602964185102) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 122059079548998) (lf 7852564565) (lf 7852564565))) (node (node (lf 88255274414891845003001860) (lf 5637390364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 1022401787203895308) (lf 14161633475) (lf 14161633475)) (node (lf 23623114840) (lf 720660612706942996) (lf 23623114840) (lf 23623114840)) (node (lf 1974497) (lf 999903583497863228) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1171591) (lf 3178821) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 1144031961552699422) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 1022420480512458788) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 122057602236438) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 9150666023434607001652) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 846753699786309644) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856716849) (lf 990910675612794906) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 963883579015348302) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1080989262411497556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008925627905540248) (lf 999883789201260558) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2040055) (lf 6936804524210208047140) (lf 2040055) (lf 2040055))) (node (node (lf 15503515811) (lf 1026932871938015260) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878649892996) (lf 137999447867406) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101304993) (lf 1044923084413141012) (lf 15101304993) (lf 15101304993)) (node (lf 3244301) (lf 1044956072580546622) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3457359) (lf 1384581) (lf 1384581)) (node (lf 131403384938639) (lf 9371756733043346669614) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 1044959919931719728) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133264657432618) (lf 120959567183894) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 3506553) (lf 14026940557) (lf 14026940557)) (node (lf 16577454247) (lf 117660227125306) (lf 16577454247) (lf 16577454247)) (node (lf 14698602707) (lf 1044923083876270092) (lf 14698602707) (lf 14698602707)) (node (lf 132506789224625) (lf 882802294725836848) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983751221386) (lf 14362386518) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325179) (lf 9150666042126304673878) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 6936768483318561112078) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 8560118003799113007142) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416524455) (lf 131948912214044) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 1022420479438716948) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280612) (lf 7010591491709087449108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 122060556337232) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548899) (lf 3260711) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 1144046255204073500) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 1130506870898262042) (lf 14564335817) (lf 14564335817)) (node (lf 135805324288199) (lf 999917874464882708) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 1450129) (lf 131953073193006) (lf 1450129) (lf 1450129)) (node (lf 8781587041621250719886) (lf 124809469542470) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 6936714446720102334490) (lf 16175177957) (lf 16175177957))) (node (node (lf 83418980732527781374738436) (lf 126452897726494) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515673) (lf 8486466156383682871372) (lf 1515673) (lf 1515673)) (node (lf 122610110881991) (lf 720657313769357326) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 972881983854805054) (lf 2023603) (lf 2023603))) (node (node (lf 3422855203) (lf 1144046255808168048) (lf 3422855203) (lf 3422855203)) (node (lf 1515697) (lf 139653278580836) (lf 1515697) (lf 1515697)) (node (lf 140202833862863) (lf 990900779202691086) (lf 140202833862863) (lf 140202833862863)) (node (lf 1720444884832075838) (lf 7010609525898806263864) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 172037) (lf 3277113) (lf 172037) (lf 172037)) (node (lf 15906152589) (lf 1144026463994478622) (lf 15906152589) (lf 15906152589)) (node (lf 14698537163) (lf 124807858618438) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642313) (lf 104464342564886) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789811215) (lf 3506533) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550824083) (lf 9150548929844295155764) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 7010402336126691033100) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 8560136011600552755226) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410071) (lf 12080701492) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 9150611994532729618510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865737) (lf 936826793187524622) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114357) (lf 122059750637648) (lf 16712114357) (lf 16712114357))) (node (node (lf 12148088997) (lf 139646432690204) (lf 12148088997) (lf 12148088997)) (node (lf 55531042054213) (lf 1022418279878557708) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 738678309751390228) (lf 15101321437) (lf 15101321437)) (node (lf 3260675) (lf 7969930291925018607676) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204817) (lf 3162439) (lf 204817) (lf 204817)) (node (lf 91277957880799342247591950) (lf 1035953265466703902) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301325) (lf 1044959919126413348) (lf 121510062301325) (lf 121510062301325)) (node (lf 893027) (lf 936852081955274774) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3506545) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 139650057355316) (lf 134702591025301) (lf 134702591025301)) (node (lf 8265082710607389065360) (lf 6789095450437302304780) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992432) (lf 1044957169676255258) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50029859659795) (lf 13825531982) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685107381) (lf 1117019159478976596) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454455960) (lf 828750301896310798) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16577781975) (lf 8560118002699601379364) (lf 16577781975) (lf 16577781975))) (node (node (lf 2751782949) (lf 13690830876) (lf 2751782949) (lf 2751782949)) (node (lf 56630687883331) (lf 1022420479036063758) (lf 56630687883331) (lf 56630687883331)) (node (lf 8302034753247350751392) (lf 7231862348601457147924) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260687) (lf 990906280384790596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646737) (lf 3342673) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 112161863598126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945547) (lf 138003474743352) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941707) (lf 120960775290902) (lf 1941707) (lf 1941707))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135252279705766) (lf 8855446063959214129210) (lf 135252279705766) (lf 135252279705766)) (node (lf 14698569875) (lf 990888684440387596) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 122057603153968) (lf 958547) (lf 958547))) (node (node (lf 33537051025421) (lf 1144034161180262490) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325103) (lf 123159932829786) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 999895883829346318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 6936804530807277813808) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15637749925) (lf 1026940568519524380) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 1022431474555158548) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132901) (lf 8560117993903508357140) (lf 130307766132901) (lf 130307766132901)) (lf 3277083)))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 11879669901) (lf 837765192095219742) (lf 11879669901) (lf 11879669901)) (node (lf 5302231115) (lf 138003474497562) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394310) (lf 87971265200150) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 139649654702126) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 124809469624400) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 6936768489915630878746) (lf 1941733) (lf 1941733))) (node (node (lf 83572884127876) (lf 245765) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622837) (lf 123158993305676) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 7010429358823966933006) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859795) (lf 891820489096872004) (lf 1859795) (lf 1859795))) (node (node (lf 12013838499) (lf 16644104312) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 9372063008604333998182) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 999913476015652878) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114718399) (lf 999903583229427768) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1220741) (lf 3440955) (lf 1220741) (lf 1220741)) (node (lf 1062946280492531852) (lf 1144027563506122782) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1679437) (lf 16846127264) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 118757993938966) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81604190059559036492267526) (lf 3457383) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286613) (lf 123157382692916) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595533) (lf 6051198665889813790732) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718439) (lf 999903581216161818) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 12483338298) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559963) (lf 136353267253326) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048106303450790821912) (lf 1044913185855029262) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523817079) (lf 14899970208) (lf 8523817079) (lf 8523817079))) (node (node (lf 1368103) (lf 98961684070428) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1022431474018287628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 846764700808478740) (lf 15101321425) (lf 15101321425)) (node (lf 3383707) (lf 1044956072446328892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598057) (lf 3293511) (lf 598057) (lf 598057)) (node (lf 105015240155303) (lf 15435874334) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1022420481317765168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 1044938474622779414) (lf 909411) (lf 909411))) (node (node (lf 5435957261) (lf 3506547) (lf 5435957261) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 112162668904506) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855446076609772716176) (lf 828750301762093068) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194345) (lf 120957286219812) (lf 16175194345) (lf 16175194345))) (node (node (lf 85232590831888008332066826) (lf 688135) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 16643981396) (lf 1564735) (lf 1564735)) (node (lf 1558312547386998810) (lf 891800696679612430) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 66528440164409) (lf 8560136017098110894116) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3288670245) (lf 1035941170838618140) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 124809334865934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 7010510426915794632724) (lf 811043) (lf 811043)) (node (lf 3195157) (lf 122060556238916) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7379454317793767374980) (lf 3473749) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1116988373153251374) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 1022435875286089788) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958091) (lf 747685509408800794) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 66524279119913) (lf 131953878499386) (lf 66524279119913) (lf 66524279119913)) (node (lf 12544308436063486623764) (lf 7010609501709550452748) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974899) (lf 972878685319921720) (lf 974899) (lf 974899))) (node (node (lf 10478020865789331144716) (lf 1144037459715145824) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819308721) (lf 136354072559706) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956382669815962) (lf 7010609502809062080526) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904835801273) (lf 7010609521500759752752) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8560118009301034123428) (lf 1144034160575987740) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 1044959918052671508) (lf 5973286981) (lf 5973286981)) (node (lf 134705543946405) (lf 7969840197942238478356) (lf 134705543946405) (lf 134705543946405)) (lf 3359007))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 548869) (lf 548869)) (node (lf 1433771) (lf 1117018059967332380) (lf 1433771) (lf 1433771)) (node (lf 13490512069) (lf 15235514390) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 990896381558767636) (lf 1892455) (lf 1892455))) (node (node (lf 2885902347) (lf 3473751) (lf 2885902347) (lf 2885902347)) (node (lf 1369155862660448272) (lf 9371909855430677545006) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 113813078204559) (lf 138003474792510) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056363) (lf 882793498230161434) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 1089564) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058262794264) (lf 9150512914241415659596) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 48934106488855) (lf 990896381021896716) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 936852087324147772) (lf 2056437) (lf 2056437))) (node (node (lf 1288063580369010702) (lf 15436144742) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1564833) (lf 136354475212896) (lf 1564833) (lf 1564833)) (node (lf 14832845004) (lf 7969849201842958352398) (lf 14832845004) (lf 14832845004)) (node (lf 2089211) (lf 990895283926171696) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3326257) (lf 1335435) (lf 1335435)) (node (lf 11879620749) (lf 927843783054671902) (lf 11879620749) (lf 11879620749)) (node (lf 6107521091) (lf 138000521756720) (lf 6107521091) (lf 6107521091)) (node (lf 1908841) (lf 120956614033430) (lf 1908841) (lf 1908841))) (node (node (lf 9887797105876965343236) (lf 3440993) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 8855355988668131672116) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192783) (lf 15235530972) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 6936804518712649908250) (lf 7584211023) (lf 7584211023))) (node (node (lf 47830836371475) (lf 963865986829303854) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638710399003) (lf 136353133035596) (lf 34638710399003) (lf 34638710399003)) (node (lf 1108007568621101254) (lf 87970459861006) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8121131109) (lf 1044942876427747396) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528894308389) (lf 17046757502) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1022395190134030348) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530088654) (lf 87970862514196) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 2089185) (lf 7674701321951836094524) (lf 2089185) (lf 2089185)))) (node (node (node (lf 188423) (lf 3162431) (lf 188423) (lf 188423)) (node (lf 26941189349391) (lf 139646433132574) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301387) (lf 1022408385884373028) (lf 121510062301387) (lf 121510062301387)) (node (lf 9150666052579048063176) (lf 122056931065878) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198713999) (lf 3506539) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973740197) (lf 8855473082258443518004) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573265) (lf 7231790286609372577804) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 7969930273233320935450) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563942553) (lf 1080976068271767559) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 1080987063388209236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043081) (lf 7674539167076483022862) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 6936768495413189017636) (lf 7986798679) (lf 7986798679))) (node (node (lf 10847144907794660253702) (lf 1144016568389681180) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8412634141899923931268) (lf 1022398488803180558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961569) (lf 972865490375082004) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 999913479236878398) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646727) (lf 3490125) (lf 1646727) (lf 1646727)) (node (lf 96218744414351) (lf 1144050653250650142) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 1022435874480783408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811051) (lf 1044939574134423574) (lf 811051) (lf 811051))) (node (node (lf 14026940559) (lf 3424633) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 12482936890) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 972865489838211084) (lf 5704933395) (lf 5704933395)) (node (lf 16175177937) (lf 828759099197292592) (lf 16175177937) (lf 16175177937))) (node (node (lf 119857170497674) (lf 1080981565829988359) (lf 119857170497674) (lf 119857170497674)) (node (lf 1432213954964602910) (lf 8486529212276024311894) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 122610379350171) (lf 7305649321597894688782) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496542763149099064) (lf 6936768496512700645414) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7046897705) (lf 123151745450012) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 1022407285298987028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 990888684977258516) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 122060556255302) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 15435874332) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 124805308432410) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 990906277163565076) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 11879702673) (lf 125356003328046) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491791) (lf 1044959921273897028) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194661) (lf 120957017735194) (lf 7584194661) (lf 7584194661))) (node (node (lf 46731190542357) (lf 113258757996574) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 1035940071327039564) (lf 12416622745) (lf 12416622745)) (node (lf 12618104419007622332438) (lf 990910674673270796) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 1044938478381236284) (lf 2056439) (lf 2056439))) (node (node (lf 1335331) (lf 16107044871) (lf 1335331) (lf 1335331)) (node (lf 1548465) (lf 131956697071716) (lf 1548465) (lf 1548465)) (node (lf 140202833862875) (lf 7305793436785970806798) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884832141422) (lf 999903582692556848) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (node (lf 15906250893) (lf 1008918473160097822) (lf 15906250893) (lf 15906250893)) (node (lf 14698520779) (lf 138001327063100) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642343) (lf 96767761055766) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918813498284261508) (lf 3375461) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466531) (lf 113261777895476) (lf 1466531) (lf 1466531)) (node (lf 62128917192777) (lf 5460875833932270125068) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735119) (lf 7969840201240773361690) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777031044749778950) (lf 1144009971924451374) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 32439015923739) (lf 117661569302606) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 828740400520019982) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564533) (lf 1044943975939375174) (lf 7852564533) (lf 7852564533))) (node (node (lf 10773348927599102173188) (lf 117653515780124) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8338874188302428700867) (lf 124805308317708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 23623114832) (lf 6789095454835348815892) (lf 23623114832) (lf 23623114832)) (node (lf 139654621692128) (lf 8560145037491505184828) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 25841409253391) (lf 14630469662) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 1022431475628900388) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579047833768) (lf 846777889042399254) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927837190414786694) (lf 3441009) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 120955674476556) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 999917874867535898) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 32437673631771) (lf 1008919575289135182) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 1117018059967332436) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570648) (lf 8559982882616152113166) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114783975) (lf 7010591500505180471332) (lf 17114783975) (lf 17114783975))) (node (node (lf 15503581351) (lf 1035940071326973980) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1022407284896333838) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 6493992585651732906004) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260685) (lf 7674737355146901635140) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3211601) (lf 1646725) (lf 1646725)) (node (lf 131404458745999) (lf 102266258800686) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920481182758551622) (lf 1022420481854636088) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958125) (lf 122059078811670) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 104465954128038) (lf 9371909862027747311674) (lf 104465954128038) (lf 104465954128038)) (node (lf 14430134467) (lf 6936714439023520940044) (lf 14430134467) (lf 14430134467)) (node (lf 16174948529) (lf 936845490254381104) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983751221386) (lf 14362402902) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564847) (lf 131955757547606) (lf 1564847) (lf 1564847)) (node (lf 122610245066955) (lf 7010555459613533536270) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712114409) (lf 990896382766727206) (lf 16712114409) (lf 16712114409))) (node (node (lf 15637749927) (lf 688156) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 855765299705135124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678058756990325784612) (lf 7674674278363839266836) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326231) (lf 122060556402776) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 16643981340) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 855768598240018458) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288167) (lf 122060555845652) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 1974449) (lf 9372026949020989390894) (lf 1974449) (lf 1974449)) (node (lf 8781650092566125297806) (lf 1044959921408114758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177933) (lf 7010510430214329516058) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980840614172431630340) (lf 131948911771653) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2039993) (lf 9150548943038434689100) (lf 2039993) (lf 2039993)) (node (lf 135804653084887) (lf 6051198666989325418510) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 120959031050302) (lf 2056419) (lf 2056419))) (node (node (lf 3422871587) (lf 16643981317) (lf 3422871587) (lf 3422871587)) (node (lf 1515681) (lf 9150666050922397696102) (lf 1515681) (lf 1515681)) (node (lf 122610245099727) (lf 999907978457432078) (lf 122610245099727) (lf 122610245099727)) (node (lf 14093884496544902529086) (lf 7674692312553558081592) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 303109) (lf 3309881) (lf 303109) (lf 303109)) (node (lf 15906349197) (lf 1008919572671741982) (lf 15906349197) (lf 15906349197)) (node (lf 13893197963) (lf 124808529707088) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 107762877497366) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43433863553039) (lf 3359079) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 990869992742436876) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114734831) (lf 7674701303260138422298) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972893719) (lf 981886982408585274) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 125358150811726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426865689) (lf 972855590743359502) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547829) (lf 1044949473497514064) (lf 16443547829) (lf 16443547829))) (node (node (lf 15369314469) (lf 918829986595848220) (lf 15369314469) (lf 15369314469)) (node (lf 55531042086981) (lf 1022420478901846028) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 747685509006147604) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293443) (lf 990906279847919676) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335889) (lf 3211591) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169870) (lf 1117018059967332382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1022413883576811558) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007725) (lf 972880879511109654) (lf 1007725) (lf 1007725))) (node (node (lf 3288473615) (lf 3359091) (lf 3288473615) (lf 3288473615)) (node (lf 103915996881045) (lf 7600977394952135344186) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855378520966094717072) (lf 990876589812301836) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510795824) (lf 792723705108496420) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 32437673615371) (lf 1144027564110495822) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548475) (lf 15435874388) (lf 1548475) (lf 1548475)) (node (lf 1794139) (lf 846764700405825550) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 7010609514903689986084) (lf 2023655) (lf 2023655))) (node (node (lf 3288670247) (lf 1144026463994478620) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 1022425976594284558) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 7674584206371291693076) (lf 827491) (lf 827491)) (node (lf 3293455) (lf 8560226106682844512324) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1384601) (lf 3375445) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 8265069182209072152622) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 124809469427768) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941675) (lf 122060286918678) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 135252682408102) (lf 123157785346106) (lf 135252682408102) (lf 135252682408102)) (node (lf 48933972369477) (lf 6936804511016068513804) (lf 48933972369477) (lf 48933972369477)) (node (lf 958515) (lf 1044931881311469616) (lf 958515) (lf 958515))) (node (node (lf 33537050976269) (lf 1080987063388209159) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325179) (lf 125358956118106) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 6936804512115580141582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712016089) (lf 7969822198936891752496) (lf 16712016089) (lf 16712016089))) (node (node (lf 12416589993) (lf 1080983764853276700) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 972858890016981012) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644037) (lf 7010609506107596963860) (lf 134705812644037) (lf 134705812644037)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 12684976293) (lf 927837185984806942) (lf 12684976293) (lf 12684976293)) (node (lf 5167996995) (lf 1044959918455324698) (lf 5167996995) (lf 5167996995)) (node (lf 9076870068535266394278) (lf 792718200033984534) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 3959840803) (lf 102266661453876) (lf 3959840803) (lf 3959840803)) (node (lf 53331750412365) (lf 1044959922079203408) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941709) (lf 7010555466210603302938) (lf 1941709) (lf 1941709))) (node (node (lf 810731505810817156) (lf 1089566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622825) (lf 9150611993433217990732) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 7305577264003856629774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 936856485370658884) (lf 1859763) (lf 1859763))) (node (node (lf 11476983971) (lf 1144050653854679160) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708973774) (lf 990910674807488526) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 17114587327) (lf 990906279579484216) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1351813) (lf 3473723) (lf 1351813) (lf 1351813)) (node (lf 1062952877965000844) (lf 117653516222494) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 44535388872717) (lf 15235530912) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 14765260822) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370651179753903570950) (lf 3260777) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339638464533) (lf 8486529193584326639668) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858316945) (lf 6493920523659648335884) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 8560145018799807512602) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780629) (lf 12482723847) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648923) (lf 139651802185806) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297584074776) (lf 720660612304289806) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147495) (lf 127558114082920) (lf 8121147495) (lf 8121147495))) (node (node (lf 56628003282983) (lf 1080962874132037660) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681115943860034904068) (lf 1022435872064864268) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025113761) (lf 855771900063236116) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178761) (lf 990900782423916606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 1144040757645852702) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1130506872374657072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007727) (lf 936853181466918934) (lf 1007727) (lf 1007727))) (node (node (lf 5436219409) (lf 3539315) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 8265069188806141919290) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 846764700271607820) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 122056797847588) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85232590957988797898440714) (lf 1106004) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638576082975) (lf 1144050653250650196) (lf 34638576082975) (lf 34638576082975)) (node (lf 12765696388194831515674) (lf 936836692953399310) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 66527500640313) (lf 7969930278730879074340) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825541157) (lf 1080977167783411740) (lf 3825541157) (lf 3825541157)) (node (lf 118211393167559) (lf 138003474399246) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876195) (lf 6789194534027151147028) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 1044957172494827588) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 11677630510) (lf 62125695688745) (lf 62125695688745)) (node (lf 131406606508239) (lf 124809335242812) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958059) (lf 792721505682587674) (lf 1958059) (lf 1958059))) (node (node (lf 3422773267) (lf 3506559) (lf 3422773267) (lf 3422773267)) (node (lf 66524279119897) (lf 9372026955618059157562) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974708232082422267924) (lf 7674692288364302270476) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811059) (lf 120958628397112) (lf 811059) (lf 811059))) (node (node (lf 17044242358287) (lf 1117018059967332359) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819308705) (lf 139652607492186) (lf 12819308705) (lf 12819308705)) (node (lf 123709890977997) (lf 7674692289463813898254) (lf 123709890977997) (lf 123709890977997)) (node (lf 9187586568371679461560) (lf 7231970450385677025328) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1400875) (lf 15033171996) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 15235022870) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229124) (lf 990895282047123476) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408159))))) (node (node (node (node (node (lf 286727) (lf 3260709) (lf 286727) (lf 286727)) (node (lf 1400995) (lf 15301640220) (lf 1400995) (lf 1400995)) (node (lf 14027399367) (lf 16846127126) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 999903580813508628) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5033385995) (lf 3490135) (lf 5033385995) (lf 5033385995)) (node (lf 1450159) (lf 119858445107246) (lf 1450159) (lf 1450159)) (node (lf 122609439694991) (lf 1044959920871243838) (lf 122609439694991) (lf 122609439694991)) (node (lf 1663147) (lf 891800697484918810) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 229383) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 963882476215369804) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12618104419557713788998) (lf 999903580276637708) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007267) (lf 972880884343177276) (lf 2007267) (lf 2007267))) (node (node (lf 10551816850382935736334) (lf 1144040758250029158) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685090977) (lf 139653010145376) (lf 12685090977) (lf 12685090977)) (node (lf 15034196172) (lf 990896381156114446) (lf 15034196172) (lf 15034196172)) (node (lf 2056411) (lf 999902483180912688) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3227955) (lf 1597579) (lf 1597579)) (node (lf 15906250917) (lf 12482723870) (lf 15906250917) (lf 15906250917)) (node (lf 6107521035) (lf 124806919094328) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243941) (lf 122056125661206) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797112474236461060) (lf 3473761) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12148170915) (lf 112162266251316) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434513) (lf 16846143708) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 990893083426488346) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256524826167014998022) (lf 1080959575597105159) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 33539064487979) (lf 139651667968076) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553951430) (lf 738668406630432782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131093) (lf 936857584882286662) (lf 8121131093) (lf 8121131093))) (node (node (lf 10773132748219717271556) (lf 95660598870044) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13624729795) (lf 1022398488668962828) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 846758097832820756) (lf 1843297) (lf 1843297)) (node (lf 2040049) (lf 7969849227131725791292) (lf 2040049) (lf 2040049)))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 1117010363385823262) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 1022413883442593828) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 846773490995822614) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 783705509597364358) (lf 3285391) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996995749) (lf 9150620987438333214772) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178595473) (lf 990873291277369356) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762097385646) (lf 990906277566218266) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14564139161) (lf 13691297868) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 15033172052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043033) (lf 7969687072256372719630) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 990888686051000356) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745435815) (lf 927853678659469340) (lf 11745435815) (lf 11745435815)) (node (lf 1026930679425286276) (lf 1022401787338113038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101305041) (lf 120957017686036) (lf 15101305041) (lf 15101305041)) (node (lf 3326217) (lf 999917877283455038) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187973) (lf 3359055) (lf 1187973) (lf 1187973)) (node (lf 105015105904783) (lf 17046683678) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 124809335144496) (lf 1695823) (lf 1695823)) (node (lf 1007659) (lf 891820483057057814) (lf 1007659) (lf 1007659))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 12819308711) (lf 1144016568389894202) (lf 12819308711) (lf 12819308711)) (node (lf 6107619411) (lf 120957017620492) (lf 6107619411) (lf 6107619411)) (node (lf 16175145169) (lf 846773497706807344) (lf 16175145169) (lf 16175145169))) (node (node (lf 119859250946194) (lf 1080981567373705302) (lf 119859250946194) (lf 119859250946194)) (node (lf 1564859) (lf 125358687682646) (lf 1564859) (lf 1564859)) (node (lf 121510733439179) (lf 6936723447322287325198) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130793) (lf 990888686185218086) (lf 16712130793) (lf 16712130793))) (node (node (lf 11342766245) (lf 125351037141020) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 1022413882368851988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 999895884231999508) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 990910679236673616) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 1117024657037197340) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 137999447965722) (lf 14564270277) (lf 14564270277)) (node (lf 135805726957799) (lf 999913476418306068) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 13624254603) (lf 3293529) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 8855473078959908634670) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 1022435875957178438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 122056529362970) (lf 7584194637) (lf 7584194637))) (node (node (lf 46732801187861) (lf 9060384798) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 1117004865827668044) (lf 16711622837) (lf 16711622837)) (node (lf 122610110882003) (lf 122060555780108) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 891817190561988670) (lf 2023651) (lf 2023651))) (node (node (lf 2617548835) (lf 16107233392) (lf 2617548835) (lf 2617548835)) (node (lf 1548449) (lf 136354743648356) (lf 1548449) (lf 1548449)) (node (lf 123710025162959) (lf 999906878945787918) (lf 123710025162959) (lf 123710025162959)) (node (lf 14093884496544902529086) (lf 7969876242132420296752) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684927117) (lf 1035940071326973982) (lf 12684927117) (lf 12684927117)) (node (lf 13758980235) (lf 124807321747518) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243881) (lf 101165807632406) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1171471) (lf 3391845) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 12080283700) (lf 1466515) (lf 1466515)) (node (lf 101553310987325458780586000) (lf 720654015100207116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735087) (lf 990895282449776666) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 119860592590926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 846754799297937422) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 972891879459455056) (lf 7852433461) (lf 7852433461))) (node (node (lf 12148056227) (lf 131948911771676) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 1022407284762116108) (lf 1613893) (lf 1613893)) (node (lf 193520556769360) (lf 990876590349172756) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162371) (lf 7969876248729490063420) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3260741) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 1144034160575987742) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 124809335046180) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 122058139172886) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927837190347636870) (lf 3457393) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101716973625493) (lf 136351522422836) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 122055186104332) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 122060555894810) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50029859676187) (lf 1080977167783411719) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064504349) (lf 15301640276) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117012018962432152) (lf 747685508603494414) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783959) (lf 7674674287159932289060) (lf 17114783959) (lf 17114783959))) (node (node (lf 8486285992611741450374) (lf 1080976068271767580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 1022413881966198798) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101272225) (lf 6936714443421567451156) (lf 15101272225) (lf 15101272225)) (node (lf 3162383) (lf 8560181070686570725444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253521) (lf 3244369) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 7600977388355065577518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920481182758551566) (lf 1022431476971077688) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941731) (lf 120960238354454) (lf 1941731) (lf 1941731))) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974287270054) (lf 119859250413626) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14430134419) (lf 7010510422517748121612) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 972874287273410608) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15944730714125) (lf 1144031962157006934) (lf 15944730714125) (lf 15944730714125)) (node (lf 2089151) (lf 136353804124246) (lf 2089151) (lf 2089151)) (node (lf 122610245066907) (lf 7674638246268285353998) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712114393) (lf 990906278371524646) (lf 16712114393) (lf 16712114393))) (node (node (lf 11879653541) (lf 1117010363385823260) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1022424877485293588) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 990893083023835156) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 1044956074325377112) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 11879669925) (lf 1144050653250650140) (lf 11879669925) (lf 11879669925)) (node (lf 15638143177) (lf 1130507970409906202) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 1044956069761974292) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3440987) (lf 11476885643) (lf 11476885643)) (node (lf 16174686377) (lf 136351119769646) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 1022435876628267088) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974509) (lf 990883187821690906) (lf 1974509) (lf 1974509))) (node (node (lf 83418980840616371656237060) (lf 131950455947294) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622761) (lf 117661435084876) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 6124985643284297842702) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 122058542678078) (lf 2056403) (lf 2056403))) (node (node (lf 11208532131) (lf 16644087928) (lf 11208532131) (lf 11208532131)) (node (lf 1450145) (lf 131956831289446) (lf 1450145) (lf 1450145)) (node (lf 140202699612375) (lf 8560181040999756775438) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114783967) (lf 990895284463042616) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 565253) (lf 3359035) (lf 565253) (lf 565253)) (node (lf 846773498378748044) (lf 1080977167783411742) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14698504387) (lf 124809066578008) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205353373736) (lf 108862389141526) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 25840603750411) (lf 3408231) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858317001) (lf 999877191997177868) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 7969849208440028119066) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410069) (lf 1080966172666970119) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 9150621001731984375886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769417) (lf 120955808694286) (lf 66526963769417) (lf 66526963769417)) (node (lf 136355885383860) (lf 120960775880792) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 15369412773) (lf 1008901980485435420) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 1022424876948422668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321433) (lf 792721505279934484) (lf 15101321433) (lf 15101321433)) (node (lf 3416479) (lf 990910677894496316) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 3227975) (lf 598033) (lf 598033)) (node (lf 91277957943849737030778894) (lf 15301640222) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 1044959919260631078) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 120958896013334) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 3391859) (lf 5435957263) (lf 5435957263)) (node (lf 134702859460773) (lf 8265060181606887161914) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855446076609906966672) (lf 747685508469276684) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488242360368) (lf 828752502127525924) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 50029859659787) (lf 688133) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107381) (lf 1117024657037197396) (lf 12685107381) (lf 12685107381)) (node (lf 1558312547387064394) (lf 855771899660582926) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2023639) (lf 7674692301558441803812) (lf 2023639) (lf 2023639))) (node (node (lf 3825541159) (lf 963883575726948380) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 1022431474152505358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 990882087907393556) (lf 843875) (lf 843875)) (node (lf 3326223) (lf 990910678431367236) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646745) (lf 3391829) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 963865983540953134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945543) (lf 1044959920468590648) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958115) (lf 14899970070) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 135252682358950) (lf 125356808634426) (lf 135252682358950) (lf 135252682358950)) (node (lf 48933972254741) (lf 7231952416195958210572) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 846777895753318456) (lf 974947) (lf 974947))) (node (node (lf 1279038238836817932) (lf 15033475168) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325167) (lf 126458467762266) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 7305739393590442262542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712016057) (lf 990893084902883376) (lf 16712016057) (lf 16712016057))) (node (node (lf 15637815465) (lf 1117012562409111580) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 124809334915092) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644005) (lf 7231970434992514236436) (lf 134705812644005) (lf 134705812644005)) (lf 3440925)))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 11476967565) (lf 11677319198) (lf 11476967565) (lf 11476967565)) (node (lf 6107537483) (lf 124805576917028) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 846761396367736854) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959840787) (lf 9371783757939645825076) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434573) (lf 124809335472216) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 7969786158045244817434) (lf 1957999) (lf 1957999))) (node (node (lf 98966046916740) (lf 245767) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622809) (lf 125358016593996) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176198) (lf 7674512145478718750734) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1728691) (lf 972885282389688388) (lf 1728691) (lf 1728691))) (node (node (lf 12013854883) (lf 17046683653) (lf 12013854883) (lf 12013854883)) (node (lf 5570617411) (lf 136355548954736) (lf 5570617411) (lf 5570617411)) (node (lf 1144037465621479638) (lf 999917874062229518) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9408965512754617893054) (lf 990910677626060856) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1613957) (lf 3506491) (lf 1613957) (lf 1613957)) (node (lf 1062952877562298508) (lf 123151745450014) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12249124497688531386436) (lf 16846143648) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404873) (lf 14899478550) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370723237347941498886) (lf 3309929) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538661720085) (lf 8855464075059188760628) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573321) (lf 6789068428839538032652) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 990899680496353306) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393365) (lf 12483354682) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 1080981565829988436) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509769) (lf 6125012664882062114830) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 127558248300648) (lf 8121147479) (lf 8121147479))) (node (node (lf 56628003266595) (lf 12080021532) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840311491) (lf 124809334849548) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321377) (lf 882793497827508244) (lf 15101321377) (lf 15101321377)) (node (lf 3211529) (lf 999907981678657598) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187975) (lf 3375437) (lf 1187975) (lf 1187975)) (node (lf 131403519221927) (lf 16107044894) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1022424879364341808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 972881979022753814) (lf 909387) (lf 909387))) (node (node (lf 9731956877) (lf 3252619) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 8855364999165921312826) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 855771899526365196) (lf 5839167571) (lf 5839167571)) (node (lf 16175194321) (lf 792724804620124198) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073868947) (lf 139647037456468) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 17046683732) (lf 69823216705583) (lf 69823216705583)) (node (lf 12765696388194831515674) (lf 120957017636878) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496543863466164312) (lf 990906278237306916) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7046766629) (lf 1117005965339246620) (lf 7046766629) (lf 7046766629)) (node (lf 118211393151171) (lf 1044959917650018318) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 6936768486617095995412) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 990906280519008326) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006739467) (lf 3539285) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688721) (lf 1144009971320127534) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609573945487) (lf 138003474776124) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859787) (lf 828750302701617178) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 1405154423310975000) (lf 136351925076026) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12544308434414017740820) (lf 7969840193544191967244) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 679987) (lf 122058140024888) (lf 679987) (lf 679987))) (node (node (lf 34636696870935) (lf 15301910628) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 125359358771296) (lf 1564857) (lf 1564857)) (node (lf 123160135155916) (lf 990895281644470286) (lf 123160135155916) (lf 123160135155916)) (node (lf 1040507) (lf 7305757426680649449520) (lf 1040507) (lf 1040507))) (node (node (lf 3959808043) (lf 1144037459110920220) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 16845635606) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229092) (lf 8560136008302017871892) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p31863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc5be51398bc61a040dc823aa26f17542eb8b8896d31d043a18b68a26b151c29151338d6e10a424a51318a8e147a87ed0fd0052073c17b401f80c6007c0dc4f0f9b123f142358fbe9d0b3c3c6ab846b1e2138d669e8caf02de344a6accd591c6a05f4742512f9d1a38f40be8d5ea25b006c00e8164a23321044249118a2573fec4565129852a0902893c13720f1449614a82090475448e2118ffea24305bc606511f9cfa36dc0b78cd8a01707fc805511d9cf6335c0b78db4a2370864344486b91a221aa66eccdd02de3a0288cc8ff2155445e01c803d0512081411d510d8e66443281dd03b0e01443601d803d0546443288ac1d318ad440e881805c814f017488180a6a2270c54888c36705dd443e359861c9127224c47a88a10b5122c646888b0a21b0c54170510b8d5218223e0c8df0f820172259c4b321eb43d402e510985ca0bca12dc25b039d2f2e6078bcb02fa2ffa883c8890fc723b43f148d791e2235c38051058a0a252a445c88b0fb723bc3ed51038f921efa3eac823113e1f52880c0f7025143fe418881ea1fb013417b472d8e5a236647388d90e011f3e47687ce8f2b1d1428387950c111f2647787c8a1f7013417950f981de01ea87bc87509f543d63e088df10dd201646f8804a1e706ec1794169828e01ea0b3c1690046059a878c28921df1ae413a50e9826604ec284455f866643a42af50ed89d60ea41f250eba1a215e434484f309e2082c103802ea1d32104424889ca1cf16b43dbc7b71125220e4738882a1cb212442050e3850e09c2870c28704e922ee46888ba8f1f1dfc3c786fb065d437e45185aaa1bb1b4c13d8270a1b7139c2ac50d98f0605642ad50d7a1261a22430c86111e2228a433c8f510cd22162eb8884a1ab1d04354878ca1a7038c06450d18cfe1c6c2bc50cf841e40ba866c3d50c1142161559084a19712ec24950c98852116a7fcc41100f53fde3c48ff706923fe415882b321411fbe47687ee8f871f0c02e4ff78f121a1c10982151fed20c646f8830906b227c41a50c78c2e192a461c6a30f1919ae461866aa18b1a5c861c433215d430635c8688a13b1e2438f82b1056642742bd50bf89e200ba85ec20f0d1142ee47a8892a0671e240b08439206642ea3c9c77f0f2542ee3c4821502c20d2285cc07300ee062a85bc3851f9142d61f18ff2a1671ab43c950b181723582804c6b720ad22a605c8d888f731ee4454454d8f1240222a4c54900ee1532292c78906ea191a28fc5250e22147a857c6b70d1142b621a8431005d42ae3bf87410d521e3a306c5d70c1942a62ef86bd07c61d4c31150a788524232852c1ed03ce17fa460c5df0bc6073a3ddc7bb118219aa44dc7b91135428e4788894a14310e484e509f8132057c84ec437005d426e10490198f120aac80c5099885e10ac01750978f1a135e26b8894a12b22e447c50938bc2178c017502f86ce1e2481750918e861e32431c8d110c5423e7fd88c8a11b1a7482b508b8d4642263bf878e91e71eec479878c9173239c45c507d91f21e32442c3d50c191e5645d88d1110909463ca907d04a1421e335889911a2230a842c67d0cf24062841c295047140b68168794848b196433486d5048a11ba840c4df0a0d1e363bf878c9033234440c507f8efe07fc1af82570f2a41f640c88d111f541ee3a583150ef941e6182805d10661f0e46387c2a0ef0abc178507587420f9a12fc04d0c22097c0e742e5807a079c0cb81b885b70b6c38582e4a0e713ac2ba507182060404390405180aa014404080a0a0df0a941a1506d85460bc208cc03b05460abc08c506b80761ccc0904ff38eaa3fca834c40708f21352833c7130e3e1472832c50f0a2a1c82831d0631dca079477a506383c2078c780506187ea0ffc79346198bbe1864344505f85be0b6c399873503e6192a82ec04f074e10a41f2505b809a081410381ce9e4b07a40f382389e373c6c79683f11e493c6e1fb83fd1e353fc67f8905907d60fa423b83a108b54166202840708b53fc62418ff0a0af1e241048688a0ab1af42148688a0a703fc08c505183c20bfa827c16302ca0d042b88688a09b03fc09f8118a097081434e9049885a1a22823c51b0a321c82822c40708ee1362821c6e709b54106027840b00f5200e056869d04710e1e477880286fb0df41c883871ef5214e4768852907320e447887fca07f0d7405c8184863f0c7418f807aa07b105403d503b91b2239c41d50158f0e162c80a503980de152a462c8650cd61ee4462503789be14ac283500189d61e1c800857b086e0f9a41bc8f5106d40d680d85a88f6f23d445044d78f6e23da268c4d100e6135a819c71f0af53fd67fa857aa0631e24104902f86aa0d1a816d00f066540ae15282e2a05314ac2d445fd8bba17f2813c7570e4140963c3842d0af1408e3bf86ad08461e3437c8556a0430c6c16f501f82b20cda80ec2ab0e41406e7fd88a0a0330d9c1a150178f0e13ac2ca9015886615ca809c78709d61654219857aa0231e241558342a01f23dc806c8f11071402e14d832ea0130aac1078342a00f12742d4500588221932801c15903fe156437f8336a00310cc275857a9fff1e0427085569ffb0e842028731078d3fee47a88f29ff315e438f83489fef15e47fac4f109e600ba7f9c5df0d7e07343114ff1874e0fb2323c7510f3d191632280790c8d) (ReplayFast.packedGroup 6 0x1e403a8552a0431ccc81051e98d0e08f28f3c42301721ac423751e5959a0d3c57d51e3885216728f0c07100ea062a86bc16102be0d0486b51df80e60f1287fc2ff21fe0a128eec06f09b5476e0a68330a3b30a9416f51d78676059a8eac3830f3d474e1188688a3a30dc43cf51cf89be46628e6c49d0b59472e3ed87bca39306dc8e3c69b0c0547161b591b6a3871b1434451c18e8614ac3c891bfa03616aa8dec209068546ee428887911b213ec15b8762a1eb43d425851b98126033a8dbc20920dd46d60d78238a2b310b48ac51b387c6123a837c35320dd46061b49180a3631cbc46c51af8a5e16aa424c84910dd46b67fd85570cbe1e328d5c3b50d221cac26f84f910f621d445888810bd2141c8d4c625079a186a8d3c89b0ab146961d083e4a3471aec3a691a18c46186c0f6864ea33f21141dc43dd87ba14fc28f519da146155a8cdc3b7108e01728ccc52d0a0d465e7fa8492a32b23bc3af88ab915623828c9c699078217f28c8c77f06c20a6c844918f91ae23da8c6c2f905b944e61da9138a317024406351898e4a18a43b0518783f219328c2c8230f7d460e09f811ca303083c1a1517f85360cc28bec091019d45ee838811ca2f31efc4118282a2ef18a4892c691224944e689c8ffea2eb06dc16e517383ca075c46e5169829e45a28b8c12b22df1f8c3d9516d81220322146c4b90852123a145c28d051601ea8b5c29b066d45a62ac87b70b55459e2f4916589f221f4459516381ca03328b0c5310b51457e077818aa2bb144c2a8515b883e155a8acc57d0ae5455e0f09078a29f07dc32451458846155a89cc4f910a2225a89ac7270a621d7a894c7bf10460a12892c3b50bd1444e297875ea21707fc19b510183ee193287ec8830a0d43ae07180cca03f02c480f44918cf6124286dc3a107d14336314875ea0ff048c092901f8f5e1eca805c52d0ebd3ffe20f8ffe814f00c405350038f0e43aa2afc7830abd0916358824484a31dfc128500186ba400a7fac04b229d3fc62ee913891eb0abc87e47958bae1e52478c7871fe9200e01c880291df1d1486648ed8d5e41fa473c04f1fe12396027900091bf1e0c80f48dd8bae451246dc78320152356022910091a3175c88548cf8d2e44a2463c6972249096e026825a917f0aac88948bd8efe436a45ac74922690cce3c183328bd317542f4411180660442304c5d70c1106a601a81a8835700d40d541a7806a069a1dcc03707710ede01b83b6877700dc1dd40a580620292050c0310141028e01880a2825701140954129808a04a2096c0450259049e0228126822b00cc08a40bb808602ea05fc043017d02f602180bc8183010c06041c3808e070a0e0c0470381045e0198116877b00dc1de41ad806a06b20e2c0470389044e019811287b301241ec43db80920f6a1ebc04907ad1e463bf87908c17175c30547f591e21fd243bc8f110ed22be47888ae8f8b23d43e248ab91ea22d2440c8f511011fee47a87fa802b231c00a484f918e213a409c8c71025201e46388068f9b231c3e64871918e22f2410c8c710411f4e46387d290b3231c4384857918e2162150c8df0541204646f88108fcf237c3f3484991be215a3fcc8490ff1221e455888690fb22ac43e4865915621923ffc8ab0ffd19ae468866a913f2344467487991ce2392415c8e7105521464738878908f211c4284891908e2242439c84710e52176423885c909b227c45f4843913e210a411c89f1045205644f88149013227c40447b191de1ec2422c8ef10991ebe47687ae904f23b4422480d91da2032380c8dd0e011f1e46d87008f8b235438042a1904e0a8202ec7c700b91efe3e2805c8f7b1efc02e47b38f7a017200ac7b300291ed63da80148f631ec400a502d86be1abc3bf815103fe40b2420c841109223fc844515586c2056419886ff0efe0ccc33486fb0cc2422444ac8f711e222542ae50b38efe42ca197c783065d0cde3c1833686631e0c19843358f060cd22adc7810ab5155e3c085568ab31e042ac455d8f0215722f5c5d50bd517b62ea85ec8bdf17542f75141809e450289fc04b227d434e02590d2a21f177c8875133897644ca876c04f21d943c610290f084bf07a412f50a58bba429283ac04f20e9454e3569090a0e71e1c839506f8f1241ba826c03b2099414e01d9052839f01340e743e9809e0fa21f6c04f07d90f9e02783e687cb013c1f243eb809e0faa3cfc7850f3d191e3c286468aef1e1c2bb45758f0e15d21a5c789069515ee3c3857a8ae71e1c2b945798f0e15e2056c039015906862f181a0875b17841d6411f8076047a08dc03b0235032e02580ca819f012c06746238bbe188a066c04b0199031e02580c68193012c064411d80760472090c03b024117fe2ee85fe8c43177c310461f8bbe187a30ec5df0c39186e2ef861a837300f40dc43c5807e0f121e1c03f07850f2601f83c8878f00fc1e343cb807e0f2a1a1c78906850d163c48344868f1e241a343498f120d22300c5dd0c01180e2ee8602a287012c8a1401f807a007a88bc697222d43463c390d0918301344604ffd807e3ff23d7c7af0029454606e9078a29f031c049914d812a1a228a5c56502cd451e3908109228d452627684ef005d451e340867f0136424a8a2c6a90c15450e0728475227d45061d383e6a27f0254064513d8f021e0c577513b8f02)) (q (ReplayFast.packedGroup 6 0x4dae34d85fca18f07b4863497d8eba179c4be536987420f1a9b3c43309294a1e2739286a6cb0aac9b1c75505e13a4e0dc82e503e61872109c2b104260d0a537c4ab094a29ba676ce9319da05bc6e753618d3a08fa9afc14120a54c3e392930ea4531d1c9148720a6bb1bb41cc53038a621cec98185aaa6b7358471f81831e2d4d66070918aa17f1a1c10990bf0ae54d5e216857d0aed427638f909ca6ab1a1c109821511e14d4e273855ca6530ed4994535183fa4062479c8f311c14586470876291df175c47747b78f6e45829a7c6090ebe0f34294851ca69b165c3cf51958d4a175c3169194a6971b04323509d8af610e484e534989d61472815c1af20554d1e1f187530a394d163a5901ca68718c43af50558bbe415280ec78920394d0647c88790ebd4cfe104835520314cf639a81b726770d6416e53398866123a99bc58922b1028606c8281014220763e4881ca61b4c343af53358ebe22ac3045333855241c41715331a1121984197532f8cca0cb446b532d8eba13e2995c8b111314ca62f4843f264f2194459532588220f12991c63b0ef94c861ea915311f621ac236531f8d461a3c25586d0a63b1d54390531b8d461cec318930121114c6611c823f052602b2864c4b921914c5e0f98648a31b23ec47c88b110f217ac3b081a323194c5638982dca6134c2447d53138b121472815c2a520560b7409f811aa62306dc34d8238919722bc465528ba51623e2987c6310bd14c3645788e2a617090411e81af041600ba984c89f0da54c1e388877ca60b1d2c187906ca607406c3c651f38d3647ca980d08f0da14bfe26884db01ca12623b5c7710ed61c8297ec029004649c297dc2bd034d4be61f483e520ba493297bc08901be02b494f80c70faf10a4362921080230044004846b017a0f5c42e87d6a5eb1afc13852f382c60da40634465a5d61eca22ec4f701ee045222cc4650ce61172225c45908961a22978c8350fbd4b4e1f8839d02264b4c1db52ef827a046a976c26b24214bae40681c10486031a974c03101b61eca28bc6130a2e0fa27fcc14301c23fe236ec41509b61b8c36e8688834b06941dd52e78e6a180a096c05b00b211ac0c183d7025a4b9642e87ec892f13dc1ce83b68923124424b52e38092011473652e18d761e7a96fc0750aa14b760378550a5b7114c26d52d981d6136296bc127001e070296ac66d0cf61182908c69d24214b4e42387e0a5a305142a852cf80f201c426c52cda4c6046c2a9873320e14b2e1fb87c0a5930a8c94952c78eaa1afc0e6861ca58b19cc343823888ab111c22a868885eb077401a804502661f0a176c2f50e260bb2961c13901ee141409552c188f6032a95fc1050e414af61518720a5771c8495cc19b03714ade0f9802920e20b6495ac5f703714ace2fc864ea563044400480a0a55f03fc08d52ad8bf20f1a955c0f902de044a954c08b01594a9e3f1812aa54b0abc01752a38dce136293ed27d0fa14a862fa83c6a53f022406f80c88f1f3fec41b878ea53b1c7438782f2a53719ac41e88fb0f1d1bde37b86fd25334224807832ea52f07bc0dc5295a15a4932949c74b05dd3fe601f8ff8a5231f0c02e87e910ba04ac00883d697e300cc01b8bf0a51f17e41e5528d89d61482945c8790ec1221e44388eaa513139c26f8b42a50f1cfc2978506a50b1f14470528381aa3bb2940c083017949fe06b8d509f1f0ffc1fc8f8ea4fb1f9c093527b806600dc01a8dd2a4f31d54311527790121efa93ac7bf24e7213431b4ab195622b443978b5c95631c9c3948ab0a4e3452429048d18e8242ac84a88d0a4df1c7c29050db880a436a936c87911f149ae0c781a6a4d32fec15f8c52a4cf0d740ff903f10720cca92cc79324af406c2d65225a44a16cc90c856524ae2e0c5d0925916d9495e2d992250f5a1d2492b52658f120aac8135263828204821a3c209068d49860a2854b24bf01cc0c542b385660d2292cc74305560d9c817820f152648bc47e87b924b2497618a925b8e960bc292cd1af173d495e1558367062a0bc292ac52b021e494e26f84faa4a30384066524f8d7a072c311524d8d7a1a22925c08b02c949263579088a48f05f46ab52258b6616042cb87970f3a48945c1524585560bc2912cb6d0f422e7c297873f0b56229443c8b590e4e1d8c1559224a4871ee42d5434585560d9c1a252418a5616aa91fc691155548f620f844296d71cec3c84b3fa4762cfc2988b6aa47714bc2958b56a473073417b52378df2197c2ab4ad995be127456c522d913a226c87288fd245909463578250a46b1af43a983e30c3548ce20b864ea46319a419b522f86c61e42916c3610f261e4433086fb066d48ae1b186af0f2548a63b6861aa44f0d548de522585f20bc2911c35d1d6d488639e88d8a43f03b40c5521d855a073a90dc35d03fe237a90cc5b30b01485e102823ca42b081413a52138e6a1c82908c2050d11483e2aa8580a41b053c905c4e10ab12aae1da85ee954b2a9424e8aaaa4130cf43905207a15a1a22902c81f10620c1a8bac73522e9480e43b88f6a4031d4c39051ff897247f621491b38d7a46ca8fdc6630aad47be044802ea3a31b0c8e84a8f8d5e2a3a1b4c36923dd47e60a78a10a3ef14b428451f58a5a13e28f9c1b70bfd47c60ac83370cd243628f7c20f20dd095605c86b104a947b63e087d0a3d7) (ReplayFast.packedGroup 6 0xb3c6ef845d28934ab47be430d80b6074401481b90bca17e47be839d077613dc173c9e91bbd0b1620583e880a30abc723805903a203d40148c5b18ba0c3402882c50e4206e42f285fb1efa0b9c280812b0fca2114a248f8700b6144c7bf839d077210ec2db85871f09512662e8c5b0e425106a248f8285cf317462d82af061a0144390802903a20b140dc85fb1efa17943988f8903b23d941738f7b1c8e016c02c80f50046511c7c194411efe512c09381831f0e3b9c6b580e1289b1224064544b805207440dc85fb1efa1794a24cf850fca211402d89a91bbe042427b83bd087616142b28f86a8830e74282812b0fca21141dd84f71352377a028cf8903b23d941738f7b1c8e07440148709020613bc0838ddf1d3605fc0288f832882511418794478a923b9c2e28f84a88b4dac0dc5441828e103c3bc854e80a3016472380f5024e1f943ed802300a20ad422e81111efa3b9ca218f8480a3016472380f5024e1f943e481d1004600a40dc869b0bfa3e14773944300a25102a21c16f28834aac678543d99e23e14955c0e706fb115c056430d855e391c02d805903a203d4011802918b6317495b8ddf061a06e41be85e50bee17e43908f7d09de041c74d817f024e1f943ed8845287e3e0c27b92ab077a3b9ca1e8cf0a87f051c3bd9440861b316c62e92b71bbe00ac15a82c5061e0c342778107255a3a6c7be943f1f06510620b854ea87f391c02c80f5005611743ec87e32586049c7bf817d1f0e102c9ed8d6a86fb0df477350f9803a006420690f8a87b10eca1dc0e7015950e60648d6aa86f10ec21e80ad19e150d627b943387863df2909c2a3242550c61d08405078550be22784d2a85b036c21e80a2a8571d74a1254298102028aa13c74f0b361212a12c3951ee5508e1f983d6a84304cc0f2941f824e0c14a0ec8350fd5506e97b8d6aa833022406f80aca82f022c401541581fe4f72965c0492595504e00c801d00f54bc600b801b00f50b46838811a858b0b441628720a5631f249584117a5e2045aa08c06f00e6154aa07c5bd08e64e121d1c3a30789503620984770a260f92835c11d20d641c2a05c457078550263a4874707d1466e024839d2335410e20a85c72085501e16281b8a80b07e43255403811a023c34452ad88224ab2a00c46b01794f2601993c8a7ff00cc09c83ff27914ff603f843d01494fee01c80e700f54fe623a84810d1121561f8839d07ae0edc4228854890b1b043cf4263890a122c344425984b2098c34453f787de01cc4258497087602b29fac50502514fce03a80770c2e19329f8c1d705fd4fbe205861722814ace20892b2a7db16d40c553eb8bee0b923dfc7bf27d320d417f53e7902a070a9f2c02d00520f1c9f1c07702394f86243913ea7bf077417f53dd8282046a9edc48907c940e60399038a7b3073c01280c68357074c0c781aaa7af12248b6400590ae1f0c00283d6a7ab1a5423153d381260964065503d81e240f29e8c25d039e009406553cf806e0fec3e153cb810602ea4d4c2d313d1269e4d989a906be269a636c6810bba178c5f480ad00e203a40dc823897d31a049e54be597ca312463682bf17d14f367fd8790a79708fc9e1823ca22b1b3c61a49e789ee279a646cbe1027230da5a4c62d16912b0615d813702212afe09880f7024d2af62ee85df157a2b043168abe9913322464683f919393116622911518a51ba63748644a7931f0c3ee8112a78f037c04480c6a78b00f401c823ea7571a0438e85dd0bc61c1c11e823926fa4eaa9dfc7c30eba4efa9e1c5dd0bc64a5a9e0c1410aa54eae16f81b898971c3c38e82f0959717742ef875d27552b1e5658ac697cb312c5f582b917c9312e15d82bd18954efe4198302a77b01d40d98120a777114c0564c4583be07646224c8988020ff464452b18fb64ac24e6c9cd0c52272a9dcc45707912fbe019803717dd4ede00d805f01594ed61679382a7674e9408d53b186124e0a62bc0890195315662a8c6b03aa315a62ac1e303b231529c9c40927254ebe0a384090aa54eb6335883d06694c6e64c86cf18cd2d4e346931a940317742ef8a00969b04f40904b0d969a189c5a94b0b961e2c343148b0a941304a48838538940b03fc08f4a01940a2824316863114014eae5638ac11597189c56553a98f9e02ea9c1c5dd0bc64e0a9d3cc710eba327a9d2c02301594e8e2f38c30a743213c3f44c0380920114601539f815a008c08e539d8e1e1c6c2ef85e10a46148423b83e6941317742ef8a090c52280a9cdc5dd0bc607cc0dc51678d220ed48b35399986213dc61b539789ce15629cac5dd0bc20f1a426c84d0f7d4e4e2ef85e10a260fa29c8c44d081a0f1287dc70f0e3a43ea9bec03b26f9283e6298bfb057a31da502c5dd0bbe28145078627141527a609f812093cf17742ef89e713d507ee0e381fa93cf27a431389e6a71f4e044dd538d881a03ac22784daa71723dc8068330a6f74dec3be538983da4a7296dc0eb25b546168c28280a70f0b94138538581d6134a9c1c1f103714e066138c1f057a2f829bfcc9319461414604537d81fe022c849537b8bba177c9bcc07700ea19229bbc4230ab54dd620a86eb01e213629b9c6a30e7642228f9c73523e5431e20590c69093212425753718f7e20d4828536f8cda19d413a488d87ea0e7427b83db0a76215c446536d85ca))) (q (q (ReplayFast.packedGroup 6 0x3a6c7c28107020a391c02c81ab1f0617140a2876b0aa506ae02c8045006601440158c5b18ba13dca1a8f7d089a0f1c7c085e50bea036c1ff87210f861ef43f4838703563d9430a875725860b147bf52e58046007407380ad208e3e0c27b8f7d24fb115c7c25047882e4f5a425c84b1dcd3e3e3e187e9024d212e6ef927d1c8e016c7a28c5b18ba3e3c74d8107020a3e14823941325ca3e0c3b5884aa5cb03bc7c080d102620114019805101ea0ffc3e187dd022a0af4a1250479bbe016c72381311e8a00cc02880f5028a050c7c18f73057a04543ee87df100e20d40d381ad24d6004c2f28f6504823dfc8638759060509061fa9046846f08dc33a82409f1f391c0988051004600740b78cf11f0a4fec07380ad08a6510c0a2814308763e047be8f831ee63e3c15e845d0fba201c42781a700260eda93ece4700b3105c7c184111efa102c7bf839d082a3e041f780730046141402c88532846417e233846b2871016e02d8e46909717142a942d3a83633c20e2cd6b289a3e1a02dc02b00b63dfc1698f7d038a0fec1fc8f831f0250347c342e7828a03bca0941c580b63dfc1698f7d0816377c09880450066014400e81c505ce01bc06887c10f963b9c9fd80ef01c233c47c093fd1ad50b9e00c94292081071602d8f7f05a63df42058ddf1f0607142f282e70be6179427b840b02620114019805101ea008c0158c5b18ba417c1de884b108a1f8c3de927d043e02b497c8501025549f6678823d01b6034c1028f81258235aa82fc023087602b4678843d1f0a410c7c042e789ee04c4022803300a20074068805d108e0ef4773806f27f603bc678843d1f01071602d8f7f05a63df42058ddf02620114019805101ea00a40dc82b5055211743ec87dd0fc620343e180d124fa417c16f86050c2e1c247b28109024e071405882e71f0d49f600c80d12082050c77343bb81b63e02059c50502620114019805101ea008c014839d09ee411c22e82b5037217941dd884b108a214c3f180b30f79411e282804500a203d401187d90fba214c3f187c301670f5c9fa80d108ce02cca1c405b80b60fc41698f7c80b7377c09880450066014402d8f83082e411c7b992e51f0e49f47c285b10a921d6483c527d803a006493e52e5882e011402880f5003a0064280812b0fd21f0c93ec0d1285201ea823c417008a014407a8147282650fc068850122e11f8609592e507b50b4e01592ac825b1d54325405b805200aca2492c30fca1f6c098888d08ba179415a81b880b304c40228051004610542088f811efa4ba49fb8cf080a300a40e8805b1c8e01447b981dd03ca3d147c487e10816105c2088f7f1f063df402c8ddf05a60ad40dc85e51119016672380511ee607947c487e108163dfc20b8f830a0a10447be839d082a3e0403981dd1e8a075c7b2805b00b203d40118c5b18ba4adc175812b1ef61fa409688571ad60f5c23380c88fc301447b981e51f1207747a281d71eca391c02d805900aa074407a802b18b631743f080ff02064adc74d87030c2a4c74121874b0eae0bac32583e91ef617942f985f91efe05fc7be839d024e1f943f488450fa60ee49e5843b1ad60994a0c823c8fc301447b981e51f1207747a281d71eca0744014802b18b631746ef92ad1efa4ebc0dc92b50bca1f840e782af208e49f43b587210eae511a93ec24300a23dcc0eb8f651c8e016402a80f50e22041c83b8e9b04d235ac0be927d2795411e0288f7300520abc0f28f891c8e016c011801d003200ac62d8c5d1f0622347bf82c522921d5c8238520911b13dc1ce92c327420eea3f0c02b00a23dcc0ee8f4503ca3e249568f7d1bbe075c7b28e4700b2181430b8f7f0fc23e0c169850505f622323f0c0511ee607747a281e51f1200a40e893af037218ec3f0854f2853051477347e180a23dcc0f28f8903ba3d1401481d1037217cc95a81d71eca008c00e801918b631748a487e1047a3b9c9ebc14527f54ebe01580511ee607747a281e51f124ab47be8ddf03ae3d9472382b505520b7c82f87030e121ccc30b81091efe0b4c7c194470a4e3e142e181a4a63b00a40e782af26391f8682d8615055e1c823b9c5f90c950b4e1ce805b00b20b4c22e84f70bca1f7442783ba85a7141402d805908ba13dc3ec87dd0fc2214c42788910a7214ec3ac82d285cf4f5c6b541a58aca1602028c023003a0064014802b18b6317415780511e8a074c0ef8f651f120ba40d2861708160b148a487210ee6461c17387ab275d0b9e62e8c5b00a23d140e98f6505d20abc01180290032007401581df1f12069430b82c522921c843b990c70bea3df42f280f51c8e016428094410255069618a80511e8a074c7b282e903be3e24011801d003200a40d28147082e50fc8a485270b6e154a0d2cf7f034a3e0a169c05b03a20e741eb83db076e181424e864b082a3e020d2c0f51c8e0164282812b0fca21143ed87c900a23d140e98f6505d2077c7c482af05a650a47be839d05ce016c02c845d09ee0692a14c0550056316c62e8411078e0f0c2fa843b20e21c846ef81071d363e1422b8cf1266705bca1442d380a23d140e98f6505d2077c7c48e4700b200ac62d8c5d056a4ccc39a82d31bbe11747be830d88220f1a028ce4700b203d401580510eaa0ba43ab8f6503b23e24a1f8f83058a3dfc282812b0fca1f6c422830d056a) (ReplayFast.packedGroup 6 0x1d2481c41c581fe3a6c723817d0062011402880f5005609047c181350f661f3c3f192810252119c28083e4816702cc7c1807300b204f40d5c5cf031502ce1f7807302263e0402c8e47008a03fc74d805101ea008c015813501663dfc2028f7d006e06ac0e285011f0e11747c741c5806e391c09a804500a203d409487e905a61f0a0d5c17d038902ce0898f8103563df47238505026a0fbc039804500a2008c05992e90ee106ae723850507de01cc011839d0356214c82f83d6835700dc7238135008a014416987b28227016409e8e4700a2007400c81ab01de3e0c03d8135082a101c7c48f7f0a0a02cc4168b4d056a50ac18383091ee502ce72380f5254d016e2de818a80b301647c482e71f06100c02d8ddf00a203d40158e47008a02cc1db8f7d09ee4f2408985010a0a3e1c7bf845d8ed6101c7c080db01ae33c46b583bd89124a7a089c113254e1f621dbc0b31c8e01647c482e71f06100c02d8ddf077a0edc77343bd808a00cc02880f5005614042828f871efe10141f2876b08ce11dc3e093c91f0221bc2959435087612ba1dbc023287a11747bf84050166391c02280591f120b9c7c1840300b6377c019805101ea00ac1de8f730286504c06880e10f7a4f246b587c9076d0ef67bf84050806014407a802b0eba14eca1a83bd1f0211347c243bd808a0ef229dc113111614ea22ec0b31c8e011402c8f8905ce3e0c201805b1bbe014407a80230056117496187e50fc61f6c0898f8506fa33c49748f81081a1134a1a445d880600cc02880f5005601cc06880e701c24b2c9e48cf11ad61f2c1dbd43500fe10ec05140b39c8e011402c8f8905ce3e0c201805b1bbe00cc02880f5076e3dfc2828ee701663df422e80d122e102ce1738f8300b23e242018ddf01663d142f3888c88bb01647c482e71f06100c02d8ddf00a200ac22e8f8121f210340a18f730eba3e142e4844d286a136c1e2853b0d921794939888e88bb008c22e877199e20df47c2445d80b23e241738f83008a100c02d805101ea0ef695392e8876f391c01183b700e6101c2028f811efa50dc16982e71f06377c27b804500b23e24201805b0066014401487c30f7a1f74422845d077a0ad42f285e703723d12169cc5b18ba036c06b82d2876f0b9c011801d003200a41db8ee70ee21d5c9384771876e1404723804500b23e241738f830806016c6ef803300a203d400e80190ee204a43f587e90fda20d43e1889101a201ec0a18f730eba14ec08783068ee3391c6ef8c5b18ba3e143b88e9b02de05f416947719c8e04148a59181070a3dec0c193591ad50ede723802b0ee20edc7c393db1ad605f40c18ee71d363dec7c285b50aca452c1b5859e8ee300ac02280591f120b9c7c1840300b6377c01980510fd21f0c7c3876b87ca11dc9ed8f8101ae35aa1dbce4700b60eda30ac6c909a10b9e1738ee68b7303ac9dd449788fe039406443b781ea049a173c05b00b23e24028801d003205140d58f810802391c02282411efe3e1c2dc82e727f601ec67880d101c24ba46b587cf08d601fc05e8183070a3dea173c14524bd09067c38409028a144c2dc854a838705bc04080db220650b20d5c41305cd016e4258dde80b3377c00e81ab00b204e402d40598356007402c805b9f06411c773405980b606ac02c8ddf00a203d4015861502261f643ee880d109e090421d927d1efa0fec24b83bd076e3dfc2f280130816431c3258f650c0a070a120cddf00b21dac0d5802b0c2a09049d246e3882a1a6c1ddc6e30c9d090602880f501a203ac9ff8f8080b706ac02c805b1e8a377c015824107763e0c30ac4f71efa3e14208940a87771d6402880f50c29090602d80590eee377c7a28f7305b60af44dd41ab84821db46ef80590ed633c40d582410ee23e0c09c83bb01ea044c3ee805100563fe497287cd27924ffc9e783f51f023df47bf85f507ca193c25d83c48f9b3e0c06d80d31f021f346b543bb80a203d41f7841507764f22972c50119e206ac02c80f51bbe09043b88f830272044c3ec87e30256391a7fcc0f50272044c3ee876b00a200ac06893ff279e3e047be85f50c9e133c1e247718ed6014407a801d003200ac20b877125423df47238131285201ec2a780d127920fc47bf85131f0d09066ef8241109704c4723424199e206ac02c8ddf01ea044c12080d101b6034c7738f811ad610541738f830f9b212c3e68f7e9097391c3ec87e325851f36011847b0191090667881ab00b203d46ef876b00b63d14028802b27920fbc120843b0f9a0feca1947cd9bbe016c7a2805919e206ac120843b0ed603d402893c907de00ac7c1943307de0fe47c082e71dcd09063b580f500a24f241f781130fbe20d43ee87cd003a00640158c5b18ba028c006808100fe3a6c6b58107020a391c39082411f06145c7bf83f31f02039403d81471ee61dee15e93de848303d402893c907de044c019802b27fe09047c08f7f08f6184c1f341ab8ed6016402d8f451bbe00cc02880f5003a00ac0d58f83027213dc7be8f8508220f0c21d844d1f02036c1ff87c30f7a1f743e4811101460af403f8f731ad63fe4773476b808a391a0d5c05900b63d146ef8f851c8e014407a813103561d6430ac77b1ee60af408887df106a0c0a0d5c4171dce17140a2855280b3016c7a28ddf18b63174425810d021e3b9c9728cf102de)) (q (ReplayFast.packedGroup 6 0xed424f930f11961b42a53c55d0cc6236298cc1b72926009c98c4a4f82a2293aa52c74511b151762eb873d28b9068615381a0a94714b427d54a18f06225c44e88d921ca199419b50878f06056420f90868343081c0d0549f8ce61a1c11f535588524d52a4ec03d007208daa4dc6c306ee191aa4cc14d02b227e2a4bc0270056058aa4ac3a5292147de39f91f6899313241e35493a39247cca48c41107852c7e347868d163d523e25c948d88521182a3cc1c502d9412634a9048a10f421ca3c548b8a5a2dc2a44c1751e11423684692a8a90f04fc957435782e239fa1a4c209054a0d5c1a4548589c2108c2ae54838c5a1b4a9aac4b9092942769aa909d069152065cf947f971a18a45cb45258c622e621a5c375069619f4292547d9bca3a840b78cf2a8f31384a3c547b8d1a18c42f55479883e1572a3bd403015951d63e7942aa8e719b433d845a8a9b0dcc2a654719cfa05cc66c546f87fe51b602e8873095d51ae39f852d0ec551a602783e1005d07ae0f581cea8cf189c5ce546584e209bc362916ca32f19f43408687232d4bd60e692f4a4731d5491c4b8b8c5a2e2aa31c23d283209baa30c23d28324852869c27121a609e2852d0a5039d517e0e782eca023404433e864691571cf4350862d0c1622ac3b0545d8f02138446b47ed8e4e1fb2a2dd355213a0d2aa2cc2ab219e058427882f7039200ba8ced09109ce467447b41f983f2102c32753158e064c528dac2072369515e0e68755258e0bbc31282f90ec151563309088a14310b42bb42a98e3e0aa4850857aa8a710e4017545189e210dc2b9508d885a42320d0c1af03414f3e984937304fa09fc47d93cf1032011c0218256a89f403419b53cfa6e623ec458930f11f221e498486310e7651243af813b279e20cc828544d8d6e162c24a544b841208e2a24c631288f4a2c9b953ad8f064eb2984c6a30d1a4dcc3189308a1bb1afc96381cd0c4a4372a21c6b9040a0a2434b827105ca08e2a20c2050d2e1a222afc1590f261e44330865f0df2157aa1fcff3258e4d8620583e4a0131a5c2199008911f1abc05c888f21114cde2759336a52f1a749b0929704794eae012820726314a569369372a3b70a6c1a791da969318c45a4507f808a41fa8cdc5df2529435e3c490d680070fd400150bf87e2466a10ac215217d48a62ef9228a65f19bc9d551958e8a4652800c7832001044e09d8112a63b230498e4c6d8cde31b2008c0d700214bf603492fca6431ab499046678cce4cba37bc65b0ded44e639591389fe319bc7f8412b826a04aa881c309220550f606c80a4a4271774909484f886e213aa07c447281d4f4607193d0a5f7077497d51898e7a46221eec58b07b95096207854e8ee707cc3b9540788fe458a9efc1f327bd4ad60f992b48f9b10bc3e653a983e2501a959c1f3256549ae0e9926aa61f1a349874be98cde2fa2964c30f259123be35588ee8a2f105c28b524f8eaa493a941c0d7250549fe06e927ea2e71d048b948dd8e82237246ac13111a9096e0f4825a917f1d2c45f428381aa0a0c9d4881a81bf037ca125439827a4aba9e9c0e327a54da6202936898af037c62b5437881e4e52970c74d25c1472639a91c8a34b10148d25075880a41d2953c2a9254d50d61449216a67b05442ad46b185460c2499e447181721ac41b1908911f6206443582570cd211c2a19c4170aa505a60fa8168a85b105437581f70c9d26a609f89a8a8570ffc06e87b2a853101c23b83ea8ee710443b949a993520b42095c50501f604aaa12c089253e506e36280c6a5231b148c541138eba0c12002c7530c41000e0248505252200140018112a81b011409a87c0a81707642f39401831e06a22ffc7310bfd4ffe07180cb27a645329fec21104d645329fbc0e508fe45b29fac67309294a3e208928ea7bf17e40dc53db82761f029e4c6970ddd4eee08d81210366504a9d7c0e323154e8607584532551468e8d18644a67719b433e8238a5cb1d2429352dd81ca032a81ec1f720794b0e04c80970d114afe07784da88f311e41f352a7854e00ba950c47f01ca134a940c6b7085249f634a8688a4e723c40af802ea4bf038c7fa5181883610fa881c2a3267543e620383e6a0bf1f3c3f180bd0012049a13bc07325b909be13b867d04dd41762eb86a10f75411e47f87929ff30db41784f8f8e6241ea7c3c5770af213ac2d14d959b3e14146ca4f81870a12127bfc69d08b53df63d085a29ef70e141784f6589e615ca62ec7570a45223e447818498b717842ee8077078d2ace81a88c2937703848b6489189d6165c2b9488f8ffe23f2446c71105e1222e184906c909f009c01584f102c615e2425c70b05e120d61a78330901b0e5c37747ed8e8a14b48ca47dd8f161eb23e6c0a90eef082c04d47718d66186a3b5c3950ef914ee35986ee88bb0f543148794876f124486d943120ba1af424a42e78eba0af455942d3a83a049a0e2c107257d01467c3805100ea01c40e28ee68483087c34441c5a7da3e12089c7e9025502ce0c781c080b3115405640519dce01640818101003a00ac62d8c5d027a044c7c080b328264fec678805108020fe41ff83f31f123df47c18f7f2542145c390405181fe3a6c72380e11ad605f4040803101a20114081810100a2316c62e81c51efe50043e88f850f8204cc09a8f731f0626a42e293c10e42) (q (ReplayFast.packedGroup 6 0x5441a7875b0aba19a4331903b06692e06147826e9663541458d8abb0f8e2e1c393875906c20d8c57a8a8b219e28144fe810f1c2a2cc42a48b630a5a384c2b28e10966325e4867815f12ee0584849820f05561cec3ac875709d6499439b901d1662551c47d88f9117621e4a2b8b81217a434c17786b905f253445c150bd92f2433c0af897702c2424c3c481bb0392536484f8b830d2642f280ed01d2a6938565c38581241a385444d859f0b4223f485a9212aa0b541499f8af4a41b27f49068b72aa0b2c6c55d87c7170e1cec5bfc9fd14a2556c80791da96371f1c5c3873b0e4e0ad4151830913fa2c6c1ad836706da2bd45458a510d5e07fc0a69557211223e447b888310f2403419b86ff0d622dfc9e78b832a0a2d8c296900b0a0e189431483cd17021d543b8550594a22a2c5c387572266552a58dc7c7170e46dc57a8b1b06c2294287ed0fd11f1484e86a8b80963729448db8af513fa0ad43e38b870e761c9c0a6955724262a2c35781ff211223ec47c88f71162214443c900d066e1bfc3588b7f279e2e0c4478b3122662d8ca359505265a2c6a899d0170b2a44cc2c352138f8e2e1c8db8af52aae0c24151873b0e4e556c47d88f9117621e4a2b8b8124261ac45b18b7f0c52402aaabd52316e5552eaab8b30a4271e1c15184eb0eae484c177954b16fd556e3c88b86aab319f411e5557817243cc47655558d2e08eaaa9c1c905dd554638f92a5086e15eaaa7c69d2a9b0a1c11d5453a8a2514c2b9501d841e1d5c2758787203a52e434c8736aa9706eca9e55498392434aaa3c6ad0f1954f631488dcaa771a5c11e54d7850e08f494f9214a27b0a5434b90f1040a54ea306c6a90c19221e1af92488f8f4cfc3e347ed91ea0c4417847c786de1d4439387590f8e54c457a89fd16621e8c5c1913d0a922d8c3f6852d14a2221c0a68a8b06ba02e475b917d1b0944f63a8953116621a944fe8af50b2e54f49a6913d25c22a2c33d8abb170207fca9b834f05361cf4316814b066a20f441d88bb10f2535c30454e583c24dc289ec75111151f1e89e8b7315ea27f4270815129ca2aec1a7810f24161d6e14d8727112e227444d88511056439427d82c1066a1d6c33287c6a9cb2dcc57a89fd02a21d443d18b830b021d64151830905de53942a48b630a5a059c76554e583762dcc57a89fd02a21604a138b3102ce2944a728eb911320d7445d8a8b29b207345c055458e7e14b426f888310f2141c8d4900aaa2f08dc34d81b8910f1cfc29684df258e545c31288870a0d550e8b1954186ba02e46c2553f840a0a1c97a4887910e402a3f6cb8316622d8c3f68b80a7a307a49e84aa981c20322551caa9154554f62cb949aa54b0ab4952553ba53e08f255cc687086e10e49e2802e95532ae424f8aa8858f0b1c39055398a4e10248a0553789d6165c2bd55358b0e405aa99c6c3269954c62cc8484a69b1d3c9a65097a12e3ffaa97c639246954b614f829d0f5e20040d3552b82b248b42ac5461840a1a5c1449460a3f7236485191faaa531adc25d86ee8def1dfc37b55279ff64dca998c1e7039d1c063c386b920951bde37b870111b2439447c93308def199437b5525815e095aa91c159245a482aa90c4d72415547e0ac922d299d42f635c90bc814b01fc06980a4a8831ae4a20551d881e154a276c5210a3e13b41f3551b8f0a1b0c8255267829a499aa82c4bb2a0944ce25d9132aa3318e4377548d8d2a12eca465517879a0f547f98b80aa2b12ec214845e99a305d466847b7894a1edc89154ada866105ca5655138d76186a942c73f250a402a1e5c40f079523164629180912712744498ffea2cb1c9c1da9165296d54460708ff4a273138489c550f80be00baa51c4df294547de26f91f6aa17081490a90d3253e542aa86d0d30392427aa85c197047554262168460aa0f13bc084532da24a0ed499652218bae4882a77c52d201653bc27c550588521adc34a852d28d6402c27c84fb05f218941d7810b2792117c114822505b544ce21486b70d2a123c899936908be02a405580c6899311842648462aa0719fc39042a9854e0aa2a80c6bd0c3553fe9538720a9fb137ca5254fb886615da4fdc159029a27eaa7cc5410e924a32a7bc74b0e660c3c3be53078e124c1aa7ac4010f8153ce0b78ce6a9e31b1424a54ef8c4a0ebc2fe54ed8e8e186aa75c13709f51c4e38587130ef953a60be8da0a9cf20843f454e582a2521227ac75f09ea4c3aa6bc75f079a535aa5dc837217613840a894baa9af14a4a6b54e3809a013c31154e18d0e08eaa6fc1c110261fa2a41c6a12905537603c81ce8883107c22054db832e073aa6cc6a10c5a1cf430554d78e9e4d22a6ad4d50b96171c79954d59fd6174479d54d381f20442a68c62d0e7a1d821a5c2ab069540461ba9010a99f0564a4254a58bae5292a66d071023d205640a87b4a99710cc2c58576a993127c8c054c7838a058a82ed05d1191531608584faa987197c2ae532789ee3cda91ed3272479530699d86eea97f13ac390500b8e4e402aa5ec7550c4152ee2ae8669066551ae393946aa3eb137c8fa545d8e4e5172a54c6a5295152e636284330d1152de1da930ea96b022c0b554b3839a0bbaa58c755039a0bca0fcd2c703f23fca805c73f201552be03b94ad80ea193aa55c68d0c621b42a54c49f0da1232e35286310d1a) (ReplayFast.packedGroup 6 0x361c1bf82f28bdf577c8a988f910a223ec45884df166a2e5434687230e0613fc2f7810b0346222c184837905b5061e3a1861b0c421afc0dd8a9708e20d8c05c8505030d217e351868d0efe17541da849f08365324462885f10ca3fec43388d321aa11b41228b99079a3fcc54b53518d462cd439a87330e121c0c9a888fb116254842c5901522b22c941da91250c4a189c5cc86bd0c364da42e58f22aa431ccc59d53518e661e343a18b3b0e664d448ff8b6ea6a343543998b98972b1ccc5cf47dd8fba577a548d5df0e661f74aef873315222d6c8db8aff172a2e643a08a6302b20d84a909088972b1ccc9a891b715fe2a44aef94b30a7e2a5c5b7874314c60d7c84488f7201a428c800453f8d7a1cd439987090e06163c9a383e30a7e4682548d5df0e661aa435186af172a52cc548548586be1e4a9a8c73316b6577c59a85d50e662e7c59d868d2bce2bfc1a984230d4a4d44a42814b06914d463bf889926a219aaaf3c7332a3e298aaf2c6a30f25578e31388eeabbf2d9caef55c7ab8e2bfaaf0c7a51709577e3998ba2abbb1bfc19b55dba17620dc80055d9886615eaa59c30906da52caaebc42d0af5575622f8586aba70dbc97054b38e161c0ca5955d1817206ec47655cf8092011c30655c786ce222aa91c7a50f8d46662be9024971f1ae414786ee966b1cd459a8b9316cf1c0c5a7c36f11152cd639a95cf151a1abc3998b8f169e2cd498187c6966b1cd452b8735236e2bdcae38b93169e2cd4a918b74966b1eac39a8733171e2d3cae391b715ee0c24ae78a8d03fe2e4c3578b350b1610cc1b08a07029a1cec3858703171a4dcc47d88f911ee206445d8883201a0cdc37f82f30376095ca6c80af17121af48ff849916ce0f348cc55cf8e063f2e1b6888a966b1cd459a95cf151a1ccc5c795c7172646dc57b836106da0c24a8a8359050e44f41cc8b890c8a2e342e5862d1f95573e39a8733171e571c5c9873b236e2bdc38587032b9b02e447681bb2b970c2417955c78e6a1e2cae3528ba36e2bfa5abd26d20152d4639d928b28ad2d2e06e94e496932d2c5ab862916a12c365a48b0cab932d645ad8631169d571e3d28b92909b18b43138b8e8c6b213431a55c5a8ae570e2559034ab833ffc995923eab7f1b0424755bd88120fa2980c09102c5230e3519301118556ee14a953aa8f34b0ca3c55b98f461682814c49d20514bfe1d6840d25fd52e610694b8a5af10b4a9b440f8fce204496b4169881e00fc02580e302d156de09e9052a39704e407c91caab6b189430055b3885212ec22d55b1804601bc08e51c3841e470a8a2c4e7228956be20f855aaab71ae410282892ab609caa8cc41f0cd5157e1b0855e95571cac555504b8f0e412aa5cc787297141263c39048a89b130ca26411383ca044a008c3f300214bf603092fc8d271a4ca8c531186b24c42a9fc7432ad548063c39200aa2b0db4a9f523f8e5648fa306c7410c1953e62c494f8a7531a54a8a51258e5644920cdc19b275111960238464a31b1c948c651bb8e5246eaad6c6250c52186c5ce5579850e55e2ad5c0710c9d544e3a69512ab5312ec24755a78d66569614a86eeab472a4c52f90b11671218643085a8ab3f0ed4acf55a180de134a8ffc58909d610cc80b93470b8246ca3d7c7af23fd231620d88c4ab3f12748c0559d8d4a1294368559b94b618b452f432f83fe0cbaa55c6a5094a52aaab7c7532add566614493c8ab2f0e841e25231a01a428c91855958a5e2d02ac9c6b709255646255868f0da9563e35186d0903b2074140558d8f0e177c35f904aab17129459155198d665462ac4c6b30c7217f422686eea40f1adc9034a09826a282241ac151106948c6918855cab0f065c9ef55858baa1a44abe5583886656062c5857aaaff19ec231557d8f061abc0ff866a8b5b12ac2d653438e4a4d0a550c4ab154155ee39286910bd555e61028238aaef1b1490a455fa2aa403c2af5575840a1ae41448270a987439447f883f1136139ca619088aae7127c59451cba3960452ab8c62d11dd55be1f18526aadb1adc34a84bb071a1bbaab5c6ad211155a61a78a68a857085c1138688a3ff1b4c368942b0ebd42662c791fe877f1a6484c802f077e116aa50c7272941435e2b890d6a403177c90042c1821e0d3c1605563803a558aab3c6b32a8955960a795210f19528e39394a2a1c31b0c870556380c20472ab0c14303154c461439310a40313ac900555f89ea4dcaaaec02902c546a620d86d1235211b2a9ac4eb0af654d4839555ba83208eaaabc841066d552e3d7942aaa6b10b42c35311840a4c42986c631261a4c3a641c4df0a5a320c46c51778e4e45da45ed17d1b11135e45e84d7212154163519090a3f71e043c688f923f623daa80c13d03154a1639384df250953be1ae88daa94f1d54a8054a189be53baa1dc08b287546de1b391b6a8af1a8c9c5c73b0f194a661af9372a4cb1ab481d52138d661d54aa247c58e7e1f12906c35f0d5e07fc94c50d389d6499285ed2c302c540ee0a68361271642223e2c72709be14b43e290f6a03b236444b855689eb18c42ea873b0efe1c9c47d88f9116221e427a88d896ff0a8c18482ee966305643c1921b2942529c41d4b1ba69a19ec44847c78f8e2e1c39d8b1b15762cc41ad836716fe2bd2598cb3114a13856381931c8eb7138408787270536))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c07f8162864f52cc59082870d3a0d6411c432381861cec59a870313720db4a598b7f141a06ec31486a90c1642548444251830a030c05884710f8e1cec59a85d50e121abc0ff835f211223ec47b900d0666052c128814d293246644e986912b0a110c20c958113c1094659a80c3030a1cec1af86af211223dc0ff900d0666052c47d88b1016211c43e38709136240b45269199146252dc31a4185818602c423887c70f562cd40618471030a14d421080c308e2061429a8537166a02c43e383230ffe217c47c853f11062db409191f6830b14dc59a80c308e202c43e383230e761cd439982b50e461c2c381818504a20c9c18487ff11f623e4458888310be52cc29f8a9316da137c28383cd05e606ec47680af01722ce435e91a10c3612fc3128493224a10a4591485f8ffe23e443c80c30e761cd4391947f0ebd094629b8b35018611c405887c706461c2c381930906121ffc47d88bb04a22e5c879953c84a32cd4061847101621f1c191930906121cec385870329662a4c0ff90f304a1061629b8b35018611c405887c706461cec39a87090e0614a4296818526122db43ff88fb0a7e22c445d8b9728fe4494354860916460f3499b851d16f2163ca8f8b388fff030c39d9089245e1aa454994b3172d061606184710a5a1c8c15a8b3501621f1c191832716da14dc39d879111f623e445d88790a7e2e5c8c49173030914fe47b90a311f62cd4a59853f15262ce4a678b79266e2c8c20d9584830b23f43ff88fb116214b45b6898d131214cc3ae9051224a20cc59187c3266e03545bc815903090c9e39d86a32abe51245a9832703c2414406e93cf100f20cc41082808a6f2cd4061847101621f1c191873b056a1c8c48d891f0f7614dc52f47bb818602c4238850b8f561f1a191c32306c2142c31ac7ab14bd14de210930928922d4c29985351695142e27a945688e3290c8db8ae506c2030c4ab895b0e762cd415a872308e22d64210930928922d4c09d83ff169511c605887ab168d108639d945724da4d0a058d1b70f76108431a88f7201a23e443c888311f6227c59a87350e662b94403885f16aa02c435986bd16b25724594868d2b3902c60ff836101861cec38180b10c4a187430d81bb079a23b42388b29246a2d04297850b0a0e05f4aee40b183fe0d844ab895b01861cec15a87230ec21d7c17c813b0a6e21940dd825111da0784058937090cb1c2c38182f290bf108431a88fb11f221e445d80c3166a1c2c381953d231206ec17c82f2900f22ec0618b350e161c0c53e880716aa54f48c481bb05f20db41774807a96629f23ddc0c3084218d429891be8c6b030c39d90d50f2248ac1b08af9296629b2210c42111fa1ee40618a4309ff14c42d5442181861cec86a878d0d5e296ca598a1e883b1d0c4f742d78a56494a144c35d0665061e07492a881871ccc0618ba30f46061a061c70301860d6c44540c38e664a2c39982d7152e1c2c3818a63083a2dbc3a180c32b9a2cea061c73305ae2a5c531841d16de1d0c91780c305122dec47c885116b610842be91c1170910860c384bb085a1a543998b5b0e461c2480a845b170a0ebc31a42898e660b5c54b8a6316b60a242108a14883b1ccc39a818705120b5c0618a63152e2d6c50a814d08422dec20e8b3b111e40fc37d944f0ff910860a6920b113a226c87288fd11be1bec917441da66e44ca061c73314c60c8416b8a970d5e0a245ad8999132a265c4cd8187166a175415a87230e062c94348908716f613fc59d8433083a2dbc80b85952026161ca26918b0186058c01485c324e110763bf85d50e86137c91788fb11f222c4ac288d9247e4494210841d03be54b231ac4df0c6913fe20d9585087f23ec91542d78e66298c399843f16760da457f818705ae2d6c383951f0e022dea21fc7050e0e1f5c16bc733166a2d6c1448b25087e13fc59d81871332265436487230e0e1c1416b8b7b0866510231ac52b09f113fe348877f0baa1ab420d87bb0cd622b447d9125211218943a092c71731110e3bf86ad08364a6a21fc73306d22bfc1b08a6285af107c2708691076a1dfc2ea95c11ffe44e444c88971162218c3358851224a110c21f86a909fe077c20080db027218d2144c359030e1ccc4038a9705121c1438394410d721a5c5ad82d716f61384334865903fa2cd43918239047a068c04e885f164a111c9e486250aae4cac2f5485f876a48f491f48078e6607fc57f834902962d6c16b8b7b09c219a4531855d113623f491542d78e661c0cae387050e0e061c39981ff152e510421c82890e021a5c35c81fd0e6a201c16b955b047602b40e381cd00e603ac32593c8900f1ccc0c381fd03fe2a5c38386970e0a51045ad8b350e022c941da82890cd21964962823d0346027455588b310ca110a3eec8071065061e399818716b517be3138a5883f314ac5b741878e661f74548873316f6577c5ca9351166a1ccc42f8b25266e2dbc8a988fb1176061caf18b98830f577c5ca93510e662cd442f8b25266e2dbc8a988fd0ffe23e444188fb113e137c3a187090afa40940a58a6322b210b4351868d0e0617bc1d781f9079a219c28481870c4a1b4424d8f7e90cf0f3453184670a0a3fcc54b917d017216dc6ce41f9abbe1d0c39987350e16219c0fc94b090cf1ccc53184672bbe1c2c3818a9722fa11c41b180b90376) (ReplayFast.packedGroup 6 0x15fa3d7d0a326ed1cd63608498866f139ca619231066e23dca2a4733a156425446e4705880e0fa237bc7432111141e3a285068c6b021c3c3867f087253fa30ec7872a0615ea305c4df0e861bda285d0d10f0e15d42bc8433086e10e42d192a50a1517a627091b08a7f166ca4d428983fe0a2229ac0eb208514ce2ef85dd0c950e9e311861d074e4d8227cc20509f1142e3a887208a0f1aac44244fb8e5e043c16142b3823e281415944f98d86438a27ac787297d0a2e1b6827105160c4c17644cd8dfe1be41af8841221512be7f981cd091209ba1d9c087007a00ec17043b1810e0b744d482e285b310a4ad442518f46297a0c8d16913c105e631488ee810f2d9c043417782b2108c81f87fd214640342ae86ff2215027639f83d50d560ec2043c09d010e2d7a086c73f2225030e34b9434813b0b6404380c3166a175415a8723013a2e844d1899f0d1a05e489d8b7d021a14cc29a81770d4a108c28388991162227c33585eb0da61b440c881db09e905de04380c3021a14b45b885350a6614a412885a7166a02745d0868d133e268c16c87230e121c0c59e858f268e14745ce83cd0e7a1a8430488b7117222ec45788cd11d252dc2f586d30da246240ee80dd28d9043612885a7010e05e45be84e12276299c4cf89a3013a2e8416c80c3166a0ad43918a19029e459459384cd167a05dc08688e920164d0c5b8873d21322e72086c68d0baa22c42f485eb076604320bbc4e10cbe1a842ae8b9d112e426443c900b16e1043644f814f09c21b4c36881db01ba12bc437886d100a1f043e48191021a19ac27d842710fe50f43fc8176899b2df4270913b0d1a267c4d185d5056a1a942119123099a226444b87651162227c33588510bd217ac36986d103220f2c1d981dd09eb129c93b44cd91c6428c283417982f2094604e87330f5905e60bc8b35013a021c5d0868d05b2030c39187090afa4cdc80a8b71167a14b439f900b0d4a4c3447483af113e1b4424d869d09e905e659a809d010e2e8416c80c30e6a1ccc3918b27224a0ed40bc88cb11621f1c59e88e90b16402c5b8825123fe19147ee419183b606440d343cb8a6a53ac3b2409d810e030c3918b3505b2027459381790a150c9e03880c684a31cd49b483cb04a105e689288b111d214c489a86f922cd027604383270a7e13e41d784cd013a12ec59e80c30f8e126c0c285a911421fec0438a19010e299c104820516062a6c0a6903e813b021c53380c30a7e13e41d784cd030a1f1c19386870d2a0b64391845f013a1d7c92188ea813b1f1c50c81850df216ac45288a310a221e43fa84fb0eca042c17c809d043e0b6a04ec09d069a05e40a68353160513e606187ab030a1f1c19380870e46299c0fe8209040a2c0c54d8a1906ba053486f900d10ee0cdc37f84f88a6f1cf49a74327810e14dc38387052502021c06190490d3e1acc19387c7173a0c243054327810e030c59a9337167a2e741938b708c17030c39e82d90e161c0c89a88e9117643cc30544cd8d2a133427a453f810e14de53380c316fa1eac27087c7030a45a450c4507a2462df227ac42d0afa116a238c73f239d0b66061808716be141c0c287c70e062cd43188ba10c522e7416c8b712ace22942d542d98e12021c59a80c30c522e7438184f516be141c3e386250c622e8439a9369030a14dc5be853f167a18d4238910f0e0e1acc824869507c2299c3d785130f76409416c86952b4d0b6634a80871342269437684530e161c241ac88cf26160b6408447bb885a15942318fd70bce087c7b047af833a10b44d089a50af6052c04b92730b562c0c45087fb207e073454d4635810e2d7c59a86912b3e1274430453f8186021c5af81850d662cd4381923516e21cfc31a91ab164d14de38186b3010e2d7c0618b350a7e2cf491a8b710a6e11c431ac6950976569a29fc6b32246224c85d847111421a542d4849b2b4914de296873f2355141e0618b350c62021c3d58ba089eb18a43188ba1173a1accad64471810e2d9c59344438e76110a0c9c193215511761af8a1e88874a549a143b18c524cd21b4d3e90fd50a8685d91ac832744ac8bb41858a621f1a07ec41f233902c6ab98b10810f1eec238844309c20614061873b166a1c8c058893d12722beca2b868d0d4618c421084f516a223ec47c88f70a6a22c444f887921464c3c2f5920b0aae0ec40ee8193010e03f43d740b181861cec1b484710886061406180b1166a1c8c47b90a3241613842ab865f0cae175439d877f11f2236407e91231ffe23ec44f88b1056a0a848fc8a5e854318c421086d10da617ac29980dd095e064c150886e86d3515c3c88a5f06c60da454944438e462cd4061847101621f1c0c287bb236e2bec57794570c62108427a8b5111f623e429686ff11622144575932d266e2b6a193c52d09be1172191c3df091d094638487032625061606180b108e21f1c39d8b350e0609440c28a1f06da52cc5bf8a5b037618a4354860b117223e4a2b8634830b0d840c28b6b01850616061825106c20c8c0a68185016211c43e388fb11ee22c445d900d0666455419881fd0cb2080c1938b35018618c422187ab1525110e0618b350c621cd4a5987ab28fd0c9e0618321166a0ad439191250bd217ac01b83b103460c9cae7953d03a654b2193c70906120c9c5438a730d3a0d6411f91990152)) (q (ReplayFast.packedGroup 6 0x2442324ac78596029c4edc6810cde08ea4ecc43b07911f768b2870f0e3a0bda165d41908ae30e2053cc410596309c0f291f9186a100438785dd0bc21c1ca1b8c370efa04ec3ae87dd2266089411189fb175a30ac1e49369181a036c21d8c3302e6012405347dd8cee19bc5b386ef173d0b2e62091f9186a07c49c193b5056a0b2c5f09437186e04e461c87dd08ae50623eec03318561004340866f175a08f406d817525621f748b08c20901b0b549cd462b8bbe2b1c55e451d9862147431589d918624e5420685df08ce41d42f085dd061a276ca1b876b8e1e1c1c406876b1401276e64e846b192927662ef846720ea30cc2358b328c5714743158c3123f230c42ee85e1061a02bc33b867f23fe124c64a85dd0bbe276c4ec86270c5227743d389de8c5714740578c310cee19fc2ee85df079a18ac5998b3723f2124c64e89db13b2189c40689dc93af17742ef89d6992717348f74b5387ea4f6a599d1f91869275e375914e8c570f3428e80af0cee19fc24d84930c5630c4a1b8c37079a1c3c38d8bfd0a4614144eb462b8a3a18aa595c46123bd18ae61883cd0cfe19dc057849b09260f34387871b286e148c4eb937f239e327c2828c048a3b30c4599851d0c5630e42ee85e1277118ae6068043015e1c3c33b867f0bba17843838bad006240ac0698173286e30e46158c37222647fc1669061186a124c61983c9061a309c3be846b0876310409d875d0c5514760578c310cee19fc87a8b53286e444c8ff84930a3a4e5485c85a70b6a4dfc6498b2a8a3b47fca1b870f0e3614748e7c5b5239d2ed61c7923102e205bc5da5231974e05cc5f551ff8bba4da2406c6770cde203287ad1ff21ea30c28ffcc310bba17849dc8ca4a3bf17742f083c896672ccc8ff8c3123be32928ffcc3123fe2d4e5a99394a3ff02bc61886770cfe177c889849520ea47fc649cc9b08d6324a8ffcc31286e177c83a871b0e1e14749bf8b2c9657172c59551df8bba1784045845723be0df28fcc40d272947be0a2818a966730c487a8b32a39f42e49ca50f5a72a16fc85c4b378bba17841864b339872159490c462b8bba177c59b8b330c4e18ac87a51b18b66160a8d6c0fb025146ae02591eea343104c2a5519f81ce062a141c24b050546762298586a31305042098550a2ef104c9e05171808a07848b849cd8bba177c4e64813902620ca8b4c6e70c89459e01192eea27301d495749fb809627ea645c5df0bc21c12618cc312272172c6455139a2721c3c38e838523c20bbc7fcc8c10e1e1c747fc516583d2458612e88c0a2ab238c3af477b826e1dea8a8c35927350986130918aa2730e5461847dd808e07643de430386061f740d351338e3a1c1c11182df278544ae3148627173d44962ee85df0f521eac3224a4f97fa05f45e449fb8076178c2f0809101fe00ba4d9c9fb149e26ca890cad3222b28641a78b02a21f443c61951138bba17849c8510f9842181c62050f38bbe17841f4859507cd2ede5db8bbd09ee2e9a871d4130235409e9cc8be0859b0b344f44c5fa04e31021bdcc5f18c90a3e1478389051e0c249c1908306f5437e9c18238a1071a043379082a19b01cc26580aca197178c2f080672a1d421e0f681cea05744845f04fdd80e601c42994c4783ba0784623428f851e40ac8438fdca1770d9c17850878e3a1c3c1ad82f09fbb3f5c1bc8c86851f1c74387837b051e1a047ee90498cde08e2821c70f0e0e1b9c3be502d91824a727f2c8c105dd0a5e387871d051f0a5c14788c11fc93f762ee929d1fba0b92815c37b0bba2e4c2ef8b9d0c521e9c5d1425b8e1e1c742ef85e305e2096c94e5027a746307a1bdc5dd0bbe2e841bd9019a8ce2e4a5c5c07502410dee1bd870f0e3a0bc41b38b0306f240645c58c81069e28625c5cb8b20330dec7eb4b8b97160d645694b8b86f61c3c38e85df0bc61c1c56982dd03662e2c14381cf1fc92e2e3409019160632041bd90fb0e1e1c742ef85e3265e30741928c8706da073c179437b86122b4c1c485df0bba0c543228ba117160c249c18681203232049348c810d0219bc11c823f134a2c0c1bd937d190e0c9460e4fe587060bba7eec3090e1e1a0438e866f0bbe178c178929d06da0de479281ce9faf1c3c38e82f1253a0db45cd4c6b86f20bc262fcbe709ee317a5cdc1ed11812e4603980710c912e2e2ef8b8b0c62189c5cd4b8b8bba177c5c58b90972b4c6c6544b67988244546114b5d989e179c6454b538cfe177433785e1081a11841e44b5183c245425a5cbdf190e092c6354b35a8222c8620984d895a3285c568810f16b92aae5698a19021e2d7a306c523079a435484a860c95231f1c5c24a7d805a072c1f34a738cda4fd24c6c73b0e4e0614150916093134a94813493d9fd636842358fe491d312e4248473588661cd2466c6b7009e012c21490ca91970de417648c588364c8245bc73d219922ce356938a915f1aec3a694e291473ca42358f3091433cfc3038f2a91271adc21987870dde497c249463d8c7a53b2447c69b03624eaa442d4f9173d21fe027852690db467c3de48678d3a4322432d0930f0e021c39084f1205600ba430c361245e403c885485f815a1a5ca0148418852113c1d08492906b3ea468281751c091ffea9b867b26991ff636087fb86de191a3fcc29b10691fd625f85d28f771d0c924457f8aca) (ReplayFast.packedGroup 6 0x2e9688b898a96cb13fc4cb873b12b2163c2c4895112e21ab484b4b37a00e406c4594b33855648e2396c5d50e592c4e6e28ce502de3a2a3eec3550fb92b2e0be8e3e94fb3b5c15f8ef693c73a0c9238e3289ff13fc3d089a09323371ca798e8c93073c849938dc692cb1cc48e344ff89fe268249bc74f251913fe27f89968ecb0f5484044ff8f46262c4ac952312b21d9445284fe8ecb256443c87650e7b1cf431691348ecb14c439387650c4a249e96389828ecb0ddc3b282f91306216e0e682ec90031d5c04382a309e91f861b981628fbb0a1ca4e46478b9e3b2a1d9c2a306120eca13cc04d00961a1c33d82788917039440042658916333c13280471c8a4b8c34e86970d36216c73c87e1080e191c73887dd12891f86132869b0d2e1a740218d3925c6565c73489271ce203943f04927a5c6011c72282650d2e1a6c42d8e790d3a122c66787dd087a251242dc1ed0816185c3244647880e1014738843d1cd1122e0218d3928321a74132426b880a565a132c0431a72011c72292e31816302424580730c8e099413580c510b61a22323c0431a72122c0388073008e39149718c0b1812278c0218d390916038c0238e450c8e0394738807125c619f40ce81cf0c2e39e437787dd124e0d9c1b791b9126e26441f188ed0e862592323c647008634e4245807100e6011c72292e3181630244f1c26314fa073c30c8095019d191e0218d390916038c73180e51ce201c40238e4525c6302433e8687033a191c0e786171cf21bbc3ee892713220d7c82b89368917010c69c80471c8a4b8c6058c0913c62b2c2458ff48fbb1f743678e4a9597032c01380250126025430c94dd07cd278e0218d39008e39149718c0b181209949fe82630191216e9f792c72281215604986889003101c3f0c47b09a91f761cb8e3e8d231b3c20091788a73498c04382d087b70af46ff42e78d224ca2130c5872bae1602007c261001e1c3c38e8f7a84c30e54007405b98ce03545ed400f81a2016c0078c3501ae03745e48c2304c21f72007c00f00b6027e9d08c3880b7003c05383af013e0b9c02d8bc901aa308c11289d718be303452785dd14ad0dee23b8aca85cf027c00780230b7230e204fc00f0e361c7461a80d701ba2f24611808900b60894084809f183e4594610818f00aa034415a880124d5027e4f4825a80b700e42f185e12355003e02d80d905ce14e458981431916003c6308c0101b231942828c2301a2540406c80d3179e034405383af17ce0dec4f1816f013e304442a846722d9003e12d805b01a6003c8b283911791003e12d8b1313ae14e40a18c8b00a6015c02a80a716660e4461b8c21221e30cc1ce850507b61f8442d800f27cd2cce12d839117f9050e387871b0286148a589cb1300b514e602d85391627036c61a80d9072e318a29cc2e701a247bc29c488988fe4b3a29cc41305ce016c06c80d301a22f246118c3d08fe1bb426c42e780b60b9c29c85cd0b8230e229cc0db0b9e30d2173c05b01b61c3c38d82e70a4614842c78acb0b7e30d2173c05b05ce2ccc4448b130a722ff42e48c04962730dc2e48c9e9113029c1d7867f0cde171c23145398b4e0364069805300ae029c2ee85df0ba22f246118c3313ae45941ce8505221e0f6c5898b6510a60ed444485389667016c06d8c35193216d464d42e780b6034c06d85df0bc2322c1f68bd70912326a02dc05b17822ccc5d64143880e4e7202dc05b1772177c2f08bc105ce322c0a183ec85cf016c5dc8bc127262eb42ef85e121720f9c9ce814389122eec06b8ba480b72eb45e0805b177603745d8814305ce2cce2da8bbe8287050c12d42e7975a03440c5405b97822eb41738ba500b6014c06885bd27ee2eac599843b23de2ea45d380f7014e0ebc5db8bb525a52cce2de90b925410b9e5e0805b17522eb406b80d517762ec459982e7166e2efa173c9d717862e9c387871d0e0e01dc0a18145273a44cc5d982e10efa2ef41738bae966f2eb406893ec9667035c5dd8bc1175a16f42808505177a05148d0405b80b62eec06e8bb1072e2eb202dcbad01a22f0409e805a90034bac4004b2b870e20bc17f4acb8bbe178487c49d7882a275a563c39d07ad2b16a6f8126957b17742ef9168941317742f181d103b606e462749d987ee1f0a460c467017d18ae2ee85df0c5614ca3e5c1e303b6078462993b518ed18ae82186488a3b07444608c4482d31c3c38e85df0bc6073c13482f0814f30c405381690a3a18aa3b5c47f2b721362315cc5b01c219dc33f85dd031617442df862b26d2123a315c67f0cde4a7c595451d814e30c41c783970d02177433785e1277208f2232c68120910f262ef8abd0c5644ac3188ac482d305a4053851d18620f245ed943722262f645e28bdf0e1e19dc38e866f0e0e0e3c1cb839517a60b7c3778bd10efa0aec56543c997b650dc5ef85dd0bc2444c9dc9439174a2f1c3b58173071e2f4a165c0fb141105a659b8c30814f147461885dd0bc22f2418691f91882029c60f81df006a30d42008169286e30dc1658c2301ba0f24a068bfc879327ec60687cb187217742f093b907922eb421d808128790b2e1c9825a82d3310461a840117c20b2c5d680db158e119409b8139184e05a461b4465814e307c8b28c21031e011c62081df006a17742f087bd0f92119460689d9266511968b28c2101c6))) (q (q (ReplayFast.packedGroup 6 0xd74598494d840a535a4a4c0252a1524b6102946292534b0c82749238cea465a488c69b2631243e34a958891530d8c45442c185360b023adc7810eb524363398ab892171ceca234003826a000a480c037217d228e34794c887a30814870411181ee04421d2c3a50619093604393ea837f0ddc3619214837b1cbc92a4123802e058433d84332a1902de0a68288800b25e405b8123000a435447e87b912da49044ae4005800a048c027804b0922167c21984930d7a2612092c159245a4362091c005202e228c49040b7800a02dc80b890a816f243433d804b009e00143fe80b71292116c35b86bd0246248c025806100be013400e801b031644bc45f8162824725bc4c3899312f601840318065133a40142a8862d0a5e3fba05bc005121a1af44c386b713261b144968901124625ec255824d202e25bc027804d0082012c7378f6f1fbe36640918125037e06f41e883d3016e407a126c005121a1adc4c9868f12f612ac35e89870d8a24b434f804b009e01344b98781083e3dbc7ef8d990c0e093482e86d0921b012c0278005092610cc485c9231147018402f804b031644b489747fd8cda19cc2494005800a255449188a3000a013c485897b12aa12944c9863d130e248c486804d009624a42d187fd12d6364c6b487750c0e368a485c00512aa248c030804b00ca26744af8553030a1ff46ce4005800a2534010806512a6262c488897712160f1424e890f076a3f4a4c5c95300c2017c025818b0ffa357a4bfc1831c7125de486842d000a008403283c71efd25c638187090a45228e0258d990ffb013c451804f009625c423587fd1cd525c6027804b1cde1ff60c183850ff925461b38fc8800b25344a88953121a266c3d3898f094a25c4559804f009a1d0c3a0896d130a18ec0024971809e14a44b585a312da39c42828fe092d7013c275895892a3254c48689510b4624a24a8c75900c2013c03284eb0aa631724a6c951129925663a4852292a3018402f804f0096062c4518d5e928f013c27592e4921b1684486493b9cda11ac738490d9252012c4868da11cee060c85b8f3a9263013c0258f331ac211ac7954929809e012c49e492789720a3424880df25a924760a093c1123a1d242a5491d82824b32118c21d0462123624684870d11215e0b88ac085c3021c17044d389a606145c2852b148d134e51f8a3d0a5e29021ebd143019a032426c84d301261ae493e40bda1721542006c7d310ae02f400683d68f6700c406987b2920b0e6c1e148db815a08b4a0148c7811615940b2488180e601c4326482985da487417847fd9f7a361c2358fc28fbb0fe42008fce8dab00cc0188cb88a73050429c46d38e7e14bc9a145af8d4a227c435849f2351164e12582491ed90ece6b88d69048e361a11fc0e5258101b634e820b015208ea035c135025101a6255849f15b9019e11b823d033206e201ec37f244d00ee06b846b0181005e1d98016807319b433e823e803335441278ede802f1b544c586d30f42265c36987a50f4200e4033806d00321b5426c806b00d200f44948977094a005c4ac8553030a3d7201cc01912a1005e00b806700d600640658931007600e401e85931a3e16bc11b8df907260ae46f645af86f20e34700824b1bc1164e49882bf057a164c7ca838f1df1164e01c803d07120e4c11b403f8d0e117a00cc03f003226820b6c1831c59006603580690032005c0368929123a164c17c836f284e25ac3d089970ea20bc43d29531055625dc2a8897102da24ec29781592445164e498801700d6019c06386c10ffa164c2cc859b12ee25c44b584e70f42265c394852f0e7e1d8c47188e111d6428c44087b922b64a1c4a383cd0852124c24d85ae8de30af476a46d58f461b4e01f89a089870aac17b43db87b63e6415f8df285b71adc261858b267100fe1d989310daa265c16d88c713161f743578039007a00fc4938baf26e625fc47d869b113e180431286d30dae1a3c24d933f128e24ec22f8ba7293d1b5616d8039007a1b543ee88c7124e262c99f88db12751b561a6949f0da90b6e16d87dd0d5e09eca4e834d06aa241449d835f03fe0a6c5d4878f0de220a45d582c285b7231c4c587dd007600e401e803f176609ec1c68393293e0b6c49886d5132e1cec3948baf12fe1a6c30093c50c4a082449d835f17520ae4a234bafa612249e1af933f12751b56463898b0fba1abc01c803f0f52249c4bb897f175e1a3446486d5093612ac4a3869d08bd2ece463898b0fba52741ac834d06aa24c449d835f11b7236c5d8d0e511fe57925d7c7dd1ff648ac48e4bab821e25625d4c29b2419231e4638039007a233a463c8c70f4e265a463c039007a2e9c463893a974f1cec1a687dd241a0a6c1ac89308fbb01ac49443db85720f6a324c10f294518f6359863c89ff1ea42c3406b92b213fc01d8039007a00fc035806d221a24c4482810f040a445c49395152a9a262c4bf86490d3a1f744a383b51c152e9647d889f2b1d2d9635186d2924f00f401f89648fbb1894313892689ff13fc01c803d128e0814aa744ff974e265c4ac8ba90a5a25ac5b287570a5213fc4b8934900da006400b87dd2a2a058c47244ff932e256427f8fff113623f4a2b8ba4975325644cb872709fe1cec01e803f222e262ca2b842111f225fc43c869b2b6a1d7a5d3c4ff132e256454881852b8a) (ReplayFast.packedGroup 6 0x370a36ccf7b0db134ee69986cf1a753b5e0ed81e11dad3dee06e8f7a9fbf078c0ed81e11e923d4a7e7cf491e013f0e2f187209e934db40eb4f0183ba07947a44ed99b6e1b3c6e54e499dca1b3c780411783ba0af408b437786ee0bb2721c049008e390a694c047008634a2692c0451a4929f653e82bb057a3b6270ece491d3a060c70e4e49830205f47244d25808634927b5c1e51ed53ef609b81311c5d3bb666c80db1dd935be6a880d319b132be6578d6e945712ac2528a2a92ff25fc6ae4caf81b6035c6574d6f99c6034c6ae497f92fe3c4236cd28324fe35ba36bc4170aa1194636c86510dad326e0998c9a94eb078409b8a70822f04dc08b830684e708448a6827294e348141404a6f8d9229bc53a8a709ef703546ae4405809e101403d4f7781e601ea698c0431a613dbe06a80d9195d0c6e18d87ac9edb04e40988e3a93b301244ec4f6b88064efa68bc2470496345a7b4c0eb09b5219607d88649ec71a54ad94f5d8d361cc42fe4f55871231aa38cc7190e1a0bc2653c5a70f0e16046534f51826e0d421c8c391044a0b720e1c3f903853d363c287870b3d3d1e337867f08bd339667281731d153b7e6748e8f02e63c2a73cc08705921c8255fc0470086353a0ecc1d91eee076c7a841d983ba07847a341d783ae07640f181d51ed507660eb8f6303b23de20ebc1d703ca07847b4484385760afc7a647df83ca53d21a8c17129a60c943ef884306a10da60988369157d2636270898c8f2313843c84b05973e12ac2528b049cdf1d4c2914e6d9aaa3a040be8e30997305c40b98cb899bb33746dd4e6993c606040bf8d24801309240044acb9d1e2b2c6b04e45907e47ea719c0eb10bd382e3168536824b107c0924e01810e177c3aa92bc9be708146f0c5dd0d361a226ebd539169d0b1e04382c69ba703fc9254da3827204ec6dc4d9d8cfe19dc2494d9988ae4aa26b8c0eb081a50ba6b4c4152545347e07886eb082a1352685d50524060b5a684c52b206a541267bc52b2b86541213dc27b16c932768ed900f0ded326e09b8da498cb26cc5144c6382de36f2630c7a10b3d317e2148c5d8d7a124a62dc04d05d9314e02681ed00f513160ba8dc8897f131425f807a95e7337c78181751b7929d6544849f14e92b6639585ea95af03dca104ad580d22b64579406980d22b5c2528ad4988b076c8944c3382a21e42618c3f1225105ae978941302d5307e2f383fd24e9099e13391430d11304635b9366981712ac92b4c09869e2ea256fcf551f260af46fa4795a32a18b43798794866707fc1af83328c6b10dc31a4609875e029a281c73f117221e491086090a061d7a509c41f095627fe0a790e70ab527564ff8a1309562752305c72f0536182a562c07723b91cb614d872c951f1aa43518a8e946f1d5c3aa90da83eb07d40f8823691bf03ac10f8059a8060162095c04502560fd48b7453d826a14f4883806a90e313ac2ca956e907f197c32d901c8fa303ec0be815a8247083c867837304f2048a3c8d1a70df51a4637d87910f26226c91b45ff8d3617fa207c2a305b902ee0f186908013075420787d1017600240058ac48c6f20cc43886368df723f43c888fd0f26307c35686610df623f4af28c110b4e1e2c604883f0aaa302c51b85a111be3f241b98ade9817307c47e90ab2bca30445cb87431815307e47e95e518221abc5494c118f4e23f45b587910e8642ac85987930d5e3002605d0b516d930262d3920e98032e645b78a97216a2cea5f3d369124d1efe09d87be8dbb042c17c82de8933079ca6d4435882a136a1ddc7550d7a538c85483e3246a072c0f6956f0e2e2ccc21a91b309321054072809300f63fd436e91310d320eea40ac047102a02ca5efd0db09252f5e3c09518885710ac1d64939806200dc6858cf70eba3422497c031006a00dc0198dd71976115c6e9417b82f61fde18a874b05870aac85d417b86b20d3401880350066240c49c892f05362f5c0bd87f710560b0c397895697af053448d4bd38116058a5e7c40d09a921960bf8133024e50748284017802e219231ac0170c69262600b8988978f005ca2d450b802e142a145c01705152f1600b9206877f005c1df4bc3802e42725e0c01721ad2ef600b92a49777005ca294bb9802e55425dbc01728d12ed600b94588553005c1544bb3802e4a9a5d7c01724e5085600b82149757005c81e4ba7802e4c2a5a9c01723352d3e00b92709667005c8a44b31802e3fc256ec017228d2b1e00b90029583005c7fb4ab9802e42b2559c017213d290600b909291e3005c4784a3d802e4102017c017005d01ee00b807a863f005c18f49e78f121e1c0b349a186ce058a4cec23d041608240b145078a0e4254a9f49978d5a1d0c3c6901b2051264e36186bb039d049e0998126931b169c4c645e98f0217a205ec1450179263e0248b52866f1d0c19b417786ba05da04ec7250139248e34289229317279c05349878e2e14e24bdc789238518ae20a862a874f19ec1d344cd8d5e13324bcc72723e90b0639782c0822304c4088485781f2215a4bbc3f1158d25ce1b98b328167074c05949378b2e24da4b7c751169d1cd62cc873489f30dc427c43d186e20f424b6c2af2a0d25ae04391d892bf021c88142dd810e0b72171c08705c50b7e04382de8e6f021c39b4265808a09924aec08725692556043918c92a7)) (q (ReplayFast.packedGroup 6 0xcf6082833c9a5742746d54b8988022e221bac75106e92ffe0f08f00930f04f48cf41d383a6500216cc6b705b1190e38889868bff190c2ff499383ce264a5dac2052a990f2e39383ca95af00cc8e547d586e62ed205dc0dd01750c0e0ee83028f67392476c90631e42449c66e8f26825304a41c78c388ed735b4695817f1a8104a609480e517fe405c2a2876b0f6504a609487b3871e3cea094cbff0a8e1f541c783790ef2405c2a287590d9211f423981291ed22b5c87a89e30f652b5e1ac92628f670e3c56b8e908253143c3b7934517fe0e3c1bc901708ce3d24289838f0a8e1f543bc87490a0204a43d94f4982ce278a3d9cfbd0f652ffe2a286c909a23b5c96c8f4917fe3faa6a8caf90c4e2bda5ffc7870e9214e41bc8bfe82db3ba40b68d5097ff140478a8cd908762ffa5d8c36117613fae3648f490f42168479d4fdb8e42071419e4dff9852059a6c9c71f05e12ec65d883309a431e744f189b098e701240218d92980f01246ff41298eb20504931811b056a03d46908539180e31cc099812903c250741834f4988263b9607784d88fab1dd4a1940c181aa03043ea82809daf03945904dab8cfe19dc24a4cef8a4e10241f34c439e9236aa614c78924112ffe6e38ce71abe38f446a87e50f9202923e8c0830fa12f8e1248cee8f673cf46b78f2907ee1eca56bcbe317fe30a456b8c429a1f3fac687843d1fb53b5676b8ed503ba3b925b2d08b211e2d92433c86728313f867f08ec6a17719b433a82709fef3cfc7fb8ef29df33bcc06e8f329c93392477c4e179bca1b3c70b4e0f9b8e42ec7844de79bce38643678e0e9fc33a843678ed09e5b2f4c6e54ef59a621b648318ed91e4e00cc8318d310db23f8472480f71dea1b3c79683f3224d3bd6a108ef48bff06d42ff4f279e4e3be476c8f3507ee445e01991269eef17fc0da822f1eed444e08c82f09a4331a46338538996b348465a816f1a910676012819d10052f7e21492d517be116208bc1171c193a666a682491d314436072918aa20f4e949774bcf889e2f3a7b2c08b02ce3d940b151038362180a87ccaf5069e2aea7e6c2671fe93dbe34789d29adf3dbc6b74f459d123f346e1406980d207fc5374ddd9bba3d12171cbb305c543d634e905702cd423634d90809f3b15948eb4f5f81162f4c8468164822f3e7408b8f5ea1cf0ac4017433d81160cf40b150e18152290474850db885a478a748c69d04421a226eeca2d1bba0ae46e64a4f949e303272ec04b25ee02245204e4182de05c46804e218d3a08f26a2c66d2afd20560c788149a670af41b4400981aa00222c9c5931c4235140c18eb48b2739042c98d329c8306040be8e5c9ac7358c748817d1c8135ae6b58e9b02fa391a82fce531afa05f47554f8b893e27824a9c4e712a526de4db8f088aa3019403085509ecf02b411a94029c5b39f46a8817d1c5938e671c8d5d02fa3a22735d39b0475070e77e8ef103c2070a2c9c17f1b050ece2c983b31ece3e2a66cce3d0306357a3d9cd251e7a3bf471e8d5f19ce079482f87b294ab29547888e3902fe3a2252acfe119b21b3c52a817f1d213366774817f1cf910be7738cd902ea36da004c133001100fe33a803e813710bc04d4cd199a23b626ffc0451cd5340e7598dff02de340a86cc66f0cfe116a81ec66f0cfe118a786d03d1e19435e4328f849ecf093c7b350bf85460b7a7bfc5f50bee4b147bf4a418e3a1c6c52050bb82e23a3285bcbb305bd42b63d087a50a9128d69628494945b3d1415f82bb1e85186610d822d0c3128ae5158a2d093e28d27e7c3790f3d34c60228d309e4301240228e369cd301cc037854e9327065c4c9422b8456446a6d5cfcf1fbe3d0c0ef8f788387371c6738efd1e623a347908f29026e01240e142c7858e3f0a671ce691e61337625184ad146933460ba8ce29973337465c8cd11b5501e603c92dea05740ac5d649b799ce05cc74649b5936a12ac4db509f9c7a3c540bf8e8c8b27164c1d9509da726367284ac7c1103e0a04849c2470496353a840c025037107be0f792b905ca4a4a830c8f517a5417610d822d0d11413e3378681047941261c2879ea0833dfc056503d9dce1b3c78250358ce647a2814c66d2ab1372e6e58dc691af1ca446b91549b9752246734ceb9e1a372c0ba8ceaa03f372c675816f1d210fae20483ea843b08748e94fcd82de338a7abc20523713d3e34e846083f7316c0fd807a9bdb37b4a894f459e8a3dcc15e8dde86eb0dd49224ded8a264b82120c2330481375633994e0960b2c145c24db3a5c219325c4c3fd07ee3f3253eca7d1b6636e415c8dba909b21346f68df9057a3d5a378cdb70de23b92426cded05760ae46ea4525909a14945c44ded9e9e37b415f8f94998b00cc01b803119893f0ea2292b91f8540760d8802ea0374f8442a80c89a6301246984e6787e60fe47334fbd9f7a36940998db8945b28ac5164aa18d922a8c2528aa0a00f0fa4adf50059572123a7e7cfdf1f9d3bb677680dd01b2338a65dc033006a00c465d4ff78d9e3cca52acf190d9e3c42529cd631fee39022f7c5ef14aa18b45295003881245727ffc42909253fde0c18f188fbb0fcc3ee45ef8c6217ba7f8c751105129060848a409fdf05fc7404fe19c5a1b3c7204e699de21b3c79e4d29808a34a2721c0451c85278e4f18e691a7a060c70d4ed99db2) (q (ReplayFast.packedGroup 6 0x13cc9618d3e8c3f12ec2d141938f0e064c30f8c1f138215d4384871105a2265a4e0c61f0b45265e70781f48c3f064c68441b5a25e26c20c9c193183e4abc3c386e50dbe4b0c0da8dcb03e9130618490b6863344544e041f5943227c44f089ed132e274a0dad0cd2709064e0c984c72552130435b8787292e1a5c14a899d119e4b0c07f81b3216e0c64a0941938982131c9548a050d2e0a544ce88cf19ba11dc0c981b51586504a0c9c697052a131c954899d00521adc4678a051b9606e417281f503e6187c3d3935d06b627b44e98a19140e28540c98a0c9b570b7498a871f0c6a15e2684c6b708661a5c5634af78d261d5439b872094db0c4c188807a88bb117451388f386c629b222ec36108b91d8639d88f30ec12b0e1898148951b26e4ab48a6c813b14bc04e45fd94ae2bdc54685fd158531b6636808b17d126b668489ac8e5b1e0c3964b918d46135a59bc531166d0ba65c88434856315e42ba84330b4506861588017035e068417493149ab7133c265807a983f01dcad041df83be307a69fc207005d3486389874b29ee442268dc0ff2179345e3c390c499bb1e1c21994fb0d6e15cc08390bc996706bc1d8489588462254ab54b47970a1f1c5a34cb19ac2060c71f4a918dbe2a4264aca9706be2bfa635c697215d317e8df88b298973724674816f1d1d2f8e6258be3048e092c6584be397c632ca625cc2902de30c66188247049634fa618cd4304923a52614cd171bb6092468d4afd89c239121ebc0e507ad2a5673b94e91d9d2a46372868894d306040c18e249413105c20986ee922f078c0f08fa28be33bc406c8ce68893104c950431f814e0ff41f88c94863b2bec5668ba9152504263948727155d026e3d385f1071a282405380370a8a4e542ef85e10e0e01b404d90d1202e1124a0a83e71806003c1ac83890eea0e3c6218c891f7a44a4611409b941215142f893950cee19fc38d871d0e2a01b42c3835924c60c742ca85650212026c7a390e106ea39745278916863b0d642c385f1071a282438e87490a8a251c635831d063e02ac5984a098be201b41ac838d0b02498c6338bf71412329405380370a26003c6028c03192204c46184a55a1ca411a4f2c04b009e124248ec77f0e82463c86a47b38d2a54a22f8c7a10f4e17c23c7c29b0e8249923b5c0252ab917c61c7874900da2d6450885f10f120d4c29c8acd021e1eca2f8c06d16b228445d0837915f61e3c9318acd0ed6043c2c385f08f1f0d344008a5f0abe2de23b5c06d15f62d645088ba1069a14a49318acd05361cbc087876b0f1e56348258b970d3e1d0481d8a5e8f1f2bec54985270d5e07fc906878f0df243da3d9ca5f1b8e48946e4476b96b2284408785810be317c470245fd899a46422f8cafb0a8f0d8452f452795f60d7c54944f595fa29841ae8a9484b344fc12c406d871a0de41c48c4b00d9026e209868109b2026c86541299c3a1daa036c06d02521b2427a85270f5a0de420b9433034a01d46d945278d9213d409487ad06f21ffc2c0451187c6317a27ac77500d907ee2bd84391771067e6ad8e3702fa3a1a036c6c900da1eb40cf859703f51026acd8a6283f71604094419f8d9201b409487ad06f237b4a13874f033e102428881fb07cd067e0cf852683f709841aa9496833f13ac2c0417b83be07940eb82e51e8501b61c781290b0e16043b7806d02f616544a387490f0e404c0e284eb185210b42a385450d3a3f6ca4b816308be02440fd417b82520de42a285810f0e247403687790eb205ec0cf92f722fa54d42898a551dda1b543d9419f82521dbc03685870b020d5434e842d09d61e1c2a387490a8a067c0d28fdb292e251c22f81fb9eee0f1a0cfc1290ef201b42c083790a8a1e1c48e87592a6a144c4f18ef482f704a43bc876f00da161c2c0837906aa1a742a28787123a10b43a482432b1a05ec0cf92f725da117c83a81fb038a4c020fdc1d71f7a390c52a8eed13623d1488f8cdd2309067e09485870ef201b41bc83590d3a15142a3826f009a3ddc1728bb5015607ea036c129033e16043c3876f0e9213ac6148379038a058c27a82a30252161c226876f08a217f43bc806d05ca0bb2163ca6915a60d7c54e419f8a8a04a42c087870ede161c228844d0bfa1d2427a84eb085a1b2496d8779202654d496783790a260b1c1d6819f0a8a404c26c805f0e9213ac3c3861b0cfa026c4c4419f85da067c5da81ce8893029c1d792d9207a13421bac0e723dd051e275902482530de40a381290bbe1b242ee86450f5a509c1ba409b9dae4b6404d84d086eb2cd45ca4147828e04a4364837916361eb20e1cbbd05e1051e0e18f010e9e1e14224838f1c9204a429c83790be2059c6719433028e0dd22f8c99125ee278a0e1cf0108920e3c72481291b5650cc0a3837903860dd40b341c38d92105ca1980750c9a4b842899427028e52b43c2874f0a72279469085f30be24a7c93d81c293cb50443c287992036278a287ca9113c91126780874f0f0a36ac20b838f1c9204a43649433282252b429c8075028e193435d8379284e4b8428789b11096112251fcb850f8e28fa224cdff13223cc4224869914551126a3b8e91045e11243014f0182523b626d5ce491b553b6636487ac9c9304a43648b3506f2509c3d64dab871e338a094c38f02521dd46714d6d8e3e0bda6a0c0e7220d) (ReplayFast.packedGroup 6 0x2d6a561c03300623302560c1e103c63e62547cc5b05e2070c38f842a8c7718ec5474ab580ee01bc26c4a8f960e14c458a4a6994d2361c730817d1d7129a65348d4902fe34da304c69d2422182422f4a2d9f063a7c6f18f75145a3d42545ce8b1e2605fc71d4a77951629dc72f817d1b0929de0bf81811a69215e05383af20791fbe53b89cb02fe34e23eccdf3040a4e1a0aec7070e1e1df207cc0f910ae0c943ec87ef02b92a2e6a38eb70306388a53bc1811395020e041818105052756339867b0ddd272e6c48ebb02fa398a4e0cecf1cee05fc7e449b5891e4a4424849a78e9629ea4aac41118a5218612381d5230910d6653844a81e303c43758434909740a49e447138cea19f4377463b8a5e14ac587461f955e14ac55a40179872005c79d42e98c62255200bc59f05d2187c00b878725ee26dc4fe461f85d2005c8978a5085d3005c17445ff99b23c5225bd0f913f90ba699f814b13ce167c2d185710ade17fc25b944105d117fe30f933f07320a1c2ff461fa67e052c1b685ff096f0c2425b45ff93ce052c25b82a314f60b7c3a580ff02c6025c68b87ac85d30a1c1b682e88bfb1a6c88144bd861206bc20742e985d20e6225bca5116c62bd455d8b8715161d0c30f4463844a0e6218ec135027638ba18cce8f02fe38fa00bc0171e750ac62678a6c802f005c2cf41b586be442a04ec12100de51da00bc017013a06d470782b1063627a2158c09d002e06d470783190f5a1e1c158842d204a1a7422d87090e2213c498394cd255a36aa158c017036a027470789b70f5a3cec18e8dab05920ac42d1871109e6118c983431d8f0e047c090802b0052008c081810100ee01d4037857903420f0c056949f1eba06e218cc787007215e42bb87090e220b4403b806f158a136434e847d158d06d604e87ad062a06d479d809d0f5a3c2400b8ac10f0e0ac42d1871f0ada13cc983862506323d3c18e8dab204245d40d1811b14224de458f86bd28560e641ad8a190d461e4c5d288fb095622c44e48ad913950c6698384f31e7615b4388871f1582213c784878708c60c6425b869d08b61f5c56392ad26760e0c43044b78c4a0c72231c7871b5640846599175043e08cc08d8b5326f10c7603d83190d460c741ad8399067f0a1c22e431d8f2623ec44f931f13a506d600b809d007215dc2d1847f03690ba618a87ac802f005c18a8ac285671c0c425411786c226c201cc42d0866134200bc09d002e00e408b41ef869e2b8208bc7ad07320a1c14881170e6241ec31d8526822f4cfc3c38f3b0ade1eb43a58a7b07320a1c0f78f090f0e3cec2b787ad0e9629ec03d85711e2a1d64a4b82b30eda07145e98f4f264a281479689a7022e26d41b189d485671d2c1594039813a005c3d68399063a1cc434d82930f0e4cfc3a586b105d241ec0e290bd17a6058c6a28039004a4f7a18ec09d002e1eb41cc8293267e0ba434e842d0e961e1c18e833f1eca15cc23183a5260d0cfe23e85a2863b525c96181c285d31d2c21a82b38e260bc200bc09d0f0e1eb41c180170d361cc499f874b038a2f4c4ce41938d8a37ca00bc09d002e064c79d85710d3a116c3c38f4f25ee168c2b783830f5a4da42498a772675064e04e87ad07063cec2b78787183e064c07f933f17a506863b687670e41064e04e80171e76168c2b7857107061e1c99f87ad183e525c3d68f0928322f4c954808b005201cc03890b703724cec2499409038a1db4671807ba3ca284200bc09d002e1a6c3d683830e6217fc0c9807b01fe28144ce938d239101ee216869b00f651442b984f3133a4e34045901d238d01ee2d184b7097a052403d41938e621a6c3c38cdd133a1d2c0e24017813a0ba4216869d0f5a0e0c0c980ff133a4e345e9808b04120cfc159801703421c443a3802f0ae650a4215419385d20e0c04e87ad0d3a10b40c9856f09e64c1c4ce841501d63d9496c8f5f28961af498b4193813a1e1c17487ad0d3a10b41ad814b0ae6168c23e847712522f043eb8689258600ac014810503fa42dc914874b05e60714843831d0326406479e41938e462a3c0c988f7201a3cf489b8d5116d245ac2fe862715910c765cb8ba10e8228448f2831c85d302745628ac3255e33741c182371a1240a438f8711260e0b7c17482e513823a4a684ccdd0f0e307a5d2cba52bc9337607592a8983f29dc11b4ac3813a1eb2541c0732b55149e3a5882889eb149c27a4a778e9629ec53b8d2094f7021c95e4a778eda07cc95d41179fce3f4c08b84f71c1927063a582ad05e5239e09d8f6a83eb04cc71d41b1836214c42958a82836329ec2978a7683272a3c3c9409d813a40242d18f3a813b07d4473902509e213cc388871f085a1a540c9845b2a121e9c3c382951a122b1c05486b3267600bc0d88cb327ca383c5038a1513e2278404e8a0c91cf1e1c0c981f50d2a542479d92f7085a0a5434a845b292e168c35b87b309260c3434988e683eb3cec0fa8d090b4507d679d87870ae251040fa499786120e62430cf15134e0d8c4dc41f583261e9c79d829503ea168c34b85710f0e1adc9e49497217a03fc6e5941909260b14309869309831cdc0e241f583ea1a5c0a587a70f0e1adc9619497217a03fc2608a15143226e44e189b1137e1cec30fc29b10c1064e0c984bb0c3e10b47c3461f8326187c34a842d0f0e51442b986df1522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e140b38db505e20bb4385871f1b5a39bc58785811bde3402047d0b90b363b943c291e1130e039c94f8bb7015a009c047808d1bc20f0c39b864f188632fa5dbc59b130e1d3c0b38ded05e225b417681cb0e3e39bc0548bb69bdb4a7c6dac3d123c23fc265fc1670b0229a46f78dfa978332fc5e0453b8a760bc2446c71f111914462d085f5072a0e141cb838f0f5a14448f08581291a37b411b95bb033206e43ab952f10512fe61f18e6e8a2316843d686b70bea0e541c28397071e039c28886e50dce050c25d8db50e2e51da288c0e7130e168435b91e102ce16045fc8e5d21e2144442f93c92736420a5fccbf9183605c463f45118a2231ba2f7c6450bde3cf22fac1670b0217d465e89b713220e246ff45f58b0217d41bc8389071a08bc6ff81671589385e8948e09a30a0d745154ac583b2427c5624dff823e558c01580231bbd17d62c081671c1e047c090807700de17d43d6859b156a38222fac023015a1a7401587a3052a16847b187b309764e54956830d0bea37fc11c868520e1384605592c5208a4102706cdcd05d9382678484b723ca07bc2528f309bff1adc386870f0a364bdc7ff885e9b6b233435b87b3015a1a5c9e48025004602340a18477178a1c342914cd79b6a05d466b435786ae3bda6fbca0524c6048403b88ce9bbf1d5c0e14ddd894a07ba6d6c5df0ea637fa669c7090e2e1c4438d94cc885710ac3e68b62889703a42254cbf997e05cc0ba8dac997f32fc0b88cd29ba31c0c5b14cc9999205cc70d444b889651da6e6c617210d36e6a738284992b07bc89086ad0ec232526bec389072a372a02cc0eb00b1345636f814308aa38ca66dcf971d4e05cc67c4cc38d2e530265ec38511cb0de44db48cf89d6147c290875311c9215642a8cda86af0d5c6dc485582e639fa29dc71f0a4511363d98695089a14ec83a403f919e56ec3b9803e888b1ecc222885525b9200e38993c910063c9435994da98df1d5c4144c4d870a0bb25f9c0d501ba35f25f8c40307f63ec25f7d39b04812b5e5f7892f17e2090246ac0371bed1bc646a8e431b7e44a2141ce7d0de23bbc56b8db6800300cc01a80011b9a37441418d1491ab3b9c6dd803322511f9e1429129103e0fcc1fc8e670fce2354704477b801e029c1429129103e0fe44188bf318de1dec6264c258d923c6c8948c2518462a42656c033006200046618cad050632f21b4ce471bba377c1b48f72955b19fc5b441ef83de2ab26fec221046a1a2255fcabf212937ee6fe8f851f5235fc7db8fbb1d5e00cc09c804301aa092c9e5840323d937be8f28fe102e2385c7064b4f8a3e013c5a7486788b251cc43393549b4b1c0c38485209a0334047118eae9b2f3e5c6f781711d4d31ce056802707cd2d163e38b4480773cc46398d5f04963ca46e38f37007600cca3a4d339c223e7c7b08d331ce536461ff83f31fc52b1671e8ac51dfa0da46e34d8d81ca38da5a9ce3f1de63bfc77180091ac110067b68b53026a36921fec4011bf63fa41fe8fd09acb01240218d771b2235946c6897d1b2d2c3e5878617110136fe01980371b7d390e7218e7c9ca7370c7824dc59b8a3cbc1fd8f1c9b8b0ffc1fc8f1e88030ffc2004da39b46371251ad33b1469373e01980351b9d3926016802927c60f9a701ce0302e23ada71bc47b1c6d371677d81371b8910061fc84011fb1391697d8d649bf70fec2018fd48777177c1dd4d2f808a010c6974cff9d5a33fc0b78dfa9c3f36ec09c8f069bd70ffc1fc8fae9acf011c0218d669b4f27a41cc4ccb9b4e387c0b78cca986330c40b88c289087210c6e882b91bd537e68c288610496359a67eceab1bf205bc67e4e4382e236da0cec197033938ee4f4812124c64deca664dc39d1205c46e14d778092010c6bb4aa38242047c93192fc95432a845514e37880e1362552cdfb057a3d62041cea51f26020c7cc4aa18b4e2a84552444b8436112a711c16f1bf938762238e909bff04f48bd4cf19bbe33c40b78e9a80cf1a740334df5827a41aa6f6c6b928c11d963a287649817302ca824a55940a047c2799024865f0d7c52a832e9bd312942374de3893a562a6edcffb28ad29e653c8afe8c831cc432091929b67423c8a944bf897e40126d5c89b11fa22ca6c2c5d70f8924762eb891c9aa30b1424845258a4a5202574c73b0e862ba23d8c7b1105d1f1614d87c491af0a6c46b4a79959e302454b47c5821e1f122eccb850f8e29e2274c5d909d22362395c69d0482117a199c35f066509e621c843704f200ba173c72b05cd351e3a386bf0b5f1a3c2d74d45893e231219bc29b066d18fe35987550c7e4f2420387709a6f09842ba4d358e8e1cc499147fd8ffa34860a090029a13221c66fd00f0369233646693b698c73a0c6318cde99f736e466d816f1cfd13162628f0a86674924807833299eb511411c4cd9885a4f52262c4c519d1316e2c08e0e87b70f6c7d64c1f9d5237d40b78cfa87b70f6c7594bff96d215e2041cd751ee63e54367808287b73e647c48e5b1eb60f6c4324bc199ea37a40b78ea482f72ffc0bd8f5303b63de25d2ce911ecd2da63c386730cf610b4a3b431986323c5a5b1cc5b03852d4e7b68dc4962b06644ae4b0f88164fcc629417b83c605ea583c0a7075e3d1a562cefd1b8e0af476d41f9958a14c40fc4ac99d563e940bf8e5283e307c41764ac5ab2a) (ReplayFast.packedGroup 6 0x1b945e9801d0f0e1d5c1f4821f11be34548f5932e87d3420c30084c083eb2f4c00e808b292e07d41cc8bd3020a0fa4014844525520db4038823287d31a4c1f444458d2e2f4c082808b0f0e02ac22d8757075e029ca2081c50e6e0bcc7bf880283eb0de46ef40018f5a00ec2d184eb013a1e1c36480010dca1b9c36f81f506f210ac4c8902b223e33ec80f85870e0207842228d6f050a207c4188113162647ac28a85130ee231ba215c0eb233a1dea0faccb9233a383a000c09d00761e1c0fa9411089a0de434b8001253e3d5c06693e120564302000c5a31f7a144c36486d913c634c48788a3f0002447c67d8f4518c607846569129094228ec512835f143900062d189e30db23ef4289851528221b242758501045e10ac76a8001000e0fbc2a980610de21dee8688bfe8de31b243c385630b0e115c87087e717121b6c79a442b9de2161c22b842a889b168c0fa85130a02027401d87871972383c729929f0ac6161c1ab830d03c2383c65c84571a6249fc7de86c9089a1b6c2fa8ad70fce001c1fc8d58889b1f7422645f58db62fba226d27f0de107d604e803b0bea0de40fa42839b8a001e1429129103e20140248043000e35dc7228d1c83eb1a5c6d186c90f0e07d494f8f57132240ac589911f19f63bb47a2823b0ac6161c1ff81e1043a117c14286db103e113436a8f210f8107d66d186c90db20a0c589911f19f63d141ff81e10daa07d2141c22f158a08bc36c86971b461e1c2b1858708ae24bc1418ed50d920a1440f8805108244a41fe86db0ef63a42420c0450086001c6888d2725f634b23f3cd310fcd0a0e36c8c231d221b6c1fe860102f636dc6928eef1dd613dc14145f5813a00ec2d18cb91c1e4a7c2b18e0f0b0e0c341ab81e11c1e32e422b86951ca649fc6d186c909d61e1c3e680ab0eae148c0278a410e020a1440f883105fe17d436d8bef14f917d6729927f03c21b2465c83fd100634a4378430d9c863b9a0facd2522510276502809c82070c740fa8efa813b0c3404e803b023e558c2c3802b0046040c2bc8cbd0be91ad632580730816248a31cc1e103b63d2a309c7130c26564a1f4c73724010c36502803b024201bc03a8077023e04040818023005200acab192630f5a02741f4863906f2377c2d184bb2ada4ea4349830c8c73027401d8b4d023e008c090806f00ea2cc438080c71ade04bc07a8a5524c61b24033853b046e243c34986390bf612ec2d185010d6a38b46ac803707f621046978ac12251210642a917119911ad629d8d6f0d6a3b9c6978bf1158244a449c89188d6b2154a388cc9024e07846dc43e98f5a2cc438081cf119656ec1f3823309760fa4491459d8bbe1e1c219924c813b00ec08c87ad013a0de42ce88410d6a01c403a939e90834edc11086970f0e177c3598d171bfa500c2d184371bbd1ad63d6941921e2047c014945e8beb10cc2f7cddf0b4516763c3842d0156047c090802900ea1674a2f85df0d662e922ced57521e205a4380411981fe2f4a04ecb8b0d2e1e1c08c85df0d6602742ef878714aa047c2b0845302022bda08cc697130e0e642ce93b706da046421986b70b0e2b1a08cc5a319a61d5c08c92630a4504667248233023201dc0378c728b3b1e1c21680a914aa047c09092630b7215840158029020201dc1f385950f660fa429992f72b250f9e1f385a30a4608cc387870080db01b485640ed81da540229dcce51e0d121e35a86b70b4108ce0e781d98eae0bca0b7c16f1b81070e82c83e6817b039cab0408f86da4f1a01dc08f0b3e16747a687990f3a00ec1c791e1072e070c05e80e1090e03065f482370fb2031c8468ff4817b059c01d838f072a070c047859d0b3e1e5c3ce839703b22f0405e846702ce0f442c08835196a3404a3e824b096e07840d880c103023b2a0ecc13d2225070e01d8397217247841c781c30e0e178c33786810a664e5467a41c38076261c0b3808f1e9a039c72e8395072e02f41c7859f0f3a1e643cb87a30b02070ca3b8a69046607620e1c98702ce3d3472e859d21b602a412081c31082384454741d983b2134c69941c38152039c0c58061038500ee01d838d02ce14ec2c089b68a7700ec1c9808f0b3e120e3cc825b032708b40748f4d28ee436c82e403b811e1524047859f0f46059c29d8389007617d4241859d0912167c3ce87990f2e3d342f781932226529c42d806f295e1a6c7fa45ef8cde1a0459893bd0475064e2ce847f1dda121c244859f0f3a1e643cb8f4d02ce08c48898431025e064c30491b11de2301c84f8f310bde364448a9129295e05ea2fac03b02ce120c047859f0f2e1e7429d838900760f442fa85df1e9a3d5438594cc8beb059c2cf8431090716044c844318bea3fc201dc08f0b3e14ec1c4879d0f2e3d3401d804b01124bdc2f081c2807714ec1c4808f0b3e1e5c3cc879d07a210c46d18235045e08842ce8f4d02ce278c65f85df20aa37f48d8848308e63bc478a81d9007532fe2cf83d107121e743cc8797105201c45db8c5b8e3a3d525dbc2351e9a316c6fe4431846a3d342ce859f176e177c4578dfd280610c40e14c5ba1b651da5dbc8290beb01d4889453b811e167c3ce81671b4e316a047c5f5011e1446a0891ee811f17d41ca8385072e0e3c28887a30f3242e42cd874f011e4944554885b004e0f9c29d408f811e42e42cd8ee50e9e)) (q (ReplayFast.packedGroup 6 0x544c38591a52889070611b864f0be64accaea4069807600040058007071e0e143cb90351b2615e2005c03b000216642cb8787013a002c2b18069253e06740e083990f2e1e646fe822f07a217842ef83ed086217742ef8645063e029c1d78707188600dc36c8c23043a368c6b2918527020f245a5421d8e3a01e47f241c186de00020cec45309a101a601d800b0ac6027400380010b32165c3c387970f321e740e0819d00d218242c3406980d21ddc08f802b16c5067601d80010b2e1664003809d00161e643ce839903823bb42b1878b0f0e3d14815911f19f6318c10e81e119760674121951b09f208146f98281160a2b54550881f10360bf44138365029a0a0c589875d131e407c5878e868507447c0f080792466407c97a92cb07d63a1a0cec79d18c6165c0ce81f58b2e15220e0d2cf156a13442a48b3120960484631819d9626134c0fc8b850f8e17641ae8ae282df2e7c59f8b4480d3033cad880cc80170274003803b000216642cb8787109e43443cb87990f3a0e641a6800b253e05bc6fe8bb7045e0f4420c90db00e601bc13b83e522261b647788f3107863b5456a8aa1053606745158a6f00d21b2c366835d029a30549d6419da4f6368c141400b9322002c21c8b6282df1e1c01c8dfc812f114c9c2400ba1a21e1c2bc87092999001e01d80010b32165c3c394970ae2001c85c83e5013a0e143cb87991376002ca898db4801742e48f0876b292e193432788af0c460f440058de1012e2ef2003c001000e044e3ce8398800f0004003833d0f2e3d52003c113013a00ec2b28571000216642cb878706f21e645028f4f1dda3bc477e8f311e2a07845828aa105fa001c79e86cf050a207c36a87df12ea253c24e8944800f2b5477e81e1000e01cc1f7840b082245b46628d311c2d001e56a8efd03c2525c1f28f29234601241f985dd1bc208747ab8cbb1c12001a089c09d00761594a4b80010b321e1c26888570d3a0de43cb879925862d8a04ec7a3000101461f883fb191d00fe7378c5d0b45000600087ac80174d8c0e740018d2e00ec028800b0002039c0c5806101e6158404e838f007e1e1c72e91ef23c2044c2d1838521e205bc17641999af639440be8ea882df06740e795a70c2e39ba089c03b00a2002c00080e7031601840798563013a00fc3c38e5d21721adcac993c921e60e14a208d17040e3832079c78721a22da47c386b710be1a54563403f81ce062c03090b923c21e1ca07838f007e16e42298697004a008c0469385178a08e42ee81b8807f1e1c8688f870d6e12ec42f400b8016014400091e1007640d434b9029046e56ec0cc81b901e6212c349803f0b0e001456340f38002478400582372b7606640dc85e501860144364809d0936457c0a286e701e6448425b8a8d0d5e117492c40f3978233c467f8d0315821d7408984030c6d01460798bd3020a007400080e723de50ec3b5803b0ade15c4a4b90b923c21e1c1c7932f00a2087c1208c6b0d660f9a028c03b0ae21e1c00080f317a600748f0809d071e4cbca2092f7233e04bc34b80e701161594a4b90b904720e140b7904100a22a341d983c70d26416a028c0e723de1b240288d2f1b9e2fcc31c91291f6a0ffc7db416f8002525c079808b28762f4c00e8385097617ba079c03b0ade15c400091e10f0e1a5c598944101e60e3c425899d046e56ec58a931d189903ce000803b0f0e478459886970ade1594a4b915f00c2002c4ce82370052008c0dc86e7070a03cc66c84bb0bf626242d140f3800242e4a4b83c31ba24daa005c38f00031eb40b7803b0016159400086b7013a10cc3c380f327ee11dc79486c91de23bf40f08d6f1b961b9c79e83f71872001e10e8cbb1f7a001a079c03b0016159404e816f1b961a5c00086b708661e1c9e48379088a03cc3408e6a81e71b242b28ef11dfa078477686b727921a5ca468dcb292e10cc2ca8787217a345c10e802919763ef40e0807301e609dc1e184891b8a301c89441c19c1a248a0b7c03b0002002c3d681c10d6e10cc3c38dfd02dd07062b280a7075e3d8c9548cdd283201cc8798d9c82df2f4c00e85650b2a02fe2a4801680171eb404e81f50076000435b8cfb132240ac65c84330b2a1e1c10e94411a2e082c103800b0976161a005ccbb0d6e1b2488f81e119723bb49e4828506f2207c40d88110f9e002c24480c704ee2c4c4c78e8702de3382005c1e108ce564c6e6911d17c6070400580bf1c6907d63d6803b00021e1c35b81f50976131c42f871b085507d600086b7007610cc04e81f50f0e383c8688dfc83eb000435b803b0866165404e87870d2e4f240fa8399044237f42ce85e1058a3974ac941f58d6e4f24219878717de1b24233837906ae0c34729908303c20374142881f104a20c443981f50876115c25885491b8907d6186835703c2217c13b8da314fa0bfa000c7ad007600042b285710b4602743c386c903ea3bc46e58efd06f20784222917d07d235bc37386df050a3cf440f883102263cdc8f585150a26186c63743e9888a0fa42d144458d2e1ae43ec8bb487d3372c0028697292e0fa411d80971bbd0fa61f493c9273608721f4c6b30eae0bb40f3882883eb1b2401d80010aca15c42d1809d0f0e4a7c0458fbd03ea1b9c36f8cdd1ae243341f48379045e387490a927b001e319c879831f0a3a001a1f4c6df0dce) (ReplayFast.packedGroup 6 0xb741128c230f962d9c89443e9987a0c5c3d480a7075e1c743bc83eb07d2026c13582df034a436463643eb814e0ebc33f866f187240ac22f857e87d30c5c3d480a7075e19fc1f5808b07d20fac3d481a487d730d413583170ef2029c1d783e519121ea438e87070f42168c2338d2b278e50641148243045e10ec61182e101ba3f7c140882510e62d9c25843e9a07241021f2c775062d0d169318316863b057482188890c550c5e18a8fd702b90c462298534822b13dc08a42c9a71218aa152c13b184d0a0e6238c5884d730ac606817117c105be6158bad02e63032079c06500be136a01ec7a30079027600e8061023500f601e80f3013a0cf41a240f38f0e02fe2c08c3a813b000405f8581100202fc04e833d0002161c2c08563233a168c35b84570e560f9a05fc295013a02fc19e803d1c1e000407985a1090e05bc940821f07cd05be466885f0d2e46d401d807300e201bc07594111666046c3778bf90056524c32540f3828e213c27593b7292615e421580f30c6a275403980710ea6192a01ec09d04d60004043803d1ba6434c01e80ff0326231c3c492f700020a9419e80870b461adc466828302de005a01ec33d000225ac152803c817f0cf42d188cd017d09ae04e808b067a00048a5816702c6007440080be82db41b420782ed0eaa4cc204ec295067a00044cb833d013a0f944db8001010e161c34a8581085a09ac22f87870f460f9c164831124021dcc389816c86230cf404e89b70002161c34a8581085a09ac22f83e505261e1c3d183e71cf21e1c1b68e01146e168c3b9889284d7000419e86c9013a09ac1f289b70b021e8c2c391770a76133c2658317043a0c741884317827e0c5c87143e78612103a188c1e1056a200417f85a3106611fc4108d6f0509027619e8001132e0d9c04e416fa0ca3484ac985a2813b05bc1f280ff13ce02743d1800102ce200407f81630122001419e801706221ff42d143e5867a32e40d28dca82df05bc8a543db80ca018c29943d1984e04cc5fe43c98e1e316a1d9ce010c990b16ac98613058a1c4a188c36903e901ae3f4806a82db05b434a831086d725bc00041f59e9a07d20b6c16d0b050da633e86850cea346a1b2c7111ea90cf61ac8000862320040fa42938ac21602141c78919ba082422a4001a67e0002135d4711dcd087642a8ef683eb167c86185a283830aac3ab8f54836339fc6a9817d1c5d066e5d68c2b02ea2f820c9c0990ae205920b7c5650afe1e241b5834102db4a042d040ed81de411205ec2ed26ca073a04ec6df0dca24a2046cee90d9e3c62041c16d0d9e294a034cf031fde38c201dc0250036008c1058bc48017220432280ad0c06009ca48400180020e4c01d829500161eb42cb848280170004149828700d2002c076808324c60e4c1c1853b023e558c0158023018e278c6ef84d281072814034c001072e00ec000800b010601a401f8e0f0b2e16643d18799033a394c0468c2b0325023604e91e480d301a40004083800200ec005803f0f0e15c42b2822504360a541c980690b2e1e640c98de10bbe2f9437483c91e7901a614a87ac807f32e42b28dca80170e34000c001001602f44f4800b007600fc2cc929f0f46165c041806900020f441c48e0f061a067472981f5011a02747818d551e0e092c0d885d8813b377425b408d973e47947818d551e0e092c544852f150100fe3d6808300d2000401d878702de158c1c4803f0d7237cca21403f80020e2401d8787001601a4041816f0ac602342b086970622027401f8cc32b4e4f2435b85a329b605ec3ab83130622066c20285228337066c17b403f80760004005808300d205bc3c38563011a02741c4830d0d2e0c4c18886db0bea420c11c9403007e416c0bd93c71ca628f41be959303822a340f790931d0900fe01d878700160004034816f0ac617d436d8083011a02749e383891ca60c342b086930c7e1d54a718a6d015600fc93c826b038230c454641c1a4f603747818e1f1bd6359c6fc886103b63d0201fc617007d02761c4831306225474801809d0b461d5c0e08cc30ee2066ca6d82f683371c2c9b5819a83830c4ca19417b8156161a046c6970b7202341c490df152105be1c48e0e81070dfc000406980020c44005803b00d2166494f87990f2e1e8c2cb837f07122f4c00e85650ae20f44830816f02f609dc0418f0882f7022c9548a6d20821a7420890592a2505be07590451ad2186a034c7ad00162f4c00e800106260c44034837f0712041401d856f0aca1a5c0b780170b2a1d5c89e82f70a4623d430b95a682df002c5e9801d00020c4c188806906fe0e24082803b0aca0be4801809d0b4644f43ab906124021dc439186251e2a3254784409d8b2a1adc36b93c881072a340f7808309a63cda041c0b91abd01a66ad8cdc801700044f48389072a35f48a58cb8800f11748904001807600042cc800700160274034929f071e0e143cb879907a216642cb80e70316018494f898721723b9496891e10f0e40b41788b6904821c2c38f850b0382193c0bd808302de12dc0f784a50b262134510416f87b605bc367812906d105be2c984d31f65020e8f2816f01063e9c5168ead1caa2a9443241c19bc2471c04692aa80d300ec0008599001602742cb878700d2158c1c783850f2e1e6411b87d9046e42e477291e103823fc417682f10396))) (q (q (ReplayFast.packedGroup 6 0x29c1d791251952027c0a190d90b7a044a0a1c0a700fa01440b78bbf028605ec028807d287230645a68047014e0ebc2ee815d02e631f416682d5274e2d7458e414380a2327c03e80a717ee13dc0a1817b887a174464c416f80fa350403c816b814e014464f807d1a8250ec5fb8c1909ee05ac0b889ec82d70144a0c8bdb0086327c03e8d4117ee04e405383fb0d9200dc63e8229045e319c02d8c45189d05a602880a703a2240437681e318cd05764e6804713a1050e02385dd0bbe2c2a089c051194901f60288c3880f3011c2ef85dd0c8a01440538c9f19522fdc27b81d080a301e4028839521f501e602881db00f2011c1ed804f0e1e1c6c2ee85df10fe15449bf896912c2258c3148caa80f301e4028801b00fa16e40ed8051008e0cf40b780f98aca44b203ec04700a20f6c33b866f2b4a01440ed804707b6018402f804f009a012c03180650d02177c3d6879d00f20004837807d149e443c489407d8aca05aa03cc90900a301e402881db02ba0e4c14b407980f2076c03e813d22be03e4089407d81f21a04337823d02d201e402881db008e1c3c33b866f02861bbc8bb8389054a05ec16a8aa3191601f20bdc04700f2076c337867702d201440a186ef22ee0e2415280f907de1604364867f0e3615ec4fd80a7006e32ac6288c75194605ec3ae81de82d3066c07cc1db00f21c6c028937d04c101e607c839702d21a0433780790479066e0238abd022501e607c805103b6011c38786770cde01e40cd86ef20921eb20cdc0f901ce05a402881db0e361a0438e839505be4e6ca0b826082d30e3c07c415d808e1c3c33b91d50f59050e023870f0cee3f3c3d64113960e076c2c340f980a230f2051c0471fb90146028825b0726014203cc1db2339014603c8051072a04f438783852225014603c81db008e19dc33780510a924f042c0859714121eb2028c66f0cee03e402381db0792028c08986ef06f6014436482a500f2029c01b904f0b72022461183e90f96066c89440f99fae028e1e486810cde01e49da823880fb0e2433786770dde029c01b83af0cfe1a0438383591886003c6018c2480f301f407c807903b60dd4827407d871e01e607c814300fa076c02386770e3a177433785e301460b7c0898a090dde11940dc904f00f2114c04b85950b05028e03e93b108c901f6387871d071201f47ce82f080fb076c07c814307124e4c18f8047067a029c01b870f0cee1c6c38e87150cde1c1c0ae82c90dde08bc00783d11806290456e807d089205a421d87bd0f92028c5d6415d83b6011c19e80f90cee1a04337823b02ba4674377415d8e3a0b8402387ad140201b450789bc8287011c07c84170a6607b42ef85dd280a4a72089c1130f5903e6135828f02ba076c02386770e3a19bc2c38581034a15541ca82df1482000403e838501f21bbc3d187b30286168a07cc047050628045fd8c8718ee03e460e426b851e05740ed80470cee1a04337826b07321e743d686ef233a08f2135c1db02ba0a3c0d2826b0b0e19dc33782c90dde132c15842c9808e0b22147c15d03b60c1c023871d072a0b7c000828e860f05740ed871d034a09ac18382df051f4e6c147430797c230ac646837f185e11949c182b506a230320aec30703b60c5c8ce870f0e3a0e241bc815d13b50c5e023833d0cee19bc3778a01071e3102183c1db071e011c19e838922a20d120e8c0470bba177c58681d083b7172c0ed42c994023102147cbe5137d076e2d98c3c83a3011c2ee85df169105ee02380a70bba010c5ec8bd112fa2f320b4c1d102d231520aec15d03ce0bba023c04702f60c5a023c047062a096a04fc5c30b6e3292023cc3903b60f24340866f008e114c11e4047808e027c33b866f0eea1bbc50880470eea2d9a0edc3c9008e1ea40ed87a708261a043378f690479076e3378677008e1dd437784ff013e2e5405385dd13d6280c1da89ce8137150404d415d814e0ebc387871b0e2a177438383591f85011e02387a91872069461e40479872011c18a82c902b9011e18a825b062a076c0ae86810cde08e49cd82b5008e309c0f08c22808f0fb41f28315054a05743ac80a7006e309c611830714e220cc12187c31736011c61041db813e1ea418a815d03b6126c82189fd0c564b3c38d82610b02050c18e8599149e0a3c4d589ad135d076e1c6835907ca0fb41f8831502ba20340ed86810cde08ec61a8c0d184630dc053803717fa503443787f1008a1c1c3878315054a1ea404f87150b0e160471d843b0aaa1b243e8917909622f24121846718ad0fc618a815d013e1c741f882df27360d121f8c31502ba1a0433783f10c56275c18881f304750fc63d480a7075e19fc33795d5045e027c18a83458e3a0b841a2938e87df308c06c8bac87db30d406e8c2280a3014405343eb8afa4eca141cc7b1902262c5f541db8506311c0ed8c48854b0a9461b43e98092010c5ea43e5814e0fe41fd8c96868b029c1d79026813f0c5c04f817b8ef21ea438e91e1070a3fe4949409f862e027c1e483e502f61ea48ce8c38833703545e4409f82f60f240cd809f04d505ee61c83170f520d1404d83e9282a05bc0a081210a8a1c743bc82dd02f64eea1f2d41502dd0d161a280a7075e19fc337845f0f52161c61c4345862e1de41f483d10bbe1784ade8c03001e029c1d783e5191200dc38e834506b2) (ReplayFast.packedGroup 6 0x282a046c1df0f4a02342d98a5f267e02f45d08f1706c22bea05ec37906ce08ba046c1a50b0a002c2d987a90f4a05ac99f81df0b0a1e1c11a80bd0ad20234143823915562b4c5818b71037205ec5af423995a2379a046d12104720904046824d04b621d441b8b03016e2a6a12dc25b06ba2a7c576864915cd096e5358a850c9229fa126ca9906ba2c02120d49701163c2c5e992a9177a0e247aa82ed00e2385211cc3791e1502f60b780bc846b29945118a4b148a28a4087852d02f71e0c5fa87c4817b05ec05e422187060de42178ceb0d9e334478241a58f52161400585b302d606940efc359038506963bf81a5267e117496381df06c22bfc54e8ae515f2043c3168e1883bf298c5248a211486289c6c28a5a817b32e47a2901f071a02f20d2c16f1e2d061e21994f0811b2bcc788838d011905be1c18ff6817b1b3c88f400b8b0a002c3d485b3030e05bc05e418789d6148428f87530816193489c88ce82df1e9400587a90b6616143c3816f030e06942b492af00ea01dc1d941a5801e05bc04387870552077c21995830e220b444d4807700ea193435e81a5091d077e0b782a90f0e077c5338acb06320dfc1c1837905ba088408d802304690886007824083bf003c043878703be088411c8a5e8443003c0ef80870f0e088411ccacb06320dfc1c182dd04721c44168824180de52bc06480cd0be609b4134827284732b2c2bd8439046b0db40674221801e021c3c382210e220b448e494ae8443077c312857b00b61a8c3c688fb113e472481a8b1f04f5077e16a83650f0e15ec33992e71c0219120b7c121023e28144f4807700ea01bc014802309e6193447895d9227e2b2c52f8a670d46066c0b7885b044105be02d835b02de42220cdcbc306f22f1a0c3d1c9150652bc1f540bd8f4a2864058862514221a8c05e417ba832076a005c585001616242c2816b89d61d5c29041138d46162c0bd878c801718943d4800b0f4a284450c86a3016202f63c688f910f228544f6900b13e102c639d841c80171ea42d987a50016070c1ac800b8b0a1e1c00585690ad6044c0b581df017a02c40c384c48163131411a8f0b151a47948908363016102f60cd839903ee02f20efc00b02260e0c0ef4235a552220454186bf1be5077e1b3836d03be08be03d8f0a83bf0d6c0ef912103723c1a0efc5850f0e02c6262800f0d461894a0c92a917a622045418755038a17dc51a80b11e6505ae533816b03be07dc0c3839315e60cfc05ec2130a9a02f20efc5850ad615a43c3839903360884a8a82050c8a22046f092a92051066e819815f04260aac01783ad161e102c17b8755230d05ae1b3822e8227002c1c683790226066c2c2856b0c4a1e1c1aa81df1e2e11740b588e310ee2e8c5af8ad30c922dc20b5c16b06ba2b9c580900b15d9066e2c2856b0f0e297c53386a300b605bc844835503be11720b7c8f910a228845248a630c92290a089c11306aa525c78b816f155606e4709416b82d629fa0b7c36115d2189422e943f040a220457c94650376237445c88f92a8e2b820b5ca9920162a12089cf330336297a02dc73b0e86291a005c585001632e4a0c805b0866576424a8a7309e219f40b5405b997250647298acb00b502c605881130e861bdc5ab8a7882272c5c24f8b2c80b7003c2c28bc319721e1c117805b045a03a4112844b16d24eac12f81130af5016e0078bc3045e32e4a0c862507320be402d823526de05bc13781cd11022da20b7c57b0e121c7c3888113037648e40b7869f04722ac45328a611156297211cc19b173e04243b0423589ea1174519849f1475016e1178f030442479489081ef00b6545424f81bb0e6628ba117c36d0443299c531873b144e287c6048a20801716141c4838d06f2002c21981d083bf1b146f9820504e2431c247400b8b0a2f1c0e884390ace2ee400581db227e033ca8a888083b73c5c74781811ac1002e6d1800b198a2c4c7a28cfb223e3bb463183ff03c237540ed81df110244fa0efc67b0d0e09d424c8abe83b71d541d3824d0c390746446857a80170d34a0c8221001619ec13a8a6708ba289c5108a490c16290a005c00f045e08d43c3857b1bfa1c2408986110015070e18490be83732e8ca458b5e834b2c3c179419b9472127c518417b93a6284434788fb113e3e2c368416f801e1e1ca01905702d24eaca6388f082d716746a84169801e09020aec4b910cd050e357832e8257052c3f740518e220142089c7111ad9029e1ac84bc814721fc6eb407d80fa47ea04fc2bb14e901f632e883e80f304d4095405ba17624b2028c4f30fa9011e1b08c9c806b00d440a400f801e027c03e80470a21003e0288c9f00fa029c01b83af0e3a028c81e81131952016c5a682b5001e30141ac804511ce0e4423293b518e1016e0288ca9014e0ebc81e90d90876327c03e867f0cde177c2f08bf700f213dc09c8f6303863244376816900b602245544113814e0ebc02890d9008e2af2051c051193e01f40538037014632a40a18b4d056a003c602804511ce044a0a1c0511952327c0538bf709ee011c03e8395274e2d6a051c051013e01f405181432a022fda0a1c05102862efc02380a702ba10f455e8c9882bb014464f80a709ee050c5df80470e1e1c6c58489c90c7605d463e833d0a41050e02385df0bba05ac3224113872a31c204fc07d00a2)) (q (ReplayFast.packedGroup 6 0xb6e0078a7a85ab003c7e6422b801e08aa133c00f04cd08c6007823085a3003c46d42cd801e1232164c00f12f50ac6007942a8553003c1eb42a5801e190a14fc00f10010a760078538852f003c449428f801e0ec2141c00f28f109ee00790a684e7003ca66426b801e1f5a134c00f2881098e00793fe84bf003c4d4425b801e4a0212cc00f2805093600793f8838b003c0e24241801e0b42119c00f04c5088600792f6843b003c97c41d9801e48420cac00f256d05ee007845482df003c7fa4157801e41c20a9c00f0d110426007872080fb053c9bb400b801615f4084807d13f1044e0ff916a80fb1e94084800b0b661ea43d58a1913da285450889b10e4e1cec2708903120e515c150807d11f623dc43a88c911c222ec85191230ab2155c4f0815702a6195c212821d13e247f450694d90c5a520c0ca83cb2b1e1d7c0ea954a82131e94005857d021229340b787a9001615f40848b7b0e76044c0bd8b2f2a8e23dc806822115de0d848ed8757156e0c24151906d06da0764ae88a868443002c2be810902262d0c2d98757236e2adc551810f1b9105ee2be8b7b16861c9c84c858f16ee1eac5bc862d02f62bbc1b0875711a21ccc48583cd03760be4474828d20ce0bbc06f867d07060de4710417b96f22ddc5bd872702f623ec47c88bb10f25364a6881bb05f20aac119417ba1aa2dda084c1090f5205bc089800b0afa09343d5817b11f623e447b88bb2146090489d9099044221e44288a631486247c48d8a2714be296c20484e10e4e05443ad9221079653442ae829d053e45cc17f8425084e1ec20bdc7ab02f509363d4816f0226002c3d5817b11f623e447b88bb10f2428c120909914b6298c5218a5f28ba536439382990376534417c82338eae44420bdca6328ae297a084c16f029e1ea4089800b0afa05ec0b38e8f029e163c119889b11fa1eac0849457245a2bfa0bdc16f029e1ea4089800b0f560934119889b11fa48ac86a817b28ae22cc59c424d829e140421d85a708ce42648db824d11f623e447b889f10f2428c2ac920b0ab61bcc37c895b12ae2d6c5aa8aaf16b2195ca68862d2906563c17d82fd0ebe0374a37424da45643546009457172d09065219123147108ce9bb920b1651088639d874114b1077e0a7855882df1ea45d1800b0afa2df408985b30f562e841108b030eae05440b78aab1546059c6d8416f96fa2d7c393816f167a448c0ef889882df299c151830916062d7c84c8239153605bc1a683e7036606bc119416f86ba1c9ca5d88ad02dd08e63ab8fca844316cc3ab91b715462aac6e441df916205be358895f1726068ca3d411380161ea42d9857d22761eac0ef811316862d845bd8b7909be14b43a19457084232840b788f88227044c5318a43149208762968f388227053c0898b9f16da087432f84d68227053c351811317221cecab28b4083bf44ec0dc8ba316fa2dc45af8a670e7e4a240a78ca11d9a4e5c0b38897236e46ec569416f96ea214443c91bb0d3252840438ab68213226c47e8b9f244a077c57d40838d461aa45cb402da44a297a005c00b0b0a50c4041800b005a50c41d787a90f56274c4f88a1513da28444bc887b10fa218c47588a320162784312862d294e2832041c589044100b63d2800b286216143d485b3005a0ebc0b78a4301060884524408394c625e443a887d1ff623ac8a9900b147210cc16d848f0d7a102202dc6b92b3100b63d5805a804f009c016843711e1016e2d9933f001650c42c287a9044250c42c283af049a020c5cf8b5915f62db439d805b12f1020e2c280830482032418c8109010e0aa41bc837f292a4a3c98a861c810708e4041424d849a15ac2198ba116062c9c0dc8b3d029a127c762424d97422c9c5d18b5f16e225e443d887d10c623ac451900b167a18b424786bd173908863ab9348810750c42b59497078601cc20892a9136a45b411084c5071a020c4bf42419596506465c8379063108e6a4b92af00ee0f0a11ac14f29322bba005c7ab001508be15182f2843b297c0a7873b0ab6226c47e922f1526077c57d90d512e62e5a0efca5f0e7648bc549836121560696a8a8b9682f72e644b98a9682272dbc5c88ba2815f0dc43618287015e485205ec14f18c90236875800f01c60962005c08d001602c63d28a18811b003c046800b0f5216142d980bd021616144d880c9136202c48db8a1513da27c44e194a300b70d849e688748017023400587a900b616142d98b9f0f0e297c0bd9487022505ee0078acb1e7e4bdc18c837f06f214ec3ae821c8193048408f8a0500de008c27995d901922b2a02dc00f011a16cc2c280bd00b61ea42d987a503723ce20b7c7a514cd044e77f816f1e7d016e007808d0b66161402d80bd900237da02dc7a9001602342d983fd00b6042407f92af140a521c037812f255202f477f8f3f195e0794089816f8eba3ce2089c999132a41e2084c16f0631016e085805b14c6290c52494a310ea21f47fd88eb211651ac805835b05f2566c9b292c708b902f604892f2811b0234508808d02121ea400580bd03860e347fb40bd8b0a158405e4109811a284404687a5143216143d4808d0b66285499f816b0e76042435189b113da27c44df89c309be14b46509190817b003c2c6878714f6380439c8a190b1a16242c580bd022618b450640bd93a2285c4f789df1a8a) (q (ReplayFast.packedGroup 6 0x14180427b800a0dd210ac00506f507ee00283228017001400541ab800a07ea013c005004d066e002819a802f001400b419f800a29b20b2c00505c5046e00293d681f3001431a40f3800a0a2a04ec005077d01960028bbc80c700144864061800a2eea028c00500a1017e0028bae80b300149fd404f800a0852026c0051755012e0028ba680830014599402f800a2aca010c00511e1007e002802e803b0c5c79d4005924206ac0028909009e00848e2801b8f420002002c06100be013c0c5804b0036007400280f90706278a00ec1ab009e0084031805f00ca136423e827b01e5006e0d58789009e0084031805f00ca02749db82090d3a006c02c84d88037018402f809d03560d549db869d289610ec027818b0042010400e801b0096001436c88c706fa067c4f18e2d1c720d240268d5907e60dfc08e801f03aa00dc1ce8fbd0bca21b204ec1ab00c2017c027818b0096027400280f906ce278a07cc0f9004102760d5806100be013c0c5802100c60074025811b13c644b42b2809d023a0d4c18d83988237013c03180f300be019426c802108e611f40d5878900c224240c5801d02ca0a3422881530672046a146c165197a24220b2c04f00be0084030818b003a44b42b281648357007400d816300c2017c027818b0096278c0d5828c809b018402f804f03160132146c0210f3a013c03187ac83570184484805f009e062c025801d0036058c4f183790356046e08d8cb88357018402f804f0316012c00e801b02c6278c0d583831c5906ae00e801b02c6018402f804f0316012c0d5837d1ab200dc0cf806300ca4b6c71c83f30eb2278c0208f7b06fe0c3c0d8811d1936455a0d5c06100be013c0c5804b003a006c0b1912e80b311f402c416582360272027c021003616cc00e804f08562424030801d0096278c1bc811b1c1d0276484801d003626440b18909009626446e5833b0bfd013e2df8021809e00844f2806100be012c0c58acb013a3cec9d08444809f00844f2804f00be006c14680ad02ca02740d585d1088906ae01089e500962b2c2e494fa82cb006c01089e5003a012c0b285d11595008602f806500c606ac26c80610316013c010851f089906ae030805f003a006c02581ab015a11241e1801b004200740258385025610fc1f28e2708574cfc0b143e58042013c02581831b290f0e032806300be06ac26a804f0042147c00e801b0096250c4a5896707ca127c6cd80b902fa060c4928ec90fc23c3a0d5c04b003600740d58165009e008428f83c308563b347138ec31a9614140c1894b0172272c1b68924885724240a7814d12690f0e00d801d0356059421790308357456438f9357003a006c0b1857d1e760e1491340218356008403080650aa6251c2a540218042019403081ab266e153c00e801b26ae10ac0b141ab80c2017c00e801b009605940d58aca8043018402f804f009600841e1818b0b9a1714248893d128111262258aca804300841e1c01b00be02b402584491595008600d805f015a01840108065031617342e283c31a1d11560c18e2688a70a7416f444d809e3cac71f8f3912624412225c11b0889112604e84459212007400d81630096131419d935a887b0de44f1404d809a012c2224063a67e018a215c04d117d018e21e8063009e18f44c287a3134a1d044d2892b127e24241878c091265018e21e8909009a007400d804b00c6019449f899b12560a540b18921029a1e8c2158985089224cc35889810c9618a474c8ea28893266c4d2873b1812242221ec36d087911167158d4f02fa39ea21fc04f1f7e398c2828fc6887b01340258b80886b0d84859430f809a08be3a5830f045d10be02583851595033e1b380ce833f013c025819e8857013c02686b324f1109e08290e702c5109639d934126e5108691a90a903da1d4c35e94e3249e55bc1dd84ef0a8612fa20ec08717660422103c69d040e054a173c62705cd1066043820b06f6055c85b44178e5e53f21e4c6ad01720f22067c467019e22a2209c40725b11016732817d1b150b3604982cc87fb0bb40dd860c87f70384a8043f9913223ec81143e184422b2a1ddd0b50775084686e8ff304220f845de9238874b17e41d2830687e30ffc97443efa822026c81c400f8b72003c01193e2855311fc15443ed846e40a481a87d887d707944ec43e983b2506204bd1671551003e2dc92db012e1a5c00743e5927634e2069c0d31ac10f6e0a88c330df61be437f889b267a19a432f955687af43b42ba43d1a4762e0a1e5c3f3087a21244bb43758b6a0dd21e4c46f10d610fa1dac1ff06ba40fc41c916a87671a3ca5443b18a56490a180c00b0ba502568dc8095019d029e05383ac85a704cc1698300875b0c240b64197881e065c0b643a78ade0bf21c8c7432122139c87e437b841634fa00cd0930031003606b846b001902f64d989c5017a2bc21bac5b100150da69b384910d7a56f2146c8e928360a321b2c49905e50c8e55c8323005d0d46134914321e1025604a8152868b1a9c0ff921b0dfa2f5a005c5c700150cfea9388c884db458c13682668077053c0a88a26801f003c01d4059801e01620fac00f03e90cbe0079510863f003c1b4403d801e00f218ec00f1be90c5e0078434860f003c73c42fd801e269a17dc00f29710bbe007905c8343003c0d042e1801e32ca16ec00f1a2d) (ReplayFast.packedGroup 6 0x756393873b03aa13844c6829905420be416f8875298903265a680c8888b4d9c382873487630ec447e44319d7a3ad43678e9c87830e3c0e141538db61b840a941418282005a1dbc0011361027699b858b0139087601e89b0813b10cc3c3857d0d324d5c8ac90c9124e12e423094510116041c1e0821d013a0edc10693c6884f44044b2914e881f03540f0840e88430ab4aa9440f84964612178c75724de0bc2138c5bd22bd037e13780df04e1102e0b389bb012240540838162847b081411e867107d909266af8ee104923bc21f9c30f0f590fc68c5917d221a01cc80340ef81de324a1ebc69508bd084e109876a81c7038c2a6918a879703fc08c899c81b30364125881d01490f0e2228eca875b3ea472b81831afd0e9e01180290eae2d3a19dc69111ee403437d889b0675067e0cf8b62871709f413f87c28703274c1088a10868f15840104339911a15ca193cf4d074e167a168c7bb11f223b4441817d0a110b3682d820b00ca0bca040c359010104b609690be858b1a74166429387863c0a142c709089103a607482d080bf1c9445b402f805e017a13ad4fb07ad04e613d8292822b04e408a426786de0ce20d5c71f035503b62de80ec846b17042104223855e1fb2060d0350181078e34382c483bb1d4421840a38f06235a020c041014507563c08afc82ef2de457d81771671065e1b088f2823b210c56f40bb9f56381c0ba8d06811f3964758817f1f5501e60018c1b18761e245ee86850cf20e141cb838f190a31a413a8c7f0302092c1928a1a8007000c1108079011e0e2438c4097971e1eb2047c003011e306c110408f800601e41a382210f0e00ea040c3e70612118a01dc235007501e6047800381020e1403c84270102025c09e800300460d2408e400380f2065c75084270102025c74b8eb9048e38940ea8cd501b20384a808aa900063b1c9778e25017604cc1ca8ea6817700ac02280311836077405d83ff07e63b447658ec10a2e0a72001c4670b9a11ec0018eca83bb036402280312309065e1cb8080812f038409e809707160e0412e80c7004a008c1d6811c812f0384a808cd50c8e00c471280e1027a540475080d90ba23b1c2d38045026a0ffc0cb8c5312aa102c75f8ec10a0a0f2c2338096832f3b1c7508ed11fc2078c05d84b30486119c928408180f23a32001c0031d8101e603c808111c905be240826702de09320b9c1412849020603c842701c20db48b380c680f305cc1c780811e6e0e2403c8ce6810305cc1c783891dfa065c2078173071e109c61d8e3d1e2a0e342f88ef1053a1c0c152814101f6427c77e812710ca1fac15a8823023a020412182808103008c193931c80f305cc1c68173071e38f40228efd026603ec84f81270fca1f240cb80810fc60fc479880310fd6208c77885f1287a01e4142843b1e521b24245419783ba078476d82231de105ce21389b7169a0ad4225840f02e609740cb444b872a26da207c349089505ce66d8443081e05cc86b8fa88897112c4db838905d9112e5a6842688931c4412044459a1a05cc7db4443999a05cc72b403b80762932213c991084e0e3c6808e4102e6331a213cdaf19aa05d4680838f132110461268c56881f33346798cd51a0a219467c42d185a2086c0bd400d87e600321d2d3f1102602ca004cf711b3e39d47c880091f4107ce36492ce825b104420783a503e617e43a5812c883b4bbc00542e798c215e42198f7c8423110c108868f1f16278420d8a19142a1cecaa38a19142a1a9447d889f0da218b4506951513720f244d8421193da1ea410889e108363e2c20e8a0705ce283220ec21113c211247c5868f13fa283420e90d50c4a23ec4319181075e3d72108c449088a1d244d889e11f161ea420d86a50d1e0f244dc86bf0b5e23ec3c989fd06b6109c108444988862862222c443143226c44f08f8b13e2106c8a988c5079223ec5068d471371110e221843b061e161a221c4430f422852221c9e10eb2110c4f687a50a1e1edc4fc444393da1d647c5843b0d921e9426881851fce01b42a494110b2e224458d9073255219cc3438383047910fe0c285a8885f13cc00f442b8d1a0ba2146c6850519109e46987b9239910862e4800a883b12943a088c28833053c9cb43bb8b360eea02fc16100bd0f961a7917e809702a4025431799be0c5a1f1c10f1b5d0b3616687cc87873a0c0b88dbc877f07145e9437d870a3aea1bdc68f0d1a2c621a9c3612bc907c66d2847712e1079e0f381f086170c2c0d9840e85ab1d5c16d40e581ca0b521a4c30905d90ceea9586ff06c247c2086c10d24da435219cc75116fd0b0e1f1858f06a6147a058c0b10f560d2439d89ed0e4e14a450882c30b1e0ce4506862d0ebe376c47042c393da0d2439d8727067614a44f0954711f221e43b1875f05f218b4506875305850cee3d58541067614a4a8a89b90162284450a89c30e7607fc1af908b088623dc503900d0d62498c4df8ba922d60d340a5896d06ea162499b84eb0af6223c0314375a93226c21a9c58f06710cee3d5833b0693150450a433b942228344f689c30e4e14a431680b1022e109219cc3e308410c8e77980d919d105be33e867501ca05ba18dc22107d90c5e3579484861f16cc2e385cb0b860a2a0aecbe702b90c063d28a50800b001421342e3800a1072146c0050831084600282108517))))) (q (q (q (ReplayFast.packedGroup 6 0xd8484588f911ee140c80689f122d64cdca4c414186fa3cea09ac30f299504b652187b71499040e398816e81f314bc531405580aa0a2a072cccf030632da061c59302521b3c06180e51a9a05fc69d40e58306060471440c38252164c3678405086102b63c3842f05c502062c587f480e715b407c40219c1e0efc6e5401d850e0fb2004c359038606cc0d780090d721acc0e786970f4619f40fa8359059e0074842829520524f1c08c8acb16a5007609e8987243e54ea004c35921360d640d78309010205b41c2835901020a5418481c30f461e9c34b801d2a7640d434280090e2604b41eb8021026a1b5c00b402184161a140d781b703660f2c2c18021068e168c70086b480130d6414a801d2a761a1418481af010205b40e187a70d2e1b9c0728d6f079600241758499051a0b6c1d4861a8013462408182b50d92075c0048e2d21fe06c2004c21d2312134c004401d86b2020414a81c30f4606dc0d987a70d2e087c08c93c703ea2b2c52880c30e1a1d5412c801d0dde46242dc8016803b192c039801d0159030e34b87a3043e07d414a8359038606bc3d3808701864f24653815305b6055c12c83ab003d030e8c4919d002d02060e180c306da261c0404135827a050206dc7a506de1d4497080db090a06341b792e10ea2088c0ca813505563d54808413586de076c3fd867d0cda2f4c09a838d071208ec4c982ec832b460c0ee418da2fa0c6209ac1db17a6131206dd1e1072a20a2035ceff11ce3ce2008c30f1d9d00362c480db149a0044006814b01b61644211855b031a36ac533401181b6163c51c400d8b7e09ec71e85bf04f616ec79885b71e6e0ffc0018d5f01ae010c746807901b614042d38135001a03ec8d682cb1e5214f43f4851b0a3221643e993cb0022383c6e38983006650c421d84b5071a0e2c778401184be3bf43ae82f51e7a3b6c0ca8307023d0036006801100d5036e13d81a701b6000a0d3c0db0b7e067e13d912e81b716240b380db033b07042a640db84f6163c06d85bf0b1244bc0b383670bfd01e64f38078831f000c897418d8f52298a0c3c41b079105ee4e3821113b905ce7fe877c82df34d4852404980920114286414f82de09b2084c2a705c10196343867b087210dcaa4806504f213cc084413f85360d84198412b829e3a3a091c2fb041a5522078c6a3067e1b42028c051024615ca014c74309be03c2011c0290046071401040f18e5e4642074c159066d036e8be800281a70c2415194b0815310b42be869d01521322062c58b06da405c809875707ba08d4a4b8187012203140cf40b38e520a6c4a9408d8f4a2c9a044c29b0e52236202bc12b139611546a5405582e61162029c17b19b9013656589b0804b00cc0989184802700940098449187e0882009c08d01a6014c77180250026034461f80890cda19f42088d6101aa3bcc0f48225045201549d59069039e529c0264055804a02243368c3f011a19f42088d6101aa3bcc1128edd0452014c771867b00263cfc02b80550876113c79185e7016606b4405884707720e6c1ce8f2b080e186423c40b39e160ae41c98efe80a7014c6b080d51de602cc12783831e2d02ce0298d6101aa3bcc012822500263cfc76e80b3101e0e1c06d940b1e45036e76e80b3102e2174407838701a603440128bcf08ce10342278edd00a6358406a8ef30026015c61f80db20d23cac450890507b1036e17783a30bca074a069c0531ac203543768ef2819708d40ce408d80a6358406a82871de502260298d6101aa3bcc0128c3f01d1014e01293c700a6009404480d1187e03c40298025187e1a1c1f44053804a30fc336867d0902104435c804d809a067479d404d89365352012cce901b63ccc049804d004a1eb467480d301b63ccc0268323187e014c268869d0119014e3a88383090900963d0804d002633a406980db1e66363401280cb0eb2014a065c7470c41014e191828719d2034c06d8f33009a00947718053187e0e3478580cb1dba085c113824d0d8e098a065c18f07263bfc15c8302804b33a406980db1e6601346c683230026034406587ad0eb20092065c25d03d2544c9ec40258646034467480d304ba01340f480db1e6636340098053187e0e4c1c68eff1e16009423a8481056253b476e81cf05720634181402584ba0e341c993d301964f442688ed7004a34d49838e01252d01361918ce901b61bb47994013834e014c02a80d1187e004c0698d6119d20354779804d044a08a476e8f0b027e07dc77f82190f5250b42f28b2b0359086610d822d044a1bac20a84d91ed24e3482a842683ef004c6b080d507263bca009c1a700260c8c04485b91e7503c60bd80ac8027069c61f80f10d3a004c1269375012708d479d4013834e0134102809327a6085c10c823f08ce3b747858f2b027e004a078cc3f034e1bac0268d1f0916119c24084751e5608ac1588f0b1dba04fc07882050027004c029805506260bfc77f40f19a3e03c40fb824d0f521b8a0d3c0531e663be422480db19d2069c121825d1dc608941148edd1e160a8477f82b90749069e77c83931e66036c674844918ae3be410d8c3f045a08cc79582291e16089476e846700a6015477f82b905fe004e02b8055105a20bc4298387034e49ac0c680131dc60f643029086827f0afc15c8dc9027e3bfa224cf3301ae3582150c3931df1) (ReplayFast.packedGroup 6 0xf0c17884d2804f27044d840238b02098438487170e22161c2168023004e0e5c0d580e7034d06ae2c08587085a55840e841a7842a3882071c2211e16038c65c416382c60c3c216858082c7058c187838906f207442c04163861e038c1fd8f0a81c7069c110834d1dbe069c1a681ab01c6024407f8163073246dc82640e3812203fc1a680e302c506ae04880ff1341069e1fd94390b96000a0c6c6c907e505ee4f1914b0bfd04b6af28b6b173d045e2e79260814b34640528cc0821b36a40ba8e58821304cc0988df081f33bb49fb8d6e81e3015453340e983f22d1a051cc091361015602a8a5f0f4a29443d08a63021228e409680f1113e03a450f805514be03e499f8a270146295c3588a210536042451c87a514a2567432a8653094a19443d08a6306de22ec521928514924d343ff86bb22fa281452d89b129b2043c0dd8c2881f301543d280a314ae1e841b7840901f24b82084c7a10f4a0dbc3a884850146295c07cc6b1076d028e3d08a6306de1d443d28a5101e2227c458805514be1754346863129561c942f58a390346509ca98933f12be29245268a271442139c39f80f9014503c6180805514be03c42528a390d82169c05389b081e3169c45385a90f42298c0c28a4281d31e944d880a98d86029e3d0808186d61fea031c03b136101563648250809b00344d8404b82a226c2014c02913e100de3d080370f4e284201bc02913e21ea450c86a313860a7c4d8816706c20d4c47d8819006e26e40ff8117070a08bc2c081bb2a4a44ba01bc36d260900a60788a19006e0c543d3874313861e0c50886a3009626fc14d89b106c21bdc47c88f7201a01340dd89ed09be105c014872d141a19945039515039645ac34d8103137214a4168404d9386012c01b8315009a26e41b682ec809b26c41b089bf01d227e414d874b062a1d0c5d48d09069a052c179871f055e0ab40d580630af209ec4fe91c113d9012e01b89c30a020d644af81a30d62281c18a90bf010e1e9c50886a30e9626c41b086f7260a23ec45887a90096189483d8385053a3d3461f404b8d1a2b644f640498d3a46d4025801e806f04240c68359014e0e0c4d88501031a0d6435882a3021a1d0c4e1810913720d7c357908911ee403485180f10f560c3c1c2803702ce0124508900106f6069c4fb404993620d640e1869d0092523c9e3912e809316940268c5722c6015201bc10d061e06341ac87ab0546213c01b94cb0702466438880a8806f0434187818d06b21eac0e183cb0d3a06b40bd9015054a04340c6835903860f2c34e81090f561ac44dc874313860d7c3579089029606b40bd858b02320e1407f8163012235bc47c8883099a0124187884f06160c2415a80810c9e0f1479f8f23006e01aa0d6c467070102060408380834f27d417489f2831b04343a189c3021226e44df8ba9142a03743d58a10822f0d64053410d93fa043450a8743138604244dc835f0d5e422447c8879022e26fc5d480dd1421045e3588a110da6281a004c00912bd04364d889fd0e86270c08489b906be1abc84488f7201a23e443c88830a022854297810d13da137c81b921320160b443038a0c821b26c40ff828922d60d344df800907cd04264e18287040a04341b6951502122834aba81bb0a0e1ccc4f0862505ba1ecc4d889f9024a274a086c11713850426508805d80ba2852056c7250c520432054c78702120a3c05681b7015103c63d080f1138606340b389b10b4e14048568a15293214bc2c08eca831b169c28081a7215a1b244d889c3142a0dbc3a8852f2a6227840c68195141a54544dc41a78f4628420cac467048655048be92511515063650883d50d5627f450a852f0f2905be3aa80870f0e09020aad4a30dba51aa078c7a513f9037606e8a0d01e205541b7911482ab0d6c4e1829b0d924dcca8a875511f223dc4d889b9201a486c4fc8155070221c435e89f12a8a27b20aac29b26e623dc80689b1243627e447c89ed02aa278443886bd2a8a27c20aac29b26e623dc806921b13f206d44f6815503fe23f43dc88f910f2220c47d88190e761a8c3c189030e52095413e827f02de27c42748029201647dc2ed863320fd03c64e1829b01ba283439486c901e22864a8a89b9253223dc47e900d0f7206d40c68195070227844f689b1293205be99b816f13f906564388374831b270c06e8a0d0e520a6c07895151372286494c88f906be1cec3c189f110f21ca415a89ed09be51ac64188d90576498c5f640f1aa2a270c07889f90f4a27f44dc818d284e26c40b389e129320d7405c8d43094a458c75a418d93e21cfc4a989b081e31e944fe874d0d764b843c286c92a62165c1c089e113e242b44d8958d0d3a14bc4dc80952a81037615a834d0c0a18b402e911501e20be415c82bb06de03741b78785050e05fe11e8221037d037630280dc81e3181402e911513861ca445594d10376238447584f90f7226e41b787510f4a27f407889f92a6227844f6816f894a10fa078d5db136103767f881dd05da079c0f68dd880bb283406e805d267e270a06ec72713d9017602e87590f163b6202ec62d0bae241c481873b0d461dfc0b789b106c22d9484588d1121603c421281e111f623e41fa80dd02761efc02e829b10ba461491085032afa0e7c234942282df18b439d86a30efe19643468f6f140e1ac44df829b1362)) (q (ReplayFast.packedGroup 6 0x68eaba802c833b09a4016418784b600b20bcc6c9256505de364904482c31e9c016415d8d7200b20abc6b70059054634b802c828f1b2436341418d92136a09fc4bb0059048e3d1802c81e71b2432240cf8f5600b2060c6ef005902ce29881d4815b0d8419d40a98eae41da04ac7170509020611a919c80fb40a4060407b84d6161a023c57d013a0572016ca1100f600b40238095015a2e84a138a5f00fa05dc0548a9280fb284404a80ad1742011ca138b39005a2de403d8a5f00fa22644358b83238a1e8404080010d8642141a58a93071e06cc8f340ad942205e403d8b83005a2de42a383da812b28441ad807b170600b45bc836706de2bec1ed8ba080f700b45bc80470f4a0c3c5d0807b15f62844006815114be059c1b0814081070e1479d407b8f4a2e84023807b14be0d8c0ce8a9280f7011c508800d061e2542020c30f202d00b6023829f008200b42b28595167202cc5d08a5f00f62a4c8be8363017202541b38d8680f7011c14f8acd0082165459c80b31742297c508933f2a2a2bec03d878f172d00b602380410b2a2ce42c48b830166297c041802d028e2c8c6f18ba1219e061c5494083808e0a7c5668a5f01662e8457d83610082165459c80ad11ee403404140ad886a2e8204acafb142201ec9334041815a2ce40598ba114be0104549809515f6066c0b080ce812b297c0208a93008e0a7c56680b317420a6c04a81b71a121cec4424095808e0a7c5668a5f015a2ce40208a93017213ac5c180950af6036e0a583b4812b1e1c339867b085a00e404a8de31b35010602380ad01b613ac2bd84390cf619cc3ab836d2a2a048c02040dba67e297c0598ba115f60d840a58047053e2b34a8a8b97215623dc80680da815b02cc5d08a5f008e13ac809956f02962e5c0568afb06c242ac47b900d053e2b3406dc07b027d02b60568a93041e011c809815f02c21b1480b80db07ba08d407981c903f5036e2a683732026057c0b0843305921b1480b84eb071a42ec0e4801f03f60f7c22892fe816f126c92c40ad808e404c0a58a5f01662e84275956f172e1d0491788f7201a02dc57d8a1106c61d5c14f8367159a2a8c0568e06816f02cc5d08a5f06c6011c089829f159902ce023874f0b2e47445498a5f0ff60dbc36087ff167245f405c8d8906ba2bec808838f2b45020e8ed8a10808f2db40238a93010606ec0598ba10e861abc52f8363211223ec40c80b701b62ce405c88ed04ae2bec0fe902e81b702dc5088047152602cc5d086af16da297c3a18363211223dc85180db1706020c0d18acd05460c248db8afb029a13341ac90bf07ce12643aa815703be2de20abc0870f0e532c22981570839068e05b8a11008e2a4c0598ba10d5e2db452f874306c6422447b90a301b62e0c6048afb0346162c0cd41a3942210645bc40b782f228440238a9301662e843578b6d14be1d0c1b1908911ee403406d8b83010606ec1908c0911da02dc0b38acd01720d341848b39217e162ca0a9439032b002c79d40db9422297c0238a9301662e845b6874301b62bec6048acd0612221c47b900d11f221441ac814d217e06d408586f505ae2d6206dc0b317422db43a18047152646dc5668a5f245e23e442881bd16b102ce1b7875114be284444587a50f42011c00080da8107020c5d0836f0f422e7c1338acd0ea2011c54980b316f20bdc1558afb06de1e945b687512a622ce43d083d1008e2a4c52f819501720d7408b8277019a355a059cb6d0e7e1d4417b82ab15f602cc52f408396da1d0c0238a931422020c5668c0902f34cfc57d40ad821e2d62041ca11010618140238a9316da1d0c52f91b7245e069457d88fb029a342445888bb0dea257c358822f03462e342928645173e17acabd80ad02f217b4769868b16462e0c59c83af04f643220d2c14b0612020c3028b6d0e86011c549922f236e23ec57d88b11a120d6437a90bf07ce08bc35880ff02320d240d18b8d0a4a0e0c2f5868b1339020e5cb875501060a8cae54083972e1d540418afb008e2a4c5b68743159a3024508408386ce130a023cb6d010606fc5d0933f15f6069452f8acd0d52011a0dfc08329361e843d281be8107020c4b78ba081070a8c1b6878b010649743d640838f52020c59c86c5142246dc57d8a5f06c21e2c069830906da05349888359050e48541f985250c8a0e642058ebc8107034c0418b6d14be2e5c3a291b715f60d8484488fb11760db428388ef03764b243588524808f011c50841bf800228420dbc14d142106ce252846722fa568a0d8c1bf0362509c0d9874f036e4b84808949719dd06fe0d881b30e9e14840dbc71f09de13ac8de94b483674b843a7879f0d8640a41c982911fe106c618c8054835b1b0422241ab8712084c0f54133820e1c6417682b3263903d6785809f9dfe0aec6e44027a6d234d483a4023870a0e3c85c8023004e1e8428889c1013e134c7f6409fa5c2509c3a784ec804f0e3c0118027071e008c1cb8003152a0e540d58759013e336c7dc80f50886389207ac13301ea0b4ca0f82b5057607845a68de481eb03d407d80f725de36ba04fc003152a0e5c4c38d97206206bc7dc8003035a35246d78ea101aa092c04f41ad864a289a0d5c38f0046000c54a83950a221eb40d5898721e240c40d681af9f5238140b88eb8835b42fc178800709a63eda0d5c003152a) (ReplayFast.packedGroup 6 0x270c4fe89e1094a495c1a9405f80be018e00a89c302ce27f44df949913f2018c032c0ad1431018e4e180290e9e1e848e88a15137203741ae8eb106f23aea02fc9fd138626fc00a805b00be03744fc8a150f4202b4890405f8b023c2202dc9fd138626fc0148015069a016c2cd949913c227e402f87af10d1017e21184a50d4a479c6f480af1371016e00a8a19053652645d84055819e27f2026c29f005101261b7934b095e07341c98376806b0584000401581e20124531873b00b61e3400a933f144d005647b900d01e20124531873b0642005402f8035143e11740da833302260a641a68a2108561ac452b4035806a294402f88f910f20124531951514b61cf4521403580be00d447c887911f622ec47b805b00aa1d5c078804914c61cec3bf806306b6545452d81c10bae53640dd8b7f14421ca404484dd009a14da031d00d149a26c43fc8a210472015202fc035149a005419080f100be117452180f10f22046a02fc36d006a293447d88bb11f203c40248a630e7654540d18a5b0376175ca9e8a570d62288414d85e91485012e102804a806b26c447b900d01e2005402a829f14420a6c0da8a1f0092298c39d836d0e5223e43bf834f066a199410188d92a2a296c01a8a4280971e1c0ce815d03a2072c0a881e701824a7c4a4806512ba07d201ac34f053623e441588fb11761d5c16084fb09ca138c17c80350152536406f401580aa01240a580150096293406784eb053e0edc69b401580c601245318a430e4e052c47c882b11f6227c47b805501e21cec48f891b00be19940428667065a0cac100832909c21394271955f0f6a005452688090fe60a7c809815b1442027451c82c109f628c41d981e50351018e0a5832111f20154331806300aa106c20f8a392026293202fca43029623ec44f805b01e20124531873b016a175c52d805f012e425c526409780aa03c40248a630e760a7c8098a2114720ecc31292c70146287a02fc14b00aa0124518805f09d60a7c04b40b591f603c43bf805b02960c8447c80550cd61a3c031ca3100c60276521805501e20124531873b0efe288414d80890bd213745268097a33226c4000953480c70a7c031405f8642018a02dc05501e21abc35686a9143e28e485a8a5a80ab290c07880550d52296c3578a1f258e189402d814b219e289c32d8a490092298c3bf900b250a23847fd817280ab016c52480f10092298c39d891f1236017c51c915311f623e440c886b113e220c43c805514b61d5452184df23ee11c4a35900b03d6551407d83cd079e43a409386250d7e52f43f48a1f03760e2c1f580b5094e0914129405580aa03c4524805f1472454c47d88bb0092298cab880ce80ab03c4524805f1472454c47b90a300aa45145264055948629240248a6314a214bc02a85a301e228e48a988f91106016c0a58765166e296c51881eb031a428202fc0f10092298c521805f012e4c0c528409780b6052c09a405f80be28c40788a4901fa293202fca43012e295c52480f10092298c39d907d0092298c29680f10e7621e402f934303d6296a04bca4901e20124531873b00aa1a645218111013a294484888f9110621e481b900b079a1894a5381c1027e025c0d24111949201245318a430a5a137c39385e5085210ec02d814b01e21cec3bf8055149a42441c888f9079a214444188790a1251ac80580fb024e18941fb87e5294e1f6c4228a5b038252941e9813f02ae06f41dc84930b3e16cc27e8003056e044202dca49028623dc851805b149a4d4c32f81f880b74cfc513814311ee403447c8a4901e20124531873b0efe1e1c4d881c70e520a6c1a78c0907ca0cd450f835b0cc2545452d85030c4a07040f3805a838f050c47c8879149201245318a21038e29240a188f910a221e499f81fb14b6012453186250c5247cc52b41fb8546289c078804914c61cec521900b0c4a4b1c50f8333069a05520fcc0f109ae29320e3d00b1485050e078804914c61cec0a18a2721aa1e3452d86af12e6287a0a1ca4302e603c40248a630e76221c50f8a492a2a050a0b9c29b144203c40248a630e76221c50f90d501a6296a0a1c4df0092298c39380f1123a296a08dc0cf14a1037e3c3842104f20672024c7a914a2058418a89b103f205cc3a580f114860124510872f021e0d3c6858a4909d6050c50f836d2a2a296c06f809b07f9037e1b6828709d61e1c06f839907da06ec0e390b9023618320a1c1f90536050c078404994861ea45288161062a05cc3c3874b01e20a7c1ac82db149241b427884f319ee0e0c0248a3083f31fdc5134173949a1fdc52187a914a203c40b0817314920ec4a824173944e1ea452880f102c21a8c0b98a5b03f228e41fc84a52246108c435889b08da1bec1e68ff308b907e651387a914a203c485a845d07b626c20b9c0f121aa23dc851804b2415037e10290bb01be485a096c3a1281205ca016c6c902590026004802c80b7016c016415382a600b20fbc6c9070107d6aaa802c83db1b2420941eba42600b20f4c2950059079e1a8802c81db1b2407641e383c600b2065c6c9019500f601e802c83bf43c401641dd8d923b920ebcc1100590756425802c80731b2401c41d38d922a0a0e8d0ef0059072e16e802c83931b2495f41c18d9210220dfc6c9164106f616c802c836f1b2444041b38d922cd20d2c2970059))) (q (q (ReplayFast.packedGroup 6 0x12c00e805b1e76312c931800b02c6160a00ec01b0022012c1c4838d003a0cf43ac81610006161c01a8eed004e1224162826b0462031c03783ef0242447c67d8f451626368c65d83ff1e42455a013c01d0096000c2c3869d0b0210b419e8161006a117c2b087a10712168c04d8749004e148a01ac69d08fe501c154849703e62ed43209080803b0044025801504f6063a00dc01b0022005400780351e161e74736838306b6012c7408c2d029a08844db830f003a00040b08b030d46496424d80611e1900d6008800f00963a046dd8015029a2a740878ae4803b006c1ad80110096005457a8abb029a476c74790e50f3a000447f8b872bca058200dc011001e01a400a4011870a0044007838f011e0052008c5bf00960e540078015072e478485c80010eb200441c78161070a1e8400e801b01da03bc13881dd08fe0724097813d1ad600d40cc843b03c20b1c182852724b60bb441794a71a6a1c7c17287c9116a0b9c1888ced057a029200ec00f002a1e1c6098c79032e02f200dc00f009600041c783950022058400d87a1070a1d641cb8015007200741fd831d0ece030a01cc00f009600041c783950022058400d87a1070a1d6485c91e1072e00541108059025e34bc6b5905f006a066453b83ff032e267c5a8401d802a33f467f8cf115862f0460f83ff0276065c4d18b5080230e3c85c8397002200740ee847f070a55da00ec385001e012c000801100361d641cb8395002a007407083fb031604bc564803919fe2b0c1ff8ccb008a2f045a88cf08077011483c403984420ef438687170a463d3200ec00f00960004008801b0eb20e5c1ca801504de4dbc00e818b2a0204bc6978d6b20be030c53b8bf307fe55e4ac3803503c2455c88b88d4806b3934752817d1ae900761cb80e70479006e1cb801523de03841c287750185004601a804a801f012c0078011003616fc01a401b801e033c01180118096003c06780350096016c01d8e8e801f012c008800f00760074747800d0072006a006c5a1001a169200ec04b0022003c03d8015003a1e9400d812a803b012c008800f00f600ec890801d06b6579447b90a3241600e425b83db15c900e602580150022003c01d834d1d1e09ec4db8c3b044244ba00ec34d00960054008800f007601ec747801d096e09ec4db8c3b0442278a00eca13181e3a0c032826b000d00460318787002242e425b804b002a008c00d91210d460e1400e81dd1bba496401c82210b2500760258385002212dc0318023003644843518787072e007400380b700cd00761a6957704420072033c04b00c6404c08b8433070a004485c8023003600045a6878723c20e5c1ca834d000e06bc2c3869d010208dc814806708be0cbc24985f902590206008804b169a0d341c284b700c6008c00d8007035e161c34e80150ac2045c7018a8d00021e1c8f08397072a088422b80c302521db40d080810bfa040c6184081a572047430f4063802212dc00a804b00f600ec0319121015a2a740258b4d0b020f8c57240638f42012c0008022802306241cb834d0b7e00440408aad00c5020681a80628023012c01d801080f72adc1a78aee80c70c3c2bb400f8096016c00780558f4a006a007c05b069a1e1c02591210d46003c01f89b724c609ec2b08563000212dc01c9259093612ac032869d08be047c090802b020201dc1e381a11f1d00e61a6835b003a001a007c05b0f0e0054110819f00aa003c89086a30096005425b80391bba060492c40558f0e088402d801500aa067c25b4055801e1e1c110804b002a37746ae80cb225d003e3c38221069a016c025858b0866404c000805f02c2015469e81711a26003c031405580b6012c1a6858b0866404c02f808100b6162c021804b069a10cc809805f096e00043ac91210f0e018c6e180d7095612b418a835700ca115c1358dbf000e0a4caf2838311fa0c343dc805522ad019656d834f154d018e00a87870442016c0bd8e39070638b43678d6300c31d9c3b6827280bf15e470782a5002d00e602d804b0b4e168c6ee84eb1d12032c01c857880b7012c00a80c90f0e00541f08c4a80ab04ec2d5404b80be012c0b3805b02c2270c4df829b002a526450a8a1906c21cec68489b906da3aec60b805514321cec00a9499053627e468489b90b4e04942d0826b13a5017e02d8122809726fc02d802900961624058816a8097048c02f89c3053600a450c8757009626e418b814b2a69012e0f4804a80bf058450a80290b2a165c02f404b86da012a02fca1913c227f4356930313d9016e014805b09d6270c4df829b002a017c3d29337143207dc1b082c32b060314506814b13724464885405f80b6017c4df89c300520054030807b143101862cb874f23a23e044dc81f713c2036c96b405b80be26fc4e18029002a059c030949913f2285406e855f14321e944fe90b900c6016c2cd89e103ba129475540618f4227e400a89c30f5201944fe405f80be1ea4030805f137e00a400a80850b2228644e1829b2932285406e8bb0810b017c01480b10329018602f80290b1213ac3ab80b105160e9c9a4800b080e01843b5827480bf00a402f84eb137e270c00a807b1432165c3a787a123a228544dc872901ba1a9ca77883d107622ec43c8e0b2ba6283203dc787138626fc14d8029010a404c80b814b062e01ec4dc4085802a) (ReplayFast.packedGroup 6 0x1e1454b81ff06ba003c59d86c10852081c5ad920b113a4394144916b069a2b3c18581cf04cd003e21184a513fe2852002c015164a1a3c5bd933f15fe05640028b990e9a1aecad78899113a16bc8728b3b00920d1454b4005964a2dec99f8aff2bc21a842eb81590d1e12acad78a131132218c44f8bd70882564436881ff040618bc0504003802e003c00a85cf00320014000830905e200a402b830f000500661c28017804e003a009c001006e3b62008c58300f100163c48015205e0d9c86786750cfa00141978056801f003c01185811e75003e0118787002a066c0078029000a2b2c1bc80e2801f066c14f8000801b022c104821f02320004a4b8164800f0d64003400ba60a0db4151836507cd001e1aa8000800b0c6400a4001800a0e14002838f000a00340258167002a002c2b285bf0002001c01c83ac800f002c02580050b7e000402a800d02ce15941cb95b7000e00d45e94007847a001c41a400b800a0e5c00689e700160c6c9ac400b801600141cb800d2b6e012c1ca949702ce003c0f79577002247840098007017604cc5e94013a5c2509c0d64011800a0e5c005804b001e07bcabb800d2b6e059c3d28047000e50ec05d400f801600141cb800d2b6e012c1ca801504ca003c05d8f9b1c0e36247318f8d03c2035405c8fc9151a00949d081df09463f12007c2650016012c0028395072e0034adb8015001e392c7278d391b52043409b81e10496035401980e5151a461473b93a103be128c738400f802a060c0848d231ae635e40ba82bb01ee36840729051061e467c0738d99105e05146c787db022a367a005c005001a005400589bb1f5639640c18d80801700141ca800d00160c3c8f089e7001e50ec5e9826b0265003e00689e7000a0e5c8f08fab002a39640c18d8101c201f2005c16708660ce2002c00b000a0034a4b8167009600540098f0b001e06c49708011050e4ebc54681ad216207ba008c04b001a001400580131e16003c97089e7073241347798011151a06ac78b82470032088466b4011801e0034002800b13ce05fa007c04b001a001400580131e1600440b380170732413418a800f1db206342b98f15202a19cc33d894d000d005e002800b00263c2c14380071e2d004e025800b002600340b380050726006c01f8bd305220a1c0994013801a059c2b2800b000a279c0258015073241346be822102f5004602580170016001400689e7009600540a881e907963c5c26282211961002e002800d02ce012c0058011140a00fa008c00d02ce002c2b8838313ce012c008879d002e05a40068bd3020a279c045811902ce15c42b78565000a1dac025801319c606849ef895d2082008430781b6802716ec23e80eb0002168c0f681bf12b10046025800b002e1e741bf838306b6001499d80110025005e0b080cf0001004e005879d06fe00345e9810513ce04640b3856f0aca0e0c00294970096338c2dd80eb00a600040bb92290e960084166876f03e607c400b4011800a4cec0068bd3020a279c08c81670ae215bc2b2804b0342000406790150b7616dc0a48f090c4a00344f38221009644840f7802d11f6227c1d980650d3a02ac22d81d912aa0924546400b87060014006816713ce012c005801117a604641108105020e3c2c7798dc9034200cc1bf8f3b1a4a3bfc07a8fbd0ad60c3c9d081e115761b647998013146a07bc6ee84a12251004e10f816902a61e6c0c640118706001402584c5000a00343b5905300ea545c1e5400b870600447fb800d02ce002c5e993a119ba041c2238572801700441c18013000a0034a4b905326be03fc79d807700de002c0d3814080270014262804a80230e0c002800d02ce279c0258f0b02a2048c1e591210022372479f817506fe05840678f3b19d2027c77f84b727422b3c3ae81d718be07ba008c1510442053c0ea400f82ce279c38487110ad20082002c379000a3c5c002801d0036003c0088013071a3bcc6b786d519d235846e4803b07123bfa01dc24b008601fc09b81e1081e0364140843b0952206c79987cf11821852009c005001a003c00e9301020a059c008801b1e7615ac2b4949713ce00e476c806d002500e60069301006b041492e40139e72372471f813100260e3477986d5071200d477f8f3f122e1d74201803a806b068476c92e1126e0fc407986c31be5001600e838d0036003c008800d292e059c4f3804b0aca15bc00080f91de21d641bc8f15006a3cdc1c48efd1b46078436a80391e7a068400280911abe0c14125880680731b3c2018f3127ee357c021840e806b059c2b289e7002a1da42ff93010ede071200ec01d0b76024a00ec00d02ce003c00e85b7004f0c3c79d401d93ce0054005828b1e620e341bc87a90ae2162c77886cf1e7a17fc8be916d036e074c35f8f571bc1006e502800c801f0de41c4800d001e4c0400d800d02c2012c067800102ce279c0ce856b1e75006e04880c700e204ca007c1610096033c0008379001d004600689e7044200541bc817b001f4d6c00a400d802a0044007800d00360de461f822103b50036025800d04f601e40078221002200544f1837900350036007801b0022012c19e87a1002a0034110843c801b0cf400a870d0e2e1e1c7a6800d0136148c2448bca801f00440078015003a10f4736401d8022012c00e878700f2486461f401d8022)) (q (ReplayFast.packedGroup 5 0xf9c0e185bb0b6e009c4f3811901fe059c0c9856f00323804006802519c500360bc845900190006003933f00020c240e1896f0026007c0108029017e005417e8139031d00a63a58787053e01cc17e813900bd00860008167053e0c9a00fc0010006003c4f382fd0ad23cea009c001056a3b640f4803d0732000c01089e7292e1dac08c80ff2602007c6748d251ade026401893dd02a600a2004c33d00020a7c1518b4700122e8c5b891af114a214443c815516bd0026000829f168e004c0158aeb16de2d1c000801506c22dac47e87b90b5a0022015cb4700020a7c0098c0b0011004e56d8b25162e00541b08012805301ac79f4025850e051c1584017a67e00041cb80050f0e168c2b082db05fa0cf40e192ef07f6063401581e3030d004e5b588fd0f7246ba002c00502460014067933f000200140b08017000e28644fc8a1513fa02cc4f6400580464cfc4e18029000a1ea43d2829f142a28644fc873b00ba005406982c306c252644dc89e1099a2252002c01314320dbc99f802900262864a1389e1004a26e43d089c3002a02e41ae800513f21ffc2cb88bc800b15540024025a67e1e8401489c30a7e0dc4a99800480274cfc3c5801280474cfc000402186820c7a006c01903ee006c31285890b1a0064006802316bd003600d85bb04f616242c68019001a023459e87a9093e06e47f3400d803616ec13d8625004200542c480190f52009c006802d22da00bc01f810b0bfe0d6caf288fb11f2227c428802529462c5c1d98b2c805f0de42ff402d80de03449578e3d1e62372c2008f371afa01141c683ff1dfa3bc436a8dc7021e5392006d2a903a64cfc0038001001a2442013c18f0029009659283b31675008e5888b41165236cc1d940218b7e006e00d801d8002009c00194390781006e001815f05560d9c013830f071e013c1a140198f4a033c09a87a90b160634a2890150e3e006c00c9439072a0e3c10982df005e000200cc01b0b16033c3d4818d28a204d400c8041003a0a2c1b48e692315007600a910d26b5006e2c580cf0f5206340414019819e1ea42c5818d202a01441b687111116000200bc04d0001003e0b38016800b1e9400a800f000a00645a380050f6e108c25289ff13d900665a38b2909c206140c8400f802a2d0c00287a5030a0dbc00786c3014e27e2007cb2f16e61294543835d0172003caa18fc0801f50440d980cd1b0500163d28005167600545bd800f1709001699f8aff16f600540ac80050d3a006435d874d0f0a1e9413583bb152e42b41ae80010f0a021c14180e91d6e1e7476640198f4a006436180a7142900665c28b7b002a4cfc57f8159000a) (q (ReplayFast.packedGroup 2 0x70c09e830902de00243a5800a801300340118001000e070c1fd896f236e0024001876b063e0e5c18483851db207440b64009801a008c8db80070386000409e816f053e457c1fd898712de00242d1801717bd003601191b7000216fc00e4001800246dc006801b001d003600087a5236e001c3d480cf061e) (ReplayFast.packedGroup 1 0x50046000400381c3027a46dc4b7800d130e457c00481670006167c04a82d50ce21a0c008858108c100260118001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31863 : (runProg 6 (evenMask 217) (s31863,get4 s31863 0) p31863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h16 h46 h47 h62 h64 h75 h78 h79 h86 h91 h96 h106 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1041 53),(R Z4889 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1837 4),(R Z6186 u75 75),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2609,Z7139,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z180 1),Z3716,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5281,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2013,Z6562,Z2013,Z2013⟩,⟨(R u117 Z2748 117),(R Z7297 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3970,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5585,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2189,(R Z6844 u46 46),Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R Z7442 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z719,(R (R Z4688 u62 62) u126 126),Z719,Z719⟩,⟨(R u96 Z1640 96),(R (R Z5845 u62 62) u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6998 u47 47),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7646,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z4950 u62 62) u79 79) u126 126),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u53 Z1881 53),(R Z6298 u16 16),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2663,(R Z7182 u75 75),Z2663,Z2663⟩⟩,⟨⟨(R Z249 u22 22),Z3758,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R Z1256 u27 27),Z5352,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2035,(R Z6677 u47 47),Z2035,Z2035⟩,⟨(R u53 Z2807 53),(R Z7339 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4116 u62 62) u79 79) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1447,(R (R Z5700 u62 62) u126 126),Z1447,Z1447⟩,⟨(R Z2238 u75 75),(R Z6897 u46 46),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u121 Z2945 121),(R (R Z7464 u16 16) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z859,(R (R Z4730 u62 62) u126 126),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R Z5871 u62 62) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u79 79),(R (R Z7031 u46 46) u47 47),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7724 u47 47),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨(R u86 Z1128 86),(R (R Z5018 u79 79) u106 106),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1948 u46 46),(R Z6342 u16 16),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2706,(R (R Z7200 u16 16) u75 75),Z2706,Z2706⟩⟩,⟨⟨Z306,Z3801,Z306,Z306⟩,⟨Z1311,Z5405,Z1311,Z1311⟩,⟨Z2062,Z6738,Z2062,Z2062⟩,⟨(R u117 Z2846 117),(R Z7379 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4472,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1487,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1487,Z1487⟩,⟨Z2274,Z6920,Z2274,Z2274⟩,⟨(R u57 Z3010 57),Z7491,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4798 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1750,(R Z6018 u47 47),Z1750,Z1750⟩,⟨Z2491,(R Z7075 u16 16),Z2491,Z2491⟩,⟨Z3353,Z7782,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3672,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,(R Z5053 u79 79),Z1163,Z1163⟩,⟨Z1974,Z6466,Z1974,Z1974⟩,⟨(R u53 Z2729 53),(R (R Z7261 u46 46) u75 75),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3858,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,(R (R Z5540 u62 62) u126 126),Z1338,Z1338⟩,⟨(R u57 Z2089 57),(R Z6786 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2896 128),(R (R Z7419 u16 16) u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z645,Z4600,Z645,Z645⟩,⟨Z1569,(R (R Z5794 u62 62) u126 126),Z1569,Z1569⟩,⟨Z2322,(R (R Z6943 u16 16) u47 47),Z2322,Z2322⟩,⟨(R Z3074 u64 64),(R Z7557 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4857 u62 62) u78 78) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R Z6110 u16 16),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7112,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,(R Z7820 u47 47),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4894 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1853 68),(R (R Z6222 u47 47) u75 75),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,Z7145,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z202 65),Z3725,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1212 86),Z5294,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2021,Z6606,Z2021,Z2021⟩,⟨(R u117 Z2752 117),(R Z7301 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4044 u62 62) u78 78) u126 126),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5665 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2212 u47 47),Z6858,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2933 121),(R (R Z7449 u16 16) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4713 u62 62) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5855 u62 62) u126 126),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2428,(R Z7006 u47 47),Z2428,Z2428⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7650,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1116 86),(R Z4978 u79 79),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1900 117),(R Z6308 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,(R Z7186 u75 75),Z2668,Z2668⟩⟩,⟨⟨(R u86 Z264 86),Z3762,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1271 121),Z5366,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,(R Z6694 u46 46),Z2042,Z2042⟩,⟨(R u53 Z2817 53),Z7353,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z515,(R (R Z4246 u62 62) u126 126),Z515,Z515⟩,⟨Z1455,(R (R (R Z5715 u62 62) u106 106) u126 126),Z1455,Z1455⟩,⟨Z2242,(R Z6904 u75 75),Z2242,Z2242⟩,⟨(R u57 Z2950 57),(R (R Z7470 u16 16) u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4737 u78 78) u79 79),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1700 65),(R Z5962 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7050 u47 47) u75 75),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7737 u46 46),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R (R Z5027 u62 62) u79 79) u126 126),Z1135,Z1135⟩,⟨Z1957,Z6358,Z1957,Z1957⟩,⟨Z2715,(R Z7229 u75 75),Z2715,Z2715⟩⟩,⟨⟨(R Z329 u79 79),Z3826,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1322,(R (R Z5410 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2067,(R (R Z6749 u16 16) u75 75),Z2067,Z2067⟩,⟨Z2859,(R Z7385 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R Z595 u75 75),Z4512,(R Z595 u75 75),(R Z595 u75 75)⟩,⟨Z1498,(R Z5774 u106 106),Z1498,Z1498⟩,⟨(R Z2289 u106 106),(R Z6928 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3028 121),Z7510,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4839 u78 78) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1763 u106 106),(R Z6042 u16 16),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2495,(R (R Z7079 u16 16) u47 47),Z2495,Z2495⟩,⟨Z3373,(R (R Z7791 u46 46) u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3682,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,(R (R Z5206 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1978,(R Z6480 u46 46),Z1978,Z1978⟩,⟨(R u53 Z2735 53),(R (R Z7269 u47 47) u75 75),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3862,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1376 91),Z5556,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 Z2097 57),(R (R Z6790 u16 16) u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 Z2903 128),(R Z7425 u16 16),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4612,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1581 96),(R (R Z5809 u62 62) u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2328,(R Z6967 u46 46),Z2328,Z2328⟩,⟨(R u128 Z3084 128),Z7576,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4863 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,Z6126,Z1815,Z1815⟩,⟨Z2581,Z7118,Z2581,Z2581⟩,⟨Z3427,Z7835,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z4899 u62 62) u78 78) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),Z6246,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2646,(R Z7163 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z212 65),Z3732,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5307,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2025,(R Z6638 u46 46),Z2025,Z2025⟩,⟨(R u53 Z2759 53),(R Z7305 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z461,(R Z4100 u79 79),Z461,Z461⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2217,(R Z6884 u75 75),Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R Z7455 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4719,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1649 96),Z5861,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2433,Z7017,Z2433,Z2433⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7679 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3583,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1120 86),(R (R (R Z5000 u62 62) u79 79) u126 126),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u117 Z1909 117),(R Z6318 u16 16),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2677,(R (R Z7192 u16 16) u75 75),Z2677,Z2677⟩⟩,⟨⟨Z289,Z3780,Z289,Z289⟩,⟨(R u121 Z1279 121),(R Z5381 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,Z6718,Z2053,Z2053⟩,⟨(R u53 Z2822 53),(R Z7359 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4306 u62 62) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R (R Z5736 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2254,(R Z6910 u75 75),Z2254,Z2254⟩,⟨(R u121 Z2974 121),(R (R Z7475 u16 16) u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u86 Z897 86),(R (R (R (R Z4749 u62 62) u78 78) u79 79) u126 126),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1720,Z5982,Z1720,Z1720⟩,⟨Z2481,(R Z7065 u47 47),Z2481,Z2481⟩,⟨Z3319,Z7746,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3641,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1151,(R (R (R Z5040 u62 62) u79 79) u126 126),Z1151,Z1151⟩,⟨Z1964,(R Z6390 u47 47),Z1964,Z1964⟩,⟨(R u53 Z2721 53),(R Z7248 u75 75),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨Z1329,Z5416,Z1329,Z1329⟩,⟨Z2077,(R Z6764 u16 16),Z2077,Z2077⟩,⟨(R Z2880 u64 64),(R Z7393 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4546 u62 62) u126 126),Z609,Z609⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5779 u106 106),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2293,(R Z6934 u16 16),Z2293,Z2293⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7518 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z970,(R Z4846 u78 78),Z970,Z970⟩,⟨Z1773,Z6058,Z1773,Z1773⟩,⟨(R u128 Z2500 128),Z7086,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3385,Z7803,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3692,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,Z5251,Z1177,Z1177⟩,⟨(R Z2003 u47 47),(R Z6518 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2739 117),(R (R Z7280 u47 47) u75 75),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3875,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 (R Z1390 u75 75) 91),Z5565,(R u91 (R Z1390 u75 75) 91),(R u91 (R Z1390 u75 75) 91)⟩,⟨(R u121 Z2126 121),Z6819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),(R (R Z7430 u16 16) u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z658,(R (R Z4642 u62 62) u126 126),Z658,Z658⟩,⟨(R u96 Z1588 96),(R (R Z5816 u62 62) u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2336,(R Z6978 u46 46),Z2336,Z2336⟩,⟨Z3092,(R Z7624 u47 47),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4874 u62 62) u78 78) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z6140,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,(R Z7125 u47 47),Z2598,Z2598⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1104 86),(R (R (R Z4903 u62 62) u78 78) u126 126),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1871,(R Z6278 u46 46),Z1871,Z1871⟩,⟨Z2658,(R Z7170 u47 47),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z219 65),Z3738,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,Z5311,Z1235,Z1235⟩,⟨Z2029,(R Z6658 u46 46),Z2029,Z2029⟩,⟨(R u117 Z2785 117),Z7330,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4109 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1432 96),Z5681,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2226,Z6891,Z2226,Z2226⟩,⟨(R u121 Z2941 121),(R Z7459 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4723 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1653 96),(R (R Z5866 u62 62) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2441,(R Z7023 u46 46),Z2441,Z2441⟩,⟨(R u128 Z3245 128),Z7695,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1124 86),(R (R (R Z5010 u62 62) u79 79) u126 126),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u117 Z1917 117),(R (R Z6334 u16 16) u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2693,(R (R Z7196 u16 16) u75 75),Z2693,Z2693⟩⟩,⟨⟨Z301,Z3787,Z301,Z301⟩,⟨Z1299,Z5399,Z1299,Z1299⟩,⟨Z2058,(R Z6733 u16 16),Z2058,Z2058⟩,⟨(R u117 Z2836 117),(R Z7366 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4413 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1475,(R (R Z5748 u62 62) u126 126),Z1475,Z1475⟩,⟨Z2264,(R (R Z6914 u47 47) u75 75),Z2264,Z2264⟩,⟨Z2999,(R (R Z7480 u16 16) u47 47),Z2999,Z2999⟩⟩,⟨⟨Z914,(R (R (R Z4782 u62 62) u78 78) u126 126),Z914,Z914⟩,⟨Z1735,Z6002,Z1735,Z1735⟩,⟨Z2487,(R Z7071 u16 16),Z2487,Z2487⟩,⟨Z3337,(R (R Z7763 u46 46) u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3647,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1158,(R Z5048 u79 79),Z1158,Z1158⟩,⟨Z1970,Z6450,Z1970,Z1970⟩,⟨(R u53 Z2725 53),(R (R Z7254 u47 47) u75 75),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3837,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1334,Z5528,Z1334,Z1334⟩,⟨Z2081,(R Z6781 u16 16),Z2081,Z2081⟩,⟨(R Z2885 u64 64),(R Z7401 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z615,(R (R (R Z4582 u62 62) u106 106) u126 126),Z615,Z615⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6938 u16 16),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3052,Z7526,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z980 4),(R Z4853 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1788,Z6082,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7093,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3412,Z7810,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3710,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z5270 u106 106),Z1181,Z1181⟩,⟨Z2009,Z6536,Z2009,Z2009⟩,⟨(R u117 Z2743 117),(R (R Z7290 u47 47) u75 75),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R (R Z5579 u62 62) u126 126),Z1394,Z1394⟩,⟨(R Z2157 u46 46),(R Z6835 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2921 57),(R Z7438 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4668 u62 62) u126 126),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5833 u62 62) u126 126),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2346,(R Z6989 u47 47),Z2346,Z2346⟩,⟨(R u128 Z3097 128),Z7641,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4881 u62 62) u78 78) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R Z6156 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,Z7131,Z2602,Z2602⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1043 53),(R Z4890 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1838 4),(R Z6206 u75 75),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2611,Z7140,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z186 1),Z3719,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1207 u32 32),Z5282,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2014,Z6581,Z2014,Z2014⟩,⟨(R u117 Z2749 117),(R Z7298 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4041 u62 62) u78 78) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1418 u27 27),(R (R Z5586 u62 62) u126 126),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2191,Z6846,Z2191,Z2191⟩,⟨(R u121 Z2930 121),(R Z7444 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z722,(R (R Z4702 u62 62) u126 126),Z722,Z722⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5848 u62 62) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2398 u78 78) u126 126),Z7003,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7647,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1113 86),(R Z4951 u79 79),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u53 Z1885 53),(R Z6302 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2665,(R Z7183 u75 75),Z2665,Z2665⟩⟩,⟨⟨Z250,Z3759,Z250,Z250⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5356,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2036,(R Z6678 u47 47),Z2036,Z2036⟩,⟨(R u53 Z2808 53),Z7341,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z500,(R Z4120 u79 79),Z500,Z500⟩,⟨Z1448,(R (R Z5703 u62 62) u126 126),Z1448,Z1448⟩,⟨(R Z2239 u75 75),(R Z6898 u47 47),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z2946,(R (R Z7465 u16 16) u47 47),Z2946,Z2946⟩⟩,⟨⟨Z864,(R (R Z4731 u62 62) u126 126),Z864,Z864⟩,⟨(R u65 Z1692 65),(R (R Z5872 u62 62) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u79 79),(R Z7032 u46 46),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7730 u47 47),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3603,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R (R (R (R Z5019 u62 62) u79 79) u106 106) u126 126),Z1129,Z1129⟩,⟨(R Z1949 u46 46),(R Z6344 u16 16),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2707,(R Z7220 u75 75),Z2707,Z2707⟩⟩,⟨⟨Z311,Z3806,Z311,Z311⟩,⟨Z1313,(R (R Z5406 u62 62) u126 126),Z1313,Z1313⟩,⟨Z2064,Z6739,Z2064,Z2064⟩,⟨(R u117 Z2847 117),(R Z7380 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4480,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1495,Z1495⟩,⟨Z2275,Z6923,Z2275,Z2275⟩,⟨(R u57 Z3011 57),Z7501,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4824 u62 62) u78 78) u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1760 u106 106),Z6022,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2492 128),(R Z7076 u16 16),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3355,(R Z7783 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3675,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1165,(R (R (R Z5054 u62 62) u79 79) u126 126),Z1165,Z1165⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,⟨(R u53 Z2731 53),(R (R Z7262 u47 47) u75 75),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3859,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,(R Z5544 u106 106),Z1339,Z1339⟩,⟨(R u57 Z2091 57),(R Z6787 u16 16),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2897,(R (R Z7420 u16 16) u47 47),Z2897,Z2897⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4604,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1573,(R (R Z5800 u62 62) u126 126),Z1573,Z1573⟩,⟨Z2323,(R Z6944 u16 16),Z2323,Z2323⟩,⟨(R Z3075 u64 64),Z7567,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4859 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,(R Z6112 u16 16),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7113,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R Z7823 u46 46),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3496,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4895 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1854 68),(R (R Z6224 u47 47) u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,Z7150,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3726,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),(R (R Z5296 u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2022,(R Z6614 u46 46),Z2022,Z2022⟩,⟨Z2753,(R Z7302 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z440,(R Z4076 u79 79),Z440,Z440⟩,⟨(R u91 Z1422 91),(R Z5666 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2214 u47 47),Z6861,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2934 121),(R (R Z7450 u16 16) u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4714 u62 62) u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1646 96),Z5856,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2429,Z7007,Z2429,Z2429⟩,⟨Z3211,(R Z7656 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1117 86),(R Z4991 u79 79),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u117 Z1903 117),(R Z6310 u16 16),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2670,(R (R Z7189 u16 16) u75 75),Z2670,Z2670⟩⟩,⟨⟨(R u86 Z270 86),Z3763,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5369,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2044,(R Z6702 u47 47),Z2044,Z2044⟩,⟨(R u53 Z2818 53),Z7356,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4248 u62 62) u126 126),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1461,Z5718,Z1461,Z1461⟩,⟨Z2243,(R Z6905 u75 75),Z2243,Z2243⟩,⟨(R u57 Z2954 57),(R (R Z7471 u16 16) u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z888,(R (R (R Z4741 u78 78) u79 79) u106 106),Z888,Z888⟩,⟨(R u65 Z1703 65),Z5966,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z7053 u16 16),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7738 u47 47),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R Z5028 u79 79),Z1137,Z1137⟩,⟨Z1959,Z6362,Z1959,Z1959⟩,⟨Z2716,(R (R Z7235 u47 47) u75 75),Z2716,Z2716⟩⟩,⟨⟨Z330,Z3827,Z330,Z330⟩,⟨Z1325,Z5412,Z1325,Z1325⟩,⟨Z2068,(R Z6754 u75 75),Z2068,Z2068⟩,⟨Z2869,(R Z7388 u46 46),Z2869,Z2869⟩⟩,⟨⟨Z599,Z4520,Z599,Z599⟩,⟨Z1499,(R Z5775 u106 106),Z1499,Z1499⟩,⟨(R Z2290 u106 106),(R Z6929 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7512,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4843 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1764 u106 106),(R Z6044 u16 16),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u128 Z2496 128),(R Z7080 u16 16),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3375,(R Z7792 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1174,Z5207,Z1174,Z1174⟩,⟨Z1984,Z6486,Z1984,Z1984⟩,⟨(R u53 Z2736 53),(R (R Z7274 u46 46) u75 75),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3863,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1385 91),(R (R Z5557 u62 62) u126 126),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2121 121),(R Z6791 u16 16),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2904,(R Z7426 u16 16),Z2904,Z2904⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4614 u62 62) u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1583 96),Z5811,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2330,Z6972,Z2330,Z2330⟩,⟨Z3086,Z7586,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4864 u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,Z6130,Z1816,Z1816⟩,⟨Z2582,Z7119,Z2582,Z2582⟩,⟨Z3428,(R (R Z7837 u46 46) u47 47),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3503,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),(R Z4900 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z6256,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2647,(R Z7164 u47 47),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z213 65),Z3733,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z5308 u62 62) u126 126),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2026,(R Z6642 u47 47),Z2026,Z2026⟩,⟨(R u117 Z2780 117),Z7310,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z462,(R Z4104 u79 79),Z462,Z462⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5675,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2220,(R Z6886 u16 16),Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R Z7456 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4720,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5862 u62 62) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2435,(R Z7018 u46 46),Z2435,Z2435⟩,⟨(R (R Z3235 u47 47) u64 64),Z7688,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1121 86),(R Z5001 u79 79),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u117 Z1911 117),(R Z6322 u16 16),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2683,(R (R Z7193 u16 16) u75 75),Z2683,Z2683⟩⟩,⟨⟨Z290,Z3782,Z290,Z290⟩,⟨(R u121 Z1280 121),Z5387,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,Z6722,Z2055,Z2055⟩,⟨(R u117 Z2833 117),Z7360,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4308 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,Z5740,Z1471,Z1471⟩,⟨Z2256,(R Z6911 u75 75),Z2256,Z2256⟩,⟨(R u121 Z2976 121),(R (R Z7476 u16 16) u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4750 u78 78) u79 79),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1726,Z5986,Z1726,Z1726⟩,⟨(R u128 Z2483 128),(R Z7068 u16 16),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3323,Z7754,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1152,(R Z5042 u79 79),Z1152,Z1152⟩,⟨Z1965,Z6394,Z1965,Z1965⟩,⟨(R u53 Z2722 53),(R Z7251 u75 75),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3831,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1330,(R (R Z5417 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2078,Z6768,Z2078,Z2078⟩,⟨(R Z2881 u64 64),(R Z7395 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z612,(R (R Z4548 u62 62) u126 126),Z612,Z612⟩,⟨(R u96 Z1527 96),(R Z5780 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2294 u106 106),(R Z6935 u16 16),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3039 121),Z7520,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4847 u62 62) u78 78) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1779,Z6062,Z1779,Z1779⟩,⟨Z2502,Z7087,Z2502,Z2502⟩,⟨Z3386,(R Z7804 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3696,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,(R (R Z5256 u62 62) u126 126),Z1178,Z1178⟩,⟨Z2005,(R Z6520 u46 46),Z2005,Z2005⟩,⟨(R u117 Z2740 117),(R (R Z7283 u46 46) u75 75),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z384,Z3880,Z384,Z384⟩,⟨(R u91 (R Z1391 u75 75) 91),Z5568,(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨(R u121 Z2128 121),(R Z6825 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),(R (R Z7431 u16 16) u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z660,Z4648,Z660,Z660⟩,⟨(R u91 Z1590 91),(R (R Z5821 u62 62) u126 126),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2342,(R Z6979 u47 47),Z2342,Z2342⟩,⟨Z3093,Z7633,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4877 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z6146,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2599,Z7126,Z2599,Z2599⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1105 86),(R Z4923 u79 79),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u53 Z1874 53),(R Z6280 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2660,(R (R Z7173 u16 16) u75 75),Z2660,Z2660⟩⟩,⟨⟨Z225,Z3739,Z225,Z225⟩,⟨(R u57 Z1242 57),(R (R Z5312 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R Z6662 u47 47),Z2030,Z2030⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7333,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4113 u62 62) u79 79) u126 126),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1433 96),(R (R Z5691 u62 62) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2232,Z6892,Z2232,Z2232⟩,⟨(R u121 Z2942 121),(R Z7461 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4724 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5867,Z1659,Z1659⟩,⟨Z2444,(R Z7024 u47 47),Z2444,Z2444⟩,⟨(R u128 Z3246 128),(R Z7702 u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1125 86),(R Z5011 u79 79),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1924,(R (R Z6336 u16 16) u46 46),Z1924,Z1924⟩,⟨Z2694,(R (R Z7197 u16 16) u75 75),Z2694,Z2694⟩⟩,⟨⟨Z302,Z3789,Z302,Z302⟩,⟨Z1300,(R (R Z5401 u62 62) u126 126),Z1300,Z1300⟩,⟨Z2059,Z6734,Z2059,Z2059⟩,⟨(R u117 Z2843 117),(R Z7367 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4414 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1476,(R (R Z5750 u62 62) u126 126),Z1476,Z1476⟩,⟨Z2266,(R Z6915 u75 75),Z2266,Z2266⟩,⟨(R u57 Z3000 57),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z917,(R (R Z4789 u78 78) u106 106),Z917,Z917⟩,⟨Z1736,Z6006,Z1736,Z1736⟩,⟨(R u128 Z2488 128),(R Z7072 u16 16),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3341,(R Z7764 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3649,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1160,(R (R (R Z5049 u62 62) u79 79) u126 126),Z1160,Z1160⟩,⟨Z1971,Z6454,Z1971,Z1971⟩,⟨(R u53 Z2726 53),(R Z7255 u75 75),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3840,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1335,(R (R Z5530 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2082,(R Z6782 u16 16),Z2082,Z2082⟩,⟨(R u128 Z2890 128),(R (R Z7407 u16 16) u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z621,(R (R (R Z4583 u62 62) u106 106) u126 126),Z621,Z621⟩,⟨Z1553,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6939 u16 16),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3062,Z7529,Z3062,Z3062⟩⟩,⟨⟨(R u4 Z982 4),(R Z4854 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,(R Z6086 u46 46),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7098,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3413,(R (R Z7812 u46 46) u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3712,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z5274 u106 106),Z1182,Z1182⟩,⟨Z2010,Z6550,Z2010,Z2010⟩,⟨(R u117 Z2744 117),(R Z7294 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1409,(R (R Z5582 u62 62) u126 126),Z1409,Z1409⟩,⟨(R Z2159 u46 46),Z6839,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2922 57),(R Z7439 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4672,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1637 96),(R (R Z5835 u62 62) u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2347,Z6992,Z2347,Z2347⟩,⟨Z3098,Z7643,Z3098,Z3098⟩⟩,⟨⟨Z1018,(R Z4882 u78 78),Z1018,Z1018⟩,⟨(R u4 Z1833 4),Z6162,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2606,Z7132,Z2606,Z2606⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4891 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1848 68),(R (R Z6218 u46 46) u75 75),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,(R Z7141 u46 46),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z192 1),Z3721,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5284,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2016,(R Z6588 u46 46),Z2016,Z2016⟩,⟨(R u117 Z2750 117),(R Z7299 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4042 u62 62) u78 78) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5660,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2198,(R Z6852 u46 46),Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R Z7447 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R (R Z4704 u62 62) u126 126),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5850 u62 62) u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7004,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7648 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3551,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1114 86),(R Z4968 u79 79),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u53 Z1888 53),(R Z6304 u16 16),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2666,(R (R Z7184 u46 46) u75 75),Z2666,Z2666⟩⟩,⟨⟨(R Z251 u22 22),Z3760,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 Z1268 121),Z5359,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2038,(R (R Z6690 u46 46) u47 47),Z2038,Z2038⟩,⟨(R u53 Z2809 53),Z7343,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z506,Z4220,Z506,Z506⟩,⟨Z1450,(R (R Z5705 u62 62) u126 126),Z1450,Z1450⟩,⟨(R Z2240 u75 75),(R (R Z6902 u16 16) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u57 Z2948 57),(R Z7466 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z879,(R (R Z4732 u62 62) u126 126),Z879,Z879⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u79 79),(R (R Z7038 u16 16) u75 75),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7735,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3606,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,(R (R Z5020 u79 79) u106 106),Z1132,Z1132⟩,⟨Z1952,Z6350,Z1952,Z1952⟩,⟨Z2713,(R (R Z7224 u47 47) u75 75),Z2713,Z2713⟩⟩,⟨⟨Z317,Z3808,Z317,Z317⟩,⟨Z1316,Z5408,Z1316,Z1316⟩,⟨Z2065,Z6740,Z2065,Z2065⟩,⟨(R u117 Z2848 117),Z7383,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4499,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1496,(R Z5770 u106 106),Z1496,Z1496⟩,⟨Z2276,Z6926,Z2276,Z2276⟩,⟨(R u57 Z3013 57),Z7502,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4825 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨Z2493,(R Z7077 u16 16),Z2493,Z2493⟩,⟨Z3357,(R Z7784 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3677,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1167,(R Z5055 u79 79),Z1167,Z1167⟩,⟨Z1976,Z6474,Z1976,Z1976⟩,⟨(R u53 Z2732 53),(R Z7263 u75 75),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3860,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1340,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1340,Z1340⟩,⟨(R u57 Z2093 57),(R Z6788 u16 16),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2899 128),(R Z7423 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4607,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5802,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2325,Z6952,Z2325,Z2325⟩,⟨(R Z3078 u64 64),Z7568,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4861 u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,Z6114,Z1813,Z1813⟩,⟨Z2560,(R Z7114 u46 46),Z2560,Z2560⟩,⟨Z3424,(R (R Z7827 u46 46) u47 47),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z4896 u62 62) u78 78) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R Z6234 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,(R Z7159 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z207 65),Z3729,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),(R (R Z5301 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2023,Z6622,Z2023,Z2023⟩,⟨(R u53 Z2754 53),(R (R Z7303 u16 16) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z453,(R Z4080 u79 79),Z453,Z453⟩,⟨(R u91 Z1423 91),(R Z5667 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2215 u47 47),(R Z6874 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2935 121),(R Z7451 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z811,(R (R Z4715 u62 62) u126 126),Z811,Z811⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5858 u62 62) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2430,Z7009,Z2430,Z2430⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7657 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1118 86),(R Z4995 u79 79),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u117 Z1905 117),(R Z6312 u16 16),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2671,(R (R Z7190 u16 16) u75 75),Z2671,Z2671⟩⟩,⟨⟨(R Z276 u78 78),Z3775,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5371 u62 62) u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2047,Z6713,Z2047,Z2047⟩,⟨(R u53 Z2820 53),Z7357,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z518 u27 27),Z4252,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1464,(R (R Z5723 u62 62) u126 126),Z1464,Z1464⟩,⟨Z2245,(R Z6906 u75 75),Z2245,Z2245⟩,⟨(R u57 Z2955 57),(R Z7472 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z4742 u78 78) u79 79),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1706,(R Z5970 u16 16),Z1706,Z1706⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z7057,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7739,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1141,(R (R (R Z5034 u62 62) u79 79) u126 126),Z1141,Z1141⟩,⟨Z1961,Z6378,Z1961,Z1961⟩,⟨Z2717,(R Z7238 u75 75),Z2717,Z2717⟩⟩,⟨⟨(R Z332 u79 79),Z3828,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1326,(R (R Z5413 u62 62) u126 126),Z1326,Z1326⟩,⟨Z2070,(R (R Z6760 u46 46) u75 75),Z2070,Z2070⟩,⟨Z2875,(R Z7389 u47 47),Z2875,Z2875⟩⟩,⟨⟨Z602,Z4528,Z602,Z602⟩,⟨Z1500,(R Z5776 u106 106),Z1500,Z1500⟩,⟨(R Z2291 u106 106),Z6930,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3036 121),Z7513,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4844 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨Z2498,Z7083,Z2498,Z2498⟩,⟨Z3376,Z7797,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3690,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1175,(R (R Z5233 u62 62) u126 126),Z1175,Z1175⟩,⟨(R Z1998 u47 47),Z6494,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2737 117),(R (R Z7275 u47 47) u75 75),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3866,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 (R Z1388 u75 75) 91),Z5558,(R u91 (R Z1388 u75 75) 91),(R u91 (R Z1388 u75 75) 91)⟩,⟨(R u121 Z2123 121),Z6796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2905 128),(R Z7428 u16 16),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4616 u62 62) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5812 u62 62) u126 126),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2332,Z6973,Z2332,Z2332⟩,⟨(R u128 Z3089 128),(R Z7601 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,Z6133,Z1817,Z1817⟩,⟨Z2584,Z7122,Z2584,Z2584⟩,⟨Z3430,(R (R Z7843 u46 46) u47 47),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4901 u62 62) u78 78) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),Z6257,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2648,(R (R Z7167 u46 46) u47 47),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z214 65),Z3735,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5309,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2027,Z6646,Z2027,Z2027⟩,⟨(R u117 Z2782 117),Z7323,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z464,(R Z4105 u79 79),Z464,Z464⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5677,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2221,Z6887,Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R (R Z7457 u16 16) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4721 u62 62) u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5863,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2438,(R Z7019 u47 47),Z2438,Z2438⟩,⟨(R Z3237 u47 47),Z7691,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3586,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1122 86),(R Z5005 u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u117 Z1913 117),(R Z6326 u16 16),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2691,(R (R Z7194 u16 16) u75 75),Z2691,Z2691⟩⟩,⟨⟨Z291,Z3784,Z291,Z291⟩,⟨Z1288,(R (R Z5388 u62 62) u126 126),Z1288,Z1288⟩,⟨Z2056,(R Z6727 u46 46),Z2056,Z2056⟩,⟨(R u117 Z2834 117),Z7364,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4392,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,(R (R Z5741 u62 62) u126 126),Z1472,Z1472⟩,⟨Z2258,(R Z6912 u75 75),Z2258,Z2258⟩,⟨(R u121 Z2981 121),(R Z7477 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4772 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1729,Z5990,Z1729,Z1729⟩,⟨Z2484,(R Z7069 u16 16),Z2484,Z2484⟩,⟨Z3325,(R Z7755 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1153,(R Z5044 u79 79),Z1153,Z1153⟩,⟨Z1966,Z6402,Z1966,Z1966⟩,⟨(R u53 Z2723 53),(R Z7252 u75 75),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1331,Z5521,Z1331,Z1331⟩,⟨Z2079,(R Z6775 u46 46),Z2079,Z2079⟩,⟨(R Z2883 u64 64),(R Z7399 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z613,Z4552,Z613,Z613⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2295,(R Z6936 u16 16),Z2295,Z2295⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7522,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4848 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,Z6074,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7089,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3388,Z7806,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3707,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z5261,Z1179,Z1179⟩,⟨Z2007,(R Z6522 u47 47),Z2007,Z2007⟩,⟨(R u117 Z2741 117),(R (R Z7284 u47 47) u75 75),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R u91 (R Z1392 u75 75) 91),(R (R Z5570 u62 62) u126 126),(R u91 (R Z1392 u75 75) 91),(R u91 (R Z1392 u75 75) 91)⟩,⟨Z2138,Z6829,Z2138,Z2138⟩,⟨(R u57 Z2918 57),(R Z7432 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z669,Z4659,Z669,Z669⟩,⟨(R u91 Z1592 91),(R (R Z5826 u62 62) u126 126),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2344,Z6982,Z2344,Z2344⟩,⟨(R u128 Z3095 128),Z7638,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4879 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6149,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2600,Z7128,Z2600,Z2600⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1107 86),(R Z4926 u79 79),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u53 Z1877 53),Z6286,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2661,(R Z7176 u75 75),Z2661,Z2661⟩⟩,⟨⟨Z228,Z3741,Z228,Z228⟩,⟨(R u57 Z1253 57),(R (R Z5338 u62 62) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2032,Z6666,Z2032,Z2032⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7334,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4114 u62 62) u79 79) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1438 96),Z5695,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2236,Z6894,Z2236,Z2236⟩,⟨(R u121 Z2943 121),(R Z7462 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4728,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R (R Z5868 u62 62) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u79 79),(R Z7027 u46 46),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u128 Z3247 128),(R Z7719 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1126 86),(R (R Z5012 u79 79) u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1937,(R (R Z6338 u16 16) u47 47),Z1937,Z1937⟩,⟨Z2697,(R (R (R Z7198 u16 16) u46 46) u75 75),Z2697,Z2697⟩⟩,⟨⟨Z303,Z3797,Z303,Z303⟩,⟨Z1302,Z5403,Z1302,Z1302⟩,⟨Z2060,Z6736,Z2060,Z2060⟩,⟨(R u117 Z2844 117),Z7368,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4415 u62 62) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1479,(R (R Z5752 u62 62) u126 126),Z1479,Z1479⟩,⟨Z2267,(R Z6917 u16 16),Z2267,Z2267⟩,⟨(R u57 Z3001 57),(R (R Z7484 u16 16) u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z924,(R Z4795 u78 78),Z924,Z924⟩,⟨Z1738,Z6010,Z1738,Z1738⟩,⟨Z2489,(R Z7073 u16 16),Z2489,Z2489⟩,⟨Z3351,(R Z7778 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,(R Z5050 u79 79),Z1161,Z1161⟩,⟨Z1972,Z6456,Z1972,Z1972⟩,⟨(R u53 Z2727 53),(R Z7259 u75 75),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3841,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1336,Z5535,Z1336,Z1336⟩,⟨Z2083,(R Z6783 u16 16),Z2083,Z2083⟩,⟨Z2891,(R (R Z7408 u16 16) u47 47),Z2891,Z2891⟩⟩,⟨⟨Z624,(R (R (R Z4584 u62 62) u106 106) u126 126),Z624,Z624⟩,⟨Z1567,(R Z5787 u106 106),Z1567,Z1567⟩,⟨(R Z2320 u46 46),(R Z6940 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3072,Z7552,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z984 4),(R Z4855 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1796,(R Z6088 u46 46),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7107,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R Z7815 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z175,Z3713,Z175,Z175⟩,⟨Z1189,(R (R (R Z5275 u62 62) u106 106) u126 126),Z1189,Z1189⟩,⟨Z2011,(R Z6554 u46 46),Z2011,Z2011⟩,⟨(R u117 Z2745 117),(R Z7295 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3885,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1410,Z5583,Z1410,Z1410⟩,⟨Z2160,Z6842,Z2160,Z2160⟩,⟨(R u57 Z2927 57),(R (R Z7440 u16 16) u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z716,Z4683,Z716,Z716⟩,⟨(R u96 Z1638 96),(R (R Z5837 u62 62) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2376,Z6995,Z2376,Z2376⟩,⟨Z3102,Z7644,Z3102,Z3102⟩⟩,⟨⟨Z1023,(R (R (R Z4887 u62 62) u78 78) u126 126),Z1023,Z1023⟩,⟨(R u4 Z1834 4),(R (R Z6174 u16 16) u75 75),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2607,(R Z7133 u46 46),Z2607,Z2607⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4892 u62 62) u78 78) u126 126),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1851 68),(R (R Z6220 u46 46) u75 75),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,(R Z7142 u47 47),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z193 1),Z3722,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z5290 u62 62) u126 126),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2018,Z6594,Z2018,Z2018⟩,⟨(R u117 Z2751 117),(R Z7300 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4043 u62 62) u78 78) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),(R Z5663 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2210 u47 47),(R Z6853 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2932 121),(R Z7448 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4708,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u96 Z1644 96),(R (R Z5852 u62 62) u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z7005 u46 46),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7649 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1115 86),(R (R (R Z4977 u62 62) u79 79) u126 126),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u53 Z1891 53),(R Z6306 u16 16),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2667,(R (R Z7185 u47 47) u75 75),Z2667,Z2667⟩⟩,⟨⟨(R Z254 u22 22),Z3761,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u121 Z1270 121),(R (R Z5361 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2040,(R (R Z6692 u46 46) u47 47),Z2040,Z2040⟩,⟨(R u53 Z2810 53),(R Z7349 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z514 u27 27),Z4239,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1452,(R (R Z5707 u62 62) u126 126),Z1452,Z1452⟩,⟨(R Z2241 u75 75),(R Z6903 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u57 Z2949 57),(R Z7468 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4734 u78 78) u79 79),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1698 65),Z5958,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,(R Z7043 u75 75),Z2454,Z2454⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7736,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R Z5026 u79 79),Z1134,Z1134⟩,⟨Z1954,Z6354,Z1954,Z1954⟩,⟨Z2714,(R Z7228 u75 75),Z2714,Z2714⟩⟩,⟨⟨(R Z328 u79 79),Z3823,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1319,Z5409,Z1319,Z1319⟩,⟨Z2066,(R Z6744 u46 46),Z2066,Z2066⟩,⟨Z2857,(R Z7384 u46 46),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4506 u62 62) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1497,Z1497⟩,⟨Z2278,Z6927,Z2278,Z2278⟩,⟨(R u121 Z3027 121),(R Z7508 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4838 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1762 u106 106),Z6038,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u128 Z2494 128),(R (R Z7078 u16 16) u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3359,(R Z7788 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3680,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1169,(R (R (R Z5056 u62 62) u79 79) u126 126),Z1169,Z1169⟩,⟨Z1977,(R Z6478 u46 46),Z1977,Z1977⟩,⟨(R u53 Z2734 53),(R Z7265 u75 75),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1372 91),(R Z5550 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2095 57),(R (R Z6789 u16 16) u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2902 128),(R Z7424 u16 16),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4608,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5805 u62 62) u126 126),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2326,Z6961,Z2326,Z2326⟩,⟨(R u128 Z3083 128),(R Z7574 u46 46),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4862 u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,Z6122,Z1814,Z1814⟩,⟨Z2576,(R Z7115 u47 47),Z2576,Z2576⟩,⟨Z3425,(R Z7833 u46 46),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R Z4898 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R Z6236 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2644,(R Z7160 u47 47),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z208 65),Z3730,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1217 96),Z5303,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2024,Z6634,Z2024,Z2024⟩,⟨(R u53 Z2756 53),(R (R Z7304 u16 16) u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z459,(R (R Z4084 u79 79) u106 106),Z459,Z459⟩,⟨(R u91 Z1424 91),(R Z5669 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2216,(R (R Z6878 u46 46) u47 47),Z2216,Z2216⟩,⟨(R u121 Z2936 121),(R Z7454 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4716 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5860 u62 62) u126 126),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2432,(R Z7013 u47 47),Z2432,Z2432⟩,⟨(R Z3233 u64 64),Z7662,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1119 86),(R Z4997 u79 79),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u117 Z1907 117),(R Z6314 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2673,(R (R Z7191 u16 16) u75 75),Z2673,Z2673⟩⟩,⟨⟨Z281,Z3776,Z281,Z281⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2052,(R Z6716 u16 16),Z2052,Z2052⟩,⟨(R u53 Z2821 53),(R Z7358 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,(R (R Z4305 u62 62) u126 126),Z546,Z546⟩,⟨Z1469,(R (R Z5730 u62 62) u126 126),Z1469,Z1469⟩,⟨Z2248,(R Z6907 u75 75),Z2248,Z2248⟩,⟨(R u57 Z2956 57),(R Z7474 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4747 u78 78) u79 79),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R Z7064 u46 46),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3317,Z7743,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R Z5035 u79 79),Z1146,Z1146⟩,⟨Z1963,(R Z6386 u46 46),Z1963,Z1963⟩,⟨Z2718,(R (R Z7245 u47 47) u75 75),Z2718,Z2718⟩⟩,⟨⟨(R Z333 u79 79),Z3829,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1328,(R (R Z5415 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2072,(R (R Z6761 u47 47) u75 75),Z2072,Z2072⟩,⟨Z2878,(R (R Z7392 u46 46) u47 47),Z2878,Z2878⟩⟩,⟨⟨Z603,Z4539,Z603,Z603⟩,⟨Z1506,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1506,Z1506⟩,⟨(R Z2292 u106 106),(R Z6933 u16 16),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3037 121),Z7516,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z966,(R Z4845 u78 78),Z966,Z966⟩,⟨Z1770,Z6054,Z1770,Z1770⟩,⟨(R u128 Z2499 128),Z7085,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3382,Z7801,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3691,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,Z5247,Z1176,Z1176⟩,⟨(R Z2001 u47 47),Z6510,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2738 117),(R (R Z7279 u46 46) u75 75),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3868,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1389 91),(R (R Z5564 u62 62) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2125 121),Z6809,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R Z7429 u16 16),Z2908,Z2908⟩⟩,⟨⟨Z657,Z4620,Z657,Z657⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5814 u62 62) u126 126),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2334,Z6976,Z2334,Z2334⟩,⟨(R u128 Z3090 128),(R Z7619 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4873 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨Z2585,(R Z7124 u46 46),Z2585,Z2585⟩,⟨Z3441,(R Z7844 u46 46),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1103 86),(R Z4902 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u68 Z1864 68),Z6260,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,(R Z7168 u46 46),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3737,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1226 96),(R (R Z5310 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2028,Z6654,Z2028,Z2028⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7328 u46 46),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z466,(R Z4108 u79 79),Z466,Z466⟩,⟨(R u96 Z1431 96),(R (R Z5678 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2223,Z6888,Z2223,Z2223⟩,⟨(R u121 Z2940 121),(R (R Z7458 u16 16) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4722 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5864 u62 62) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2439,Z7020,Z2439,Z2439⟩,⟨(R u128 Z3243 128),(R Z7693 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1123 86),(R Z5008 u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u117 Z1914 117),(R Z6330 u16 16),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2692,(R (R Z7195 u16 16) u75 75),Z2692,Z2692⟩⟩,⟨⟨Z295,Z3786,Z295,Z295⟩,⟨Z1291,(R (R Z5395 u62 62) u126 126),Z1291,Z1291⟩,⟨Z2057,(R Z6728 u47 47),Z2057,Z2057⟩,⟨(R u117 Z2835 117),Z7365,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4407,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,Z5744,Z1473,Z1473⟩,⟨Z2259,(R (R Z6913 u46 46) u75 75),Z2259,Z2259⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7479 u16 16) u46 46),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u86 Z908 86),(R Z4777 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1734,Z5998,Z1734,Z1734⟩,⟨(R u128 Z2486 128),(R Z7070 u16 16),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3331,(R Z7759 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1155,(R (R (R Z5045 u62 62) u79 79) u126 126),Z1155,Z1155⟩,⟨Z1968,Z6442,Z1968,Z1968⟩,⟨(R u53 Z2724 53),(R (R Z7253 u46 46) u75 75),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1332,Z5525,Z1332,Z1332⟩,⟨Z2080,(R Z6780 u16 16),Z2080,Z2080⟩,⟨(R Z2884 u64 64),(R Z7400 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z614,(R (R (R Z4581 u62 62) u106 106) u126 126),Z614,Z614⟩,⟨(R u86 Z1531 86),(R Z5783 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6937 u16 16),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7525,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4850 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,Z6078,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7091 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3390,(R Z7808 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3708,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,(R Z5268 u106 106),Z1180,Z1180⟩,⟨Z2008,Z6526,Z2008,Z2008⟩,⟨(R u117 Z2742 117),(R (R (R Z7287 u46 46) u47 47) u75 75),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R Z1393 u75 75) 91),(R (R Z5575 u62 62) u126 126),(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩,⟨Z2151,Z6831,Z2151,Z2151⟩,⟨(R u57 Z2920 57),(R Z7434 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z4666 u62 62) u126 126),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u91 Z1597 91),(R (R Z5830 u62 62) u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2345,Z6985,Z2345,Z2345⟩,⟨(R u128 Z3096 128),(R Z7639 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4880 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R Z6154 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2601,Z7129,Z2601,Z2601⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1108 86),(R (R (R Z4935 u62 62) u79 79) u126 126),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u53 Z1879 53),(R Z6294 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,(R Z7178 u75 75),Z2662,Z2662⟩⟩,⟨⟨Z243,Z3756,Z243,Z243⟩,⟨(R u57 Z1254 57),Z5339,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2033,(R Z6674 u46 46),Z2033,Z2033⟩,⟨Z2806,Z7338,Z2806,Z2806⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4115 u62 62) u79 79) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1439 96),(R (R Z5696 u62 62) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2237 u75 75),Z6895,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u121 Z2944 121),(R Z7463 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4729 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1674 1),(R (R Z5869 u62 62) u126 126),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2450 u79 79),(R Z7028 u47 47),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3263,(R Z7723 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3595,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1127 86),(R (R Z5014 u79 79) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z1945 u46 46),(R (R Z6340 u16 16) u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2698,(R (R (R Z7199 u16 16) u47 47) u75 75),Z2698,Z2698⟩⟩,⟨⟨Z304,Z3799,Z304,Z304⟩,⟨Z1305,Z5404,Z1305,Z1305⟩,⟨Z2061,Z6737,Z2061,Z2061⟩,⟨(R u117 Z2845 117),(R Z7373 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4416 u62 62) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,(R Z5757 u106 106),Z1485,Z1485⟩,⟨Z2273,Z6919,Z2273,Z2273⟩,⟨(R u57 Z3002 57),(R (R Z7486 u16 16) u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z930,(R (R (R Z4797 u62 62) u78 78) u126 126),Z930,Z930⟩,⟨Z1744,(R Z6014 u46 46),Z1744,Z1744⟩,⟨(R u128 Z2490 128),(R Z7074 u16 16),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3352,(R Z7779 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3671,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1162,(R (R (R Z5052 u62 62) u79 79) u126 126),Z1162,Z1162⟩,⟨Z1973,Z6462,Z1973,Z1973⟩,⟨(R u53 Z2728 53),(R Z7260 u75 75),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3854,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1337,Z5538,Z1337,Z1337⟩,⟨(R u57 Z2086 57),(R Z6784 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2893 128),(R Z7411 u16 16),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z644,(R Z4588 u106 106),Z644,Z644⟩,⟨Z1568,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1568,Z1568⟩,⟨(R Z2321 u47 47),(R (R Z6942 u16 16) u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3073 u64 64),(R Z7553 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4856 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1802,Z6094,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7108,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R Z7819 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3715,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1192,(R Z5276 u106 106),Z1192,Z1192⟩,⟨Z2012,(R Z6556 u46 46),Z2012,Z2012⟩,⟨(R u117 Z2747 117),(R Z7296 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5584 u62 62) u126 126),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2161 u46 46),Z6843,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2928 57),(R (R Z7441 u16 16) u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z717,(R (R Z4686 u62 62) u126 126),Z717,Z717⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5841 u62 62) u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6997 u46 46),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7645,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4888 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),(R (R Z6176 u16 16) u75 75),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2608,Z7135,Z2608,Z2608⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31863 ok31863)
