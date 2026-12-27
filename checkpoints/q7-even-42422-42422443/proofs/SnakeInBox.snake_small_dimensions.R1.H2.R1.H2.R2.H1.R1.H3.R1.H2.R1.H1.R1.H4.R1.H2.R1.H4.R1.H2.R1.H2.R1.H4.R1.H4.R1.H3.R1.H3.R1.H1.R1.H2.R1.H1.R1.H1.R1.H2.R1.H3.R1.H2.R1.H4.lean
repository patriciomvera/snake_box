import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s22996 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144009971924451374) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 9298122879135705120814) (lf 2751782949) (lf 2751782949)) (node (lf 1008921229322191048) (lf 999890386807996438) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2072827)) (node (node (lf 1812062219) (lf 1144031962022789206) (lf 1812062219) (lf 1812062219)) (node (lf 1532083) (lf 9371909873022863589454) (lf 1532083) (lf 1532083)) (node (lf 15101305037) (lf 118757591285786) (lf 15101305037) (lf 15101305037)) (lf 3244321)) (node (node (lf 12013723795) (lf 1135009369000722460) (lf 12013723795) (lf 12013723795)) (node (lf 1540272) (lf 990876589812301836) (lf 1540272) (lf 1540272)) (node (lf 108203214782563297027211302) (lf 122057602351152) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473761)) (node (node (lf 10478020867438799962132) (lf 9371972897029367824414) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 44535388872717) (lf 999902480899211278) (lf 44535388872717) (lf 44535388872717)) (node (lf 909359) (lf 14899937368) (lf 909359) (lf 909359)) (lf 126450682527749))) (node (node (node (lf 1335435) (lf 918836583665713157) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1135020364117164086) (lf 1400875) (lf 1400875)) (node (lf 14832787605) (lf 120956345892886) (lf 14832787605) (lf 14832787605)) (lf 210015244697662)) (node (node (lf 918813498284261508) (lf 86864371630108) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638441930775) (lf 9372081019704308629600) (lf 34638441930775) (lf 34638441930775)) (node (lf 1144037465621446814) (lf 990906277968871456) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3277113)) (node (node (lf 84023517546408279848181766) (lf 1144031961552699420) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125907840311491) (lf 846753699920838668) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257865) (lf 114354578505784) (lf 15638257865) (lf 15638257865)) (lf 3285391)) (node (node (lf 88521357582479) (lf 138546787041324) (lf 88521357582479) (lf 88521357582479)) (node (lf 121509793800333) (lf 7674521155976508391444) (lf 121509793800333) (lf 121509793800333)) (lf 7047094321) (lf 1008893187010068510))) (node (node (node (lf 319495) (lf 1144016568994218042) (lf 319495) (lf 319495)) (node (lf 90673421184014633310388236) (lf 7896125300132025040954) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122610110881991) (lf 720660606935629850) (lf 122610110881991) (lf 122610110881991)) (lf 3227913)) (node (node (lf 7600770206283894702214) (lf 113254932512796) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11584825526706189451290) (lf 15235153968) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890961617) (lf 990888686185218086) (lf 123709890961617) (lf 123709890961617)) (lf 3260743)) (node (node (lf 5972959257) (lf 1134993975837818910) (lf 5972959257) (lf 5972959257)) (node (lf 8486466157489772093574) (lf 81373390077966) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 12616974396) (lf 1941731) (lf 1941731)) (lf 3187075)) (node (node (lf 87046200935750735069642768) (lf 1144027563506122796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 122609573945543) (lf 999895884231999508) (lf 122609573945543) (lf 122609573945543)) (lf 13651122103079349665842) (lf 102258474057733))) (node (node (node (lf 1187973) (lf 1035941170838618117) (lf 1187973) (lf 1187973)) (node (lf 792729753094504590) (lf 9298167921729048674362) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12691792317210438467608) (lf 990895282449776666) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3277077)) (node (node (lf 10805715087) (lf 1144009971319816220) (lf 10805715087) (lf 10805715087)) (node (lf 16980091067) (lf 78074720927756) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 7674737338654227218470) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473751)) (node (node (lf 837756402512576650) (lf 8486340030305348829214) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15638012103) (lf 7969714093854136991758) (lf 15638012103) (lf 15638012103)) (node (lf 1024109) (lf 14496235582) (lf 1024109) (lf 1024109)) (lf 86870478536709)) (node (node (lf 11342749859) (lf 963865983540707374) (lf 11342749859) (lf 11342749859)) (node (lf 53331750412365) (lf 14899380244) (lf 53331750412365) (lf 53331750412365)) (lf 8523800631) (lf 95666571755566)))) (node (node (node (node (lf 548875) (lf 112159112134710) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 9372080992216517935150) (lf 3288670245) (lf 3288670245)) (node (lf 1008921229322158224) (lf 96767089967126) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 208915598835820)) (node (node (lf 13624254603) (lf 1135030260460388448) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 9372081009808703979598) (lf 12550824083) (lf 12550824083)) (node (lf 123710025162959) (lf 127553684439066) (lf 123710025162959) (lf 123710025162959)) (lf 3260711)) (node (node (lf 7748434236364146507923) (lf 1008918473160097820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12617908384) (lf 720652910354235404) (lf 12617908384) (lf 12617908384)) (node (lf 128108608413863) (lf 999907980739133488) (lf 128108608413863) (lf 128108608413863)) (lf 3424613)) (node (node (lf 18144022454287) (lf 95661135872044) (lf 18144022454287) (lf 18144022454287)) (node (lf 12249124496039062568972) (lf 122055320649742) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8523735119) (lf 138546786828295))) (node (node (node (lf 1597603) (lf 963872580610506757) (lf 1597603) (lf 1597603)) (node (lf 3959775243) (lf 1035945568885194806) (lf 3959775243) (lf 3959775243)) (node (lf 14832672917) (lf 7674728322658879438870) (lf 14832672917) (lf 14832672917)) (lf 140204511772910)) (node (node (lf 43433863667727) (lf 918821190502694940) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730988573316399126) (lf 1130491476929937422) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843297) (lf 14765260832) (lf 1843297) (lf 1843297)) (lf 3391803)) (node (node (lf 963853893275631750) (lf 1144037459110920220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8412634141899923931268) (lf 936825693676224524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 936857579513495608) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457393)) (node (node (lf 122606218043535) (lf 963872580610506796) (lf 122606218043535) (lf 122606218043535)) (node (lf 8707800064226900869260) (lf 693635710636474388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657385143260282928) (lf 1035914784774340638))) (node (node (node (lf 1368199) (lf 963882479369502796) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 9371864826031473524794) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 87971265249306) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 1187857) (lf 126450682658844) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 811070) (lf 103916399583387) (lf 103916399583387)) (node (lf 8302034753247350751392) (lf 846767993437749286) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3440973)) (node (node (lf 14563877015) (lf 9297942726354516951070) (lf 14563877015) (lf 14563877015)) (node (lf 5436416071) (lf 7305586271203111387150) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 990906279847919676) (lf 1958115) (lf 1958115)) (lf 3416479)) (node (node (lf 15100813465) (lf 1144031961552699436) (lf 15100813465) (lf 15100813465)) (node (lf 122609573945487) (lf 846758097967349780) (lf 122609573945487) (lf 122609573945487)) (lf 2023603) (lf 112159112134700))) (node (node (node (lf 1253521) (lf 1135020364855738446) (lf 1253521) (lf 1253521)) (node (lf 1071953480082833550) (lf 9298194943326812946490) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1777879) (lf 936833390257618970) (lf 1777879) (lf 1777879)) (lf 3227927)) (node (node (lf 11879456909) (lf 117653515976732) (lf 11879456909) (lf 11879456909)) (node (lf 34638576148511) (lf 6936642381429482881036) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307766132933) (lf 114360350015526) (lf 130307766132933) (lf 130307766132933)) (lf 3227993)) (node (node (lf 102264984453258) (lf 7896125284738862252062) (lf 102264984453258) (lf 102264984453258)) (node (lf 14564335817) (lf 747675607630135310) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 114362363281476) (lf 7315693645) (lf 7315693645)) (lf 9060057116)) (node (node (lf 56628540203047) (lf 7600896323561772761134) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223439) (lf 990876590483390486) (lf 6510223439) (lf 6510223439)) (lf 2089207) (lf 918829986595848197)))) (node (node (node (node (lf 1138821) (lf 123154362794038) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 1026922976333217846) (lf 7046832169) (lf 7046832169)) (node (lf 1761491) (lf 122055857471510) (lf 1761491) (lf 1761491)) (lf 1711436585663037500)) (node (node (lf 11476885643) (lf 1135032459349426276) (lf 11476885643) (lf 11476885643)) (node (lf 12684927125) (lf 9371972927815693402198) (lf 12684927125) (lf 12684927125)) (node (lf 123710025097375) (lf 990895282852429856) (lf 123710025097375) (lf 123710025097375)) (lf 3457325)) (node (node (lf 1243008891927830532) (lf 1008919572671741980) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 13356277955) (lf 7305649320498383061004) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 114361021104176) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424615)) (node (node (lf 34636831121423) (lf 1144009971319816236) (lf 34636831121423) (lf 34636831121423)) (node (lf 121509793849485) (lf 990906276760911886) (lf 121509793849485) (lf 121509793849485)) (lf 16040911055) (lf 139647037456412))) (node (node (node (lf 303109) (lf 1026922978548154426) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 1035951066443415606) (lf 12550758563) (lf 12550758563)) (node (lf 120960373522580) (lf 990906277297782806) (lf 120960373522580) (lf 120960373522580)) (lf 3195139)) (node (node (lf 96217938927759) (lf 1026907583170199580) (lf 96217938927759) (lf 96217938927759)) (node (lf 1405154423445192728) (lf 1130491477466808342) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 193520556703776) (lf 96768029491236) (lf 193520556703776) (lf 193520556703776)) (lf 3522875)) (node (node (lf 1677910037) (lf 1135033558256893980) (lf 1677910037) (lf 1677910037)) (node (lf 98531217785703672605851654) (lf 108861046964236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 14496235576) (lf 892971) (lf 892971)) (lf 3359091)) (node (node (lf 999887088878010510) (lf 1135009369000722476) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1695823) (lf 6936696429023057936404) (lf 1695823) (lf 1695823)) (lf 958547) (lf 1144001175226662917))) (node (node (node (lf 598021) (lf 1035940071326973957) (lf 598021) (lf 598021)) (node (lf 34637904994319) (lf 9298086856935755857978) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191327264458147414166) (lf 792718200973688858) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162383)) (node (node (lf 5435957263) (lf 837765192095219740) (lf 5435957263) (lf 5435957263)) (node (lf 9224218816401005428890) (lf 1859804) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013430876934635680) (lf 846767993571999782) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359055)) (node (node (lf 1269787) (lf 963857187447685150) (lf 1269787) (lf 1269787)) (node (lf 5973286981) (lf 999881590177972238) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 1044956072446328892) (lf 1859787) (lf 1859787)) (lf 3539325)) (node (node (lf 2617548835) (lf 1035953265466703916) (lf 2617548835) (lf 2617548835)) (node (lf 122609439662223) (lf 120956211675156) (lf 122609439662223) (lf 122609439662223)) (lf 1859763) (lf 117656670355500))) (node (node (node (lf 1646745) (lf 1008923973335646294) (lf 1646745) (lf 1646745)) (node (lf 3288703017) (lf 9371873843126332932172) (lf 3288703017) (lf 3288703017)) (node (lf 1777865) (lf 10335272986) (lf 1777865) (lf 1777865)) (lf 3162395)) (node (node (lf 14027202705) (lf 138546787041308) (lf 14027202705) (lf 14027202705)) (node (lf 69823216705567) (lf 81373255860236) (lf 69823216705567) (lf 69823216705567)) (node (lf 1062977070778040516) (lf 14765309990) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391835)) (node (node (lf 33537319477275) (lf 9298086841542593069086) (lf 33537319477275) (lf 33537319477275)) (node (lf 630859) (lf 91268994875406) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 122060556255302) (lf 7315497005) (lf 7315497005)) (lf 102263507337244)) (node (node (lf 127005338443943) (lf 9297996778346138517550) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223433) (lf 990879889018322966) (lf 6510223433) (lf 6510223433)) (lf 17114783959) (lf 1026916379263352837)))) (node (node (node (node (lf 1138823) (lf 138547391594550) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1144026463994478646) (lf 15637749927) (lf 15637749927)) (node (lf 14430134419) (lf 999902481436082198) (lf 14430134419) (lf 14430134419)) (lf 1139548160517701820)) (node (node (lf 42334217805837) (lf 1135033558861054054) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366039732372) (lf 9298185957018279116896) (lf 103366039732372) (lf 103366039732372)) (node (lf 140202699579551) (lf 122056528609312) (lf 140202699579551) (lf 140202699579551)) (lf 3309873)) (node (node (lf 47832447049751) (lf 1144027563506122780) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 999895883695128588) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 127555160834096) (lf 57731273498665) (lf 57731273498665)) (lf 3391851)) (node (node (lf 34636696838159) (lf 117653515976748) (lf 34636696838159) (lf 34636696838159)) (node (lf 130306960662733) (lf 122060555796494) (lf 130306960662733) (lf 130306960662733)) (lf 16040714415) (lf 837756401169678366))) (node (node (node (lf 1351813) (lf 1135009369605242938) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 1135032458745249846) (lf 33538393350157) (lf 33538393350157)) (node (lf 47834326425623) (lf 122060555862038) (lf 47834326425623) (lf 47834326425623)) (lf 3514795)) (node (node (lf 113810124955787) (lf 95660598984732) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638576050203) (lf 1130500274231050272) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 103365099356196) (lf 123710025212065) (lf 123710025212065)) (lf 3227973)) (node (node (lf 2214797333) (lf 837756396002181150) (lf 2214797333) (lf 2214797333)) (node (lf 127008023109831) (lf 122060555780108) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 15570108472) (lf 811051) (lf 811051)) (lf 3195253)) (node (node (lf 18144022470673) (lf 1135019264605519916) (lf 18144022470673) (lf 18144022470673)) (node (lf 12322920481182758551566) (lf 7674593213570546450452) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 974899) (lf 95666437472300))) (node (node (node (lf 1187975) (lf 1144026464464650316) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 9298122885732774887482) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798001593970114710) (lf 936833390257569818) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326223)) (node (node (lf 3288604689) (lf 1008901980485435420) (lf 3288604689) (lf 3288604689)) (node (lf 68723570860077) (lf 15571116136) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 120957419634726) (lf 1892579) (lf 1892579)) (lf 3490127)) (node (node (lf 3959676955) (lf 1144001175226859550) (lf 3959676955) (lf 3959676955)) (node (lf 7047159881) (lf 990876589946519566) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 122058944577598) (lf 1663147) (lf 1663147)) (lf 3441023)) (node (node (lf 11476983971) (lf 1144052852273938476) (lf 11476983971) (lf 11476983971)) (node (lf 8781650092566125297806) (lf 990906277163565076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 204517485224036) (lf 126452763508780))) (node (node (node (lf 1006739467) (lf 1135024762163740677) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 9371954907919625748556) (lf 11879702673) (lf 11879702673)) (node (lf 23220338762) (lf 990906277566218266) (lf 23220338762) (lf 23220338762)) (lf 3490077)) (node (node (lf 1812127763) (lf 963872580610506780) (lf 1812127763) (lf 1812127763)) (node (lf 69823216607263) (lf 82472767504396) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892455) (lf 11811618864) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 18143888187405) (lf 9371909846634584522782) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758980235) (lf 936826793187803150) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 122060556337232) (lf 1957999) (lf 1957999)) (lf 113258757996572)) (node (node (lf 1035920284480454790) (lf 8265060175009817395246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858316945) (lf 6936723451720333836310) (lf 114912858316945) (lf 114912858316945)) (lf 2015464) (lf 1135002772535476270))))) (node (node (node (node (node (lf 548871) (lf 102263507337270) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 9371909855430677545006) (lf 3288670247) (lf 3288670247)) (node (lf 8265082710607389065360) (lf 91269531746326) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2089211)) (node (node (lf 9597722763) (lf 1144031962157006934) (lf 9597722763) (lf 9597722763)) (node (lf 1466531) (lf 9371954909019137376334) (lf 1466531) (lf 1466531)) (node (lf 16980386013) (lf 122060555894810) (lf 16980386013) (lf 16980386013)) (lf 3277089)) (node (node (lf 14161207443) (lf 1144016568389681180) (lf 14161207443) (lf 14161207443)) (node (lf 1540256) (lf 999883789067042828) (lf 1540256) (lf 1540256)) (node (lf 131407277777095) (lf 11811668016) (lf 131407277777095) (lf 131407277777095)) (lf 3490145)) (node (node (lf 10478020865789331144716) (lf 9298194927933650157598) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12249124497688531386436) (lf 103363622961166) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 1818844) (lf 8523735143) (lf 8523735143)) (lf 126452897726492))) (node (node (node (lf 1597579) (lf 918836587491065914) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 1144027563506122806) (lf 3154485291) (lf 3154485291)) (node (lf 14832836805) (lf 122055857520662) (lf 14832836805) (lf 14832836805)) (lf 210015244632126)) (node (node (lf 112159649513604) (lf 783713199668314140) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339772698647) (lf 9371981942711529554020) (lf 31339772698647) (lf 31339772698647)) (node (lf 1144037465621381278) (lf 114359947362336) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309881)) (node (node (lf 118208171532435) (lf 1026943867054456860) (lf 118208171532435) (lf 118208171532435)) (node (lf 13758963909) (lf 990895281510252556) (lf 13758963909) (lf 13758963909)) (node (lf 15638257833) (lf 14898675768) (lf 15638257833) (lf 15638257833)) (lf 3375473)) (node (node (lf 122606352326807) (lf 139646432886828) (lf 122606352326807) (lf 122606352326807)) (node (lf 130306960629901) (lf 82473304375316) (lf 130306960629901) (lf 130306960629901)) (lf 1657385143260479568) (lf 1026907583170199557))) (node (node (node (lf 581639) (lf 927853678659469317) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 8412634134196832010298) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122610110881943) (lf 7969714100451206758426) (lf 122610110881943) (lf 122610110881943)) (lf 3260681)) (node (node (lf 7600842263877932630150) (lf 117653515894812) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11584834533905444192282) (lf 1859640) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709890961569) (lf 999895885439959078) (lf 123709890961569) (lf 123709890961569)) (lf 3342663)) (node (node (lf 5973155865) (lf 1144001175226777630) (lf 5973155865) (lf 5973155865)) (node (lf 8486466157489704943750) (lf 5682272792713718054926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 107764756545596) (lf 2056429) (lf 2056429)) (lf 3219847)) (node (node (lf 10805829785) (lf 1008923970718318636) (lf 10805829785) (lf 10805829785)) (node (lf 131405666967751) (lf 96766955749396) (lf 131405666967751) (lf 131405666967751)) (lf 2056439) (lf 102263507337260))) (node (node (node (lf 1253509) (lf 1035941172919189582) (lf 1253509) (lf 1253509)) (node (lf 1071953480082866342) (lf 9371954898024021098554) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1549287205854838808) (lf 103364428267546) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3326229)) (node (node (lf 11879456911) (lf 102258474139676) (lf 11879456911) (lf 11879456911)) (node (lf 16980091067) (lf 5682263784414951669772) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 108862791794726) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490135)) (node (node (lf 86871821664394) (lf 9297996769550045495326) (lf 86871821664394) (lf 86871821664394)) (node (lf 14027399365) (lf 990879888481452046) (lf 14027399365) (lf 14027399365)) (node (lf 893005) (lf 14899970110) (lf 893005) (lf 893005)) (lf 138547525812229)) (node (node (lf 15369281699) (lf 1008901980485500974) (lf 15369281699) (lf 15369281699)) (node (lf 5436465229) (lf 127553281785876) (lf 5436465229) (lf 5436465229)) (lf 7986798679) (lf 837765192095219717)))) (node (node (node (node (lf 286739) (lf 113258757996598) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 918836583665713206) (lf 3825541157) (lf 3825541157)) (node (lf 1008921229187940496) (lf 846759197344727062) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1711436585663037500)) (node (node (lf 10403045515) (lf 1144037459715145824) (lf 10403045515) (lf 10403045515)) (node (lf 12685041829) (lf 8486511197877514797142) (lf 12685041829) (lf 12685041829)) (node (lf 140202833862871) (lf 747685502832132128) (lf 140202833862871) (lf 140202833862871)) (lf 3309863)) (node (node (lf 1220629) (lf 1135019264605519900) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 990879888347234316) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 108863462883376) (lf 135805189808295) (lf 135805189808295)) (lf 3457381)) (node (node (lf 34636831121435) (lf 837765192095219756) (lf 34636831121435) (lf 34636831121435)) (node (lf 12249124497688531337228) (lf 9529966606) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8523735087) (lf 138547525812252))) (node (node (node (lf 7158066364012550996100) (lf 963872583899070522) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1135024762163740726) (lf 11745452195) (lf 11745452195)) (node (lf 120960776290500) (lf 107762206408726) (lf 120960776290500) (lf 120960776290500)) (lf 140204511772894)) (node (node (lf 81604190059559036492267526) (lf 927828389891653660) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1405154423445192728) (lf 15234875406) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332287299617) (lf 14899478560) (lf 53332287299617) (lf 53332287299617)) (lf 3440955)) (node (node (lf 963857191877664902) (lf 1035953265466703900) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1630279) (lf 972854491232059404) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 120960238354488) (lf 909421) (lf 909421)) (lf 3482023)) (node (node (lf 720663361889681550) (lf 1008908577555300396) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8707854109071898132620) (lf 7674539170375017906196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1657384043480219696) (lf 1134993975837704197))) (node (node (node (lf 1630343) (lf 963882479503720524) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 7896134307331279798330) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609976533143) (lf 738675005445144602) (lf 122609976533143) (lf 122609976533143)) (lf 3244301)) (node (node (lf 1140973581) (lf 138546786959388) (lf 1140973581) (lf 1140973581)) (node (lf 1126003273486450858) (lf 1859646) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1013431976714764448) (lf 936839987327336486) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457357)) (node (node (lf 10805780629) (lf 9371729702649489375262) (lf 10805780629) (lf 10805780629)) (node (lf 5973286983) (lf 7674521152677973508110) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 114361826410556) (lf 2056431) (lf 2056431)) (lf 3441021)) (node (node (lf 15100813457) (lf 1026943867054456876) (lf 15100813457) (lf 15100813457)) (node (lf 122609439695047) (lf 103364025614356) (lf 122609439695047) (lf 122609439695047)) (lf 2056403) (lf 113254932512773))) (node (node (node (lf 1384593) (lf 1144027563506122757) (lf 1384593) (lf 1384593)) (node (lf 1071952929991475342) (lf 9371981919621785370682) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101272279) (lf 972862187813453850) (lf 15101272279) (lf 15101272279)) (lf 3277079)) (node (node (lf 14026940557) (lf 123151745204252) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705591) (lf 666609714825691148) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132901) (lf 999917875672842278) (lf 130307766132901) (lf 130307766132901)) (lf 3277145)) (node (node (lf 837756402512576650) (lf 9298077834343338311710) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15638077641) (lf 7674593210272011567118) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 118760409858116) (lf 7315693613) (lf 7315693613)) (lf 95666571690012)) (node (node (lf 88858040197222780681601030) (lf 7896044228741662457902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465169) (lf 999883789738131478) (lf 5436465169) (lf 5436465169)) (lf 2023655) (lf 918829990421299246)))) (node (node (node (node (lf 1204357) (lf 125351036895237) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 1135009369000722486) (lf 7046897705) (lf 7046897705)) (node (lf 1728707) (lf 10066788374) (lf 1728707) (lf 1728707)) (lf 139105000063196)) (node (node (lf 7453250302387237781643) (lf 1144039658134208517) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12617924772) (lf 9298194958719975735382) (lf 12617924772) (lf 12617924772)) (node (lf 140202833862815) (lf 103364830920736) (lf 140202833862815) (lf 140202833862815)) (lf 3506477)) (node (node (lf 1220755) (lf 1026933971449659420) (lf 1220755) (lf 1220755)) (node (lf 13624729795) (lf 90169349013516) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 118759067680816) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)) (node (node (lf 17044242358287) (lf 102258474139692) (lf 17044242358287) (lf 17044242358287)) (node (lf 121510062301381) (lf 114358739402766) (lf 121510062301381) (lf 121510062301381)) (lf 16040911023) (lf 86864371630085))) (node (node (node (lf 565253) (lf 1026922978682372154) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 1135030259721961526) (lf 12550758539) (lf 12550758539)) (node (lf 120960776175764) (lf 999913476552523798) (lf 120960776175764) (lf 120960776175764)) (lf 3260675)) (node (node (lf 113810124972175) (lf 1035914782559158300) (lf 113810124972175) (lf 113810124972175)) (node (lf 171527639466008) (lf 137999044558874) (lf 171527639466008) (lf 171527639466008)) (node (lf 1585320401054597152) (lf 936838887815708708) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309887)) (node (node (lf 2214797335) (lf 1144040757645852700) (lf 2214797335) (lf 2214797335)) (node (lf 98531217821732469624815622) (lf 990906276626694156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 14899970104) (lf 909387) (lf 909387)) (lf 3391859)) (node (node (lf 999886538786652302) (lf 1144016568389681196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535523139655) (lf 720657308400746516) (lf 44535523139655) (lf 44535523139655)) (lf 958515) (lf 1144001175697211422))) (node (node (node (lf 335889) (lf 1135019264605519877) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 9371873833230728282170) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798002144061571222) (lf 999895884634652698) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211535)) (node (node (lf 2214731789) (lf 918829986595848220) (lf 2214731789) (lf 2214731789)) (node (lf 1126002723126591642) (lf 2056412) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 827491) (lf 990895283255083046) (lf 827491) (lf 827491)) (lf 3408207)) (node (node (lf 32437673631771) (lf 1008893184392478750) (lf 32437673631771) (lf 32437673631771)) (node (lf 7047028805) (lf 82472901722126) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 14765490236) (lf 1859755) (lf 1859755)) (lf 3359103)) (node (node (lf 11208532131) (lf 1135032458745249836) (lf 11208532131) (lf 11208532131)) (node (lf 8781650092566125297862) (lf 122055723302932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1728691) (lf 125351036813317))) (node (node (node (lf 1646761) (lf 1026938369496236037) (lf 1646761) (lf 1646761)) (node (lf 3288702993) (lf 8486466156383682871372) (lf 3288702993) (lf 3288702993)) (node (lf 1777817) (lf 999906879751094298) (lf 1777817) (lf 1777817)) (lf 3195163)) (node (node (lf 1204243) (lf 139646432886812) (lf 1204243) (lf 1204243)) (node (lf 34638307647519) (lf 6051207673089068548108) (lf 34638307647519) (lf 34638307647519)) (node (lf 1062977070778040484) (lf 14899527718) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3440987)) (node (node (lf 15944730714125) (lf 9371873817837565493278) (lf 15944730714125) (lf 15944730714125)) (node (lf 647243) (lf 990888684574605326) (lf 647243) (lf 647243)) (node (lf 16980484325) (lf 14765572166) (lf 16980484325) (lf 16980484325)) (lf 102258473926663)) (node (node (lf 127005338427555) (lf 9371783754641110941742) (lf 127005338427555) (lf 127005338427555)) (node (lf 6510223377) (lf 999887088273063958) (lf 6510223377) (lf 6510223377)) (lf 16577781975) (lf 1026916381478387758)))) (node (node (node (node (lf 1204359) (lf 138547525812278) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 963883575726948406) (lf 11879653541) (lf 11879653541)) (node (lf 14832836819) (lf 103364159832086) (lf 14832836819) (lf 14832836819)) (lf 2089087)) (node (node (lf 81000833945388945089052676) (lf 1144052852273938437) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12617810068) (lf 9371972933313251541088) (lf 12617810068) (lf 12617810068)) (node (lf 140202699514015) (lf 10737926176) (lf 140202699514015) (lf 140202699514015)) (lf 3424567)) (node (node (lf 84022336846697872777953286) (lf 1008923970718318620) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11953832472922519257092) (lf 96766418878476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274537) (lf 103358254252088) (lf 7047274537) (lf 7047274537)) (lf 3457387)) (node (node (lf 88521357615255) (lf 123151745204268) (lf 88521357615255) (lf 88521357615255)) (node (lf 121510062301325) (lf 14765113358) (lf 121510062301325) (lf 121510062301325)) (lf 1144045712428351662) (lf 918821194462494750))) (node (node (node (lf 1613957) (lf 1135009369739460666) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 1144039658134208566) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104419557713788998) (lf 14765178902) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3383707)) (node (node (lf 113811198697611) (lf 3624239132) (lf 113811198697611) (lf 113811198697611)) (node (lf 11584834534455804051498) (lf 137999447162912) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025179345) (lf 14765293604) (lf 123710025179345) (lf 123710025179345)) (lf 3260741)) (node (node (lf 3825410069) (lf 927828389891768350) (lf 3825410069) (lf 3825410069)) (node (lf 7896134315035445444742) (lf 14765096972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 120958896029756) (lf 614443) (lf 614443)) (lf 3277173)) (node (node (lf 53328528793629) (lf 1008919572671741996) (lf 53328528793629) (lf 53328528793629)) (node (lf 12322920480632667160590) (lf 91269397528596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 811091) (lf 3624239109))) (node (node (node (lf 1253511) (lf 963883579015348302) (lf 1253511) (lf 1253511)) (node (lf 97318524477583) (lf 9371909862027747311674) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777753) (lf 122056125906970) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 5436088337) (lf 1026916379263352860) (lf 5436088337) (lf 5436088337)) (node (lf 68723570860061) (lf 639588117061419020) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859779) (lf 122056931262502) (lf 1859779) (lf 1859779)) (lf 3244369)) (node (node (lf 85231410240267290920763402) (lf 7527109338470707314718) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13490512069) (lf 999883789201260558) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 122059078811710) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473791)) (node (node (lf 12013854883) (lf 837765192095285294) (lf 12013854883) (lf 12013854883)) (node (lf 8781650092566125265038) (lf 114359142055956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023543) (lf 138546786959365))) (node (node (node (lf 1812045835) (lf 1135024762768031830) (lf 1812045835) (lf 1812045835)) (node (lf 97318457376912) (lf 9371972922318135263308) (lf 97318457376912) (lf 97318457376912)) (node (lf 23220338714) (lf 114359544709146) (lf 23220338714) (lf 23220338714)) (lf 3522845)) (node (node (lf 10134659219) (lf 1008908577555300380) (lf 10134659219) (lf 10134659219)) (node (lf 11732412989545260630046) (lf 5903651734897633214476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731273252903) (lf 103365904662576) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 33537319477269) (lf 9298167906335885885470) (lf 33537319477269) (lf 33537319477269)) (node (lf 13893198019) (lf 122055320600590) (lf 13893198019) (lf 13893198019)) (node (lf 909415) (lf 14765654096) (lf 909415) (lf 909415)) (lf 117656670355484)) (node (node (lf 1035923583082487942) (lf 9371864819434403758126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 123709085573321) (lf 7305658333195195957270) (lf 123709085573321) (lf 123709085573321)) (lf 2015448) (lf 1135002772669693998))))) (node (node (node (node (node (lf 155659) (lf 102263641554998) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 9298167915131978907694) (lf 3825541159) (lf 3825541159)) (node (lf 941365585509941392) (lf 7674638250666331865110) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056379)) (node (node (lf 10403029131) (lf 1035951068658057312) (lf 10403029131) (lf 10403029131)) (node (lf 1466515) (lf 9371972923417646891086) (lf 1466515) (lf 1466515)) (node (lf 16980353229) (lf 14765211674) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 12013756563) (lf 927853678659469340) (lf 12013756563) (lf 12013756563)) (node (lf 12617908384) (lf 84671790792716) (lf 12617908384) (lf 12617908384)) (node (lf 131407277777063) (lf 7969876242132420296752) (lf 131407277777063) (lf 131407277777063)) (lf 3514795)) (node (node (lf 1302559) (lf 9371981904228622581790) (lf 1302559) (lf 1302559)) (node (lf 12248998395249496195084) (lf 972855590743687182) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927759) (lf 15571058792) (lf 7449927759) (lf 7449927759)) (lf 138546786828293))) (node (node (node (lf 1335443) (lf 918836587625283642) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 1008923970718318646) (lf 3959791659) (lf 3959791659)) (node (lf 14832836757) (lf 10066837526) (lf 14832836757) (lf 14832836757)) (lf 1720444884563640382)) (node (node (lf 112159850864772) (lf 86865042718748) (lf 112159850864772) (lf 112159850864772)) (node (lf 34638307581975) (lf 9372081021903331885156) (lf 34638307581975) (lf 34638307581975)) (node (lf 9371954918370892693662) (lf 118757993938976) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326265)) (node (node (lf 711652314142883974) (lf 1035951066443415580) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 125907840344261) (lf 103363488743436) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 507960) (lf 15638241481) (lf 15638241481)) (lf 3408241)) (node (node (lf 122606352326799) (lf 918836583665713196) (lf 122606352326799) (lf 122606352326799)) (node (lf 8707854109071898132676) (lf 5903651739295679725588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657385143260479536) (lf 1026907585519583262))) (node (node (node (lf 1171591) (lf 927853682484691020) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 8486421110491804434490) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441649815) (lf 990879889286758426) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 7600842271574581174406) (lf 123151745122332) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916399648939) (lf 16845865020) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890896033) (lf 8560081975002093977638) (lf 123709890896033) (lf 123709890896033)) (lf 3375437)) (node (node (lf 10268893333) (lf 6862972508620426952734) (lf 10268893333) (lf 10268893333)) (node (lf 1646665) (lf 5903633721598635327502) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 999907981544439868) (lf 1941707) (lf 1941707)) (lf 3375485)) (node (node (lf 10805829777) (lf 1026938369496236076) (lf 10805829777) (lf 10805829777)) (node (lf 114912858267791) (lf 81368021663764) (lf 114912858267791) (lf 114912858267791)) (lf 2023651) (lf 102263641554988))) (node (node (node (lf 1384581) (lf 1135020364117164037) (lf 1384581) (lf 1384581)) (node (lf 8781442908838841073806) (lf 9298185936127558189114) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1549291054346862616) (lf 882790193923866650) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3162391)) (node (node (lf 14026940559) (lf 112155286749212) (lf 14026940559) (lf 14026940559)) (node (lf 2072765) (lf 5903624713299868942348) (lf 2072765) (lf 2072765)) (node (lf 107598382910851810972958756) (lf 990906278371524646) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3178841)) (node (node (lf 102265185853586) (lf 9371783745845017919518) (lf 102265185853586) (lf 102265185853586)) (node (lf 14564270277) (lf 999887087736193038) (lf 14564270277) (lf 14564270277)) (node (lf 892973) (lf 1802302) (lf 892973) (lf 892973)) (lf 2953019397)) (node (node (lf 1026913085091496068) (lf 1135002771930923054) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 53331750412361) (lf 693636810148102166) (lf 53331750412361) (lf 53331750412361)) (lf 7986798647) (lf 837765197128482862)))) (node (node (node (node (lf 548883) (lf 117653515976709) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 963872580610506806) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 936831191234314262) (lf 1728595) (lf 1728595)) (lf 208915598835772)) (node (node (lf 11476787339) (lf 1035953265466703877) (lf 11476787339) (lf 11476787339)) (node (lf 12685041813) (lf 9298167937122211463254) (lf 12685041813) (lf 12685041813)) (node (lf 123710025162911) (lf 96767761055776) (lf 123710025162911) (lf 123710025162911)) (lf 3375405)) (node (node (lf 10182728842672787832836) (lf 1144026463994478620) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4765294659) (lf 87970325725196) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 990906279042613296) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359079)) (node (node (lf 18144022421519) (lf 1026916379263352876) (lf 18144022421519) (lf 18144022421519)) (node (lf 121510062301387) (lf 107761669537806) (lf 121510062301387) (lf 121510062301387)) (lf 7449731119) (lf 139646432673797))) (node (node (node (lf 106501) (lf 1008908580172857402) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 1144031961552699446) (lf 12550791339) (lf 12550791339)) (node (lf 120960776290452) (lf 7674737329858134196246) (lf 120960776290452) (lf 120960776290452)) (lf 140204511707358)) (node (node (lf 81605370651179753903570950) (lf 963857187447488540) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 171527639580696) (lf 16845488142) (lf 171527639580696) (lf 171527639580696)) (node (lf 193520556769360) (lf 7674593222366639472676) (lf 193520556769360) (lf 193520556769360)) (lf 3473723)) (node (node (lf 963857191810515078) (lf 1135032458745249820) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 56630687948871) (lf 122055186432012) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 122059749982264) (lf 893027) (lf 893027)) (lf 3506545)) (node (node (lf 999887088878043286) (lf 1026922976333217836) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8707854107422429315212) (lf 990876590349172756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974965) (lf 1134993976442454046))) (node (node (node (lf 139269) (lf 1008918475643289676) (lf 139269) (lf 139269)) (node (lf 34637904994343) (lf 8265069188806141919290) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804116066455) (lf 747682204297248794) (lf 135804116066455) (lf 135804116066455)) (lf 3260685)) (node (node (lf 2214731791) (lf 139646432804892) (lf 2214731791) (lf 2214731791)) (node (lf 1126003273486450842) (lf 2056254) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1013431976714698912) (lf 120957419585574) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490125)) (node (node (lf 14563877013) (lf 837756396002263070) (lf 14563877013) (lf 14563877013)) (node (lf 7047028807) (lf 7969669057857863204878) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 118759872987196) (lf 1958091) (lf 1958091)) (lf 3473789)) (node (node (lf 1008894837821472912) (lf 1135030259721961516) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 122609439694991) (lf 936830091722735636) (lf 122609439694991) (lf 122609439694991)) (lf 2056371) (lf 113258757996588))) (node (node (node (lf 1646737) (lf 1144027564110495822) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 9372080998813587701818) (lf 1450033) (lf 1450033)) (node (lf 14564384921) (lf 120956614328346) (lf 14564384921) (lf 14564384921)) (lf 3293463)) (node (node (lf 11879587985) (lf 125351036895260) (lf 11879587985) (lf 11879587985)) (node (lf 34638576082975) (lf 7231790286609372577804) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108474179749) (lf 118758396592166) (lf 128108474179749) (lf 128108474179749)) (lf 3342681)) (node (node (lf 18143888236565) (lf 9371864810638310735902) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638143177) (lf 990883187016384526) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 14765555780) (lf 8389501005) (lf 8389501005)) (lf 9060139036)) (node (node (lf 88859811120685952419553286) (lf 8264979110216524578862) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6510223437) (lf 84672461881366) (lf 6510223437) (lf 6510223437)) (lf 2023639) (lf 963865983540641797)))) (node (node (node (node (lf 1335429) (lf 125353251864630) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 927853678659469366) (lf 11342766245) (lf 11342766245)) (node (lf 1728659) (lf 846759197478977558) (lf 1728659) (lf 1728659)) (lf 139105000063164)) (node (node (lf 1155085) (lf 1144039658604183652) (lf 1155085) (lf 1155085)) (node (lf 12617924756) (lf 9371981935014948159574) (lf 12617924756) (lf 12617924756)) (node (lf 140202699579599) (lf 972865486348337184) (lf 140202699579599) (lf 140202699579599)) (lf 3522861)) (node (node (lf 1253525) (lf 1035941170838618140) (lf 1253525) (lf 1253525)) (node (lf 14161600707) (lf 6494001588452941152268) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 14765391920) (lf 1908841) (lf 1908841)) (lf 3506535)) (node (node (lf 34636696870935) (lf 112155286749228) (lf 34636696870935) (lf 34636696870935)) (node (lf 130306155323589) (lf 990910674807488526) (lf 130306155323589) (lf 130306155323589)) (lf 17114718415) (lf 783713205641134110))) (node (node (node (lf 1155205) (lf 1035930177802911802) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 1144037459110920246) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 114359276273686) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 113811198713999) (lf 1134993975837704220) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 16845586458) (lf 1531963) (lf 1531963)) (node (lf 123710025212121) (lf 120957285367844) (lf 123710025212121) (lf 123710025212121)) (lf 3350935)) (node (node (lf 3825410071) (lf 1144052852273938460) (lf 3825410071) (lf 3825410071)) (node (lf 127007486189767) (lf 114358605185036) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 1802296) (lf 909355) (lf 909355)) (lf 3424627)) (node (node (lf 1318945) (lf 963882476215304236) (lf 1318945) (lf 1318945)) (node (lf 44535523106831) (lf 87970862596116) (lf 44535523106831) (lf 44535523106831)) (lf 974947) (lf 1144001175831429150))) (node (node (node (lf 598057) (lf 1135019265209892940) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169894) (lf 8265105217603160948794) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076770979996205891734) (lf 96767358402586) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 3288473613) (lf 927837185984806940) (lf 3288473613) (lf 3288473613)) (node (lf 1548349) (lf 1818723) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 103365233573926) (lf 843875) (lf 843875)) (lf 3440975)) (node (node (lf 2080612379) (lf 1026907583170396190) (lf 2080612379) (lf 2080612379)) (node (lf 5973352521) (lf 693632412101591054) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 14899707964) (lf 2056395) (lf 2056395)) (lf 3383707)) (node (node (lf 11476967587) (lf 1144039658134208556) (lf 11476967587) (lf 11476967587)) (node (lf 8191291231262545068174) (lf 9932619796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1126035161941164210) (lf 125353251864620))) (node (node (node (lf 7379454317793767374980) (lf 1026938371710943318) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 9298122895628379537484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272265) (lf 990900780007997466) (lf 15101272265) (lf 15101272265)) (lf 3375389)) (node (node (lf 1543675923) (lf 918836583665713180) (lf 1543675923) (lf 1543675923)) (node (lf 69823216672815) (lf 675616914080448524) (lf 69823216672815) (lf 69823216672815)) (node (lf 1044961022799544484) (lf 936845484885475376) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473755)) (node (node (lf 33537051025429) (lf 8486466131094915432478) (lf 33537051025429) (lf 33537051025429)) (node (lf 13893214411) (lf 999895883829346318) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 14899789894) (lf 15906676941) (lf 15906676941)) (lf 102263641554972)) (node (node (lf 783718705347707014) (lf 7600977388355065577518) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 101553310987325458780586000) (lf 87970996813846) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577798361) (lf 1035923578652311557)))) (node (node (node (node (lf 1335431) (lf 139646432886789) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 1008919572671742006) (lf 15637749925) (lf 15637749925)) (node (lf 14564352197) (lf 936831191234363414) (lf 14564352197) (lf 14564352197)) (lf 210015244697710)) (node (node (lf 112709673787531) (lf 1144052852743716988) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796951) (lf 9298194964217533874272) (lf 31339772796951) (lf 31339772796951)) (node (lf 1144037465621446862) (lf 990900780410650656) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3178809)) (node (node (lf 84023517438318590189256710) (lf 1026938369496236060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11953940559313576148996) (lf 76969975152652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257893) (lf 120958896013368) (lf 15638257893) (lf 15638257893)) (lf 3506539)) (node (node (lf 88521357615247) (lf 125351036895276) (lf 88521357615247) (lf 88521357615247)) (node (lf 130306155323533) (lf 14899331086) (lf 130306155323533) (lf 130306155323533)) (lf 7449747505) (lf 927828393717252126))) (node (node (node (lf 122887) (lf 1144016568389681157) (lf 122887) (lf 122887)) (node (lf 90671650296583557193433100) (lf 1144052852273938486) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12618104419557713788950) (lf 14899396630) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178761)) (node (node (lf 113811198828687) (lf 102258474057756) (lf 113811198828687) (lf 113811198828687)) (node (lf 11584834534455804051482) (lf 16845635616) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025179297) (lf 14899511332) (lf 123710025179297) (lf 123710025179297)) (lf 3293509)) (node (node (lf 5972893717) (lf 1008893184392396830) (lf 5972893717) (lf 5972893717)) (node (lf 8486430125394151096454) (lf 14899314700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164704931299370) (lf 122058407657532) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3252619)) (node (node (lf 53328528793617) (lf 1026933971449659436) (lf 53328528793617) (lf 53328528793617)) (node (lf 114912858300615) (lf 792714902438805524) (lf 114912858300615) (lf 114912858300615)) (lf 811059) (lf 8925921324))) (node (node (node (lf 1384583) (lf 1008919575289135182) (lf 1384583) (lf 1384583)) (node (lf 131403519221927) (lf 8412724206189379584058) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287348809) (lf 10335223834) (lf 53332287348809) (lf 53332287348809)) (lf 3195157)) (node (node (lf 5436219409) (lf 1035923578652311580) (lf 5436219409) (lf 5436219409)) (node (lf 68723570745373) (lf 990869992742436876) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859747) (lf 11140579366) (lf 1859747) (lf 1859747)) (lf 3408215)) (node (node (lf 102815008776339) (lf 7600896314765679738910) (lf 102815008776339) (lf 102815008776339)) (node (lf 14027399367) (lf 84671925010446) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 122059749982270) (lf 1941613) (lf 1941613)) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 918829986595913774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8781650092016033906830) (lf 122060555845652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523800679) (lf 138547391594540))) (node (node (node (lf 2885787659) (lf 1135024762902249558) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 9372081008709192351820) (lf 1466419) (lf 1466419)) (node (lf 23220273178) (lf 990910675612794906) (lf 23220273178) (lf 23220273178)) (lf 3178785)) (node (node (lf 10403094675) (lf 1026922976333217820) (lf 10403094675) (lf 10403094675)) (node (lf 12685025441) (lf 6936669403027247153164) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563847118798918) (lf 936845484885524528) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375457)) (node (node (lf 33537319477261) (lf 9371954882630858309662) (lf 33537319477261) (lf 33537319477261)) (node (lf 13893197963) (lf 9529917454) (lf 13893197963) (lf 13893197963)) (node (lf 1040495) (lf 14899871824) (lf 1040495) (lf 1040495)) (lf 123154362794012)) (node (node (lf 1035923583015338118) (lf 8265069182209072152622) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573265) (lf 7674593214670058078230) (lf 123709085573265) (lf 123709085573265)) (lf 16510681304) (lf 1144009971319816197))))) (node (node (node (node (node (lf 286731) (lf 112155286749189) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 9371954891426951331886) (lf 7046766631) (lf 7046766631)) (node (lf 1008921229322190992) (lf 999895884366217238) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2072701)) (node (node (lf 11476770955) (lf 1135030260326170720) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 9371981930616901648462) (lf 12550824099) (lf 12550824099)) (node (lf 138553499295948) (lf 14899429402) (lf 138553499295948) (lf 138553499295948)) (lf 3227943)) (node (node (lf 14161240211) (lf 963882476215304220) (lf 14161240211) (lf 14161240211)) (node (lf 1441952) (lf 6936696424625011425292) (lf 1441952) (lf 1441952)) (node (lf 135805324288167) (lf 107763951239216) (lf 135805324288167) (lf 135805324288167)) (lf 3375461)) (node (node (lf 18144022454295) (lf 9372080983420424912926) (lf 18144022454295) (lf 18144022454295)) (node (lf 12249124497688531386380) (lf 120955809021966) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927727) (lf 15571075176) (lf 7449927727) (lf 7449927727)) (lf 138547391594524))) (node (node (node (lf 1597587) (lf 927843786880041018) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 1026938369496236086) (lf 3959808043) (lf 3959808043)) (node (lf 14564237461) (lf 7305793441184017317910) (lf 14564237461) (lf 14564237461)) (lf 1148555360443678942)) (node (node (lf 1171471) (lf 837756396002066460) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 9372081023002843512934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1144036915261587614) (lf 122060555943968) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3359035)) (node (node (lf 7895918115861830975622) (lf 1135030259721961500) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15369609413) (lf 882782497342472204) (lf 15369609413) (lf 15369609413)) (node (lf 15638241449) (lf 936856480001851448) (lf 15638241449) (lf 15638241449)) (lf 3441009)) (node (node (lf 122606218076303) (lf 927843783054671916) (lf 122606218076303) (lf 122606218076303)) (node (lf 8117504253868195217548) (lf 6936669407425293664276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13577299093589848621104) (lf 1035914784640122910))) (node (node (node (lf 1237127) (lf 963882476215304197) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 9298077849736501100602) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 135804250415255) (lf 999887088541499418) (lf 135804250415255) (lf 135804250415255)) (lf 3326217)) (node (node (lf 7600842271574514024582) (lf 125351036813340) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916399648923) (lf 16846127166) (lf 103916399648923) (lf 103916399648923)) (node (lf 1013431976714764496) (lf 96768163708966) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391821)) (node (node (lf 10805780631) (lf 8264925058224903012382) (lf 10805780631) (lf 10805780631)) (node (lf 4899528773) (lf 675618013592076302) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 108864268189756) (lf 1941675) (lf 1941675)) (lf 3391869)) (node (node (lf 15100813471) (lf 1135024762163740716) (lf 15100813471) (lf 15100813471)) (node (lf 131406606508239) (lf 9932570644) (lf 131406606508239) (lf 131406606508239)) (lf 2023635) (lf 112155286667269))) (node (node (node (lf 1646725) (lf 1135020364721520718) (lf 1646725) (lf 1646725)) (node (lf 1071953480082866318) (lf 9371972912422530613306) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15101272279) (lf 891797393312825370) (lf 15101272279) (lf 15101272279)) (lf 3211543)) (node (node (lf 10805715085) (lf 113254932594716) (lf 10805715085) (lf 10805715085)) (node (lf 34638576148527) (lf 6051198665889813790732) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 999913477626265638) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211609)) (node (node (lf 102265185853578) (lf 7600977379558972555294) (lf 102265185853578) (lf 102265185853578)) (node (lf 15638012101) (lf 87970459942926) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 1818686) (lf 8389501029) (lf 8389501029)) (lf 2953019399)) (node (node (lf 1368103) (lf 1144009971319881774) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 7969687076654419230742) (lf 5436465225) (lf 5436465225)) (lf 7986667575) (lf 837765197262700590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656670355510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1008908577555300406) (lf 3825606697) (lf 3825606697)) (node (lf 712787) (lf 120956345843734) (lf 712787) (lf 712787)) (lf 208915598770236)) (node (node (lf 13624270987) (lf 1135032458745249797) (lf 13624270987) (lf 13624270987)) (node (lf 12013838485) (lf 9371954913417183887446) (lf 12013838485) (lf 12013838485)) (node (lf 140202833862863) (lf 87965091430432) (lf 140202833862863) (lf 140202833862863)) (lf 3391789)) (node (node (lf 1243006692703223812) (lf 963883575726948380) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 5033746499) (lf 7231862344203410636812) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 999913478297354288) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408231)) (node (node (lf 34636831121431) (lf 1135002771930857516) (lf 34636831121431) (lf 34636831121431)) (node (lf 114912724082829) (lf 108861181181966) (lf 114912724082829) (lf 114912724082829)) (lf 17114718439) (lf 139646903238684))) (node (node (node (lf 172037) (lf 1026922976333217797) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 1026943867054456886) (lf 11745452171) (lf 11745452171)) (node (lf 118761350267028) (lf 990900779739562006) (lf 118761350267028) (lf 118761350267028)) (lf 1148555360443678942)) (node (node (lf 81605370723245044522893318) (lf 1008893184392282140) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1405154423445192728) (lf 16845537300) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 193520556769312) (lf 990888686051000356) (lf 193520556769312) (lf 193520556769312)) (lf 3506491)) (node (node (lf 1253401) (lf 1144039658134208540) (lf 1253401) (lf 1253401)) (node (lf 98530627489893313900199942) (lf 9395748876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 13959299128) (lf 893003) (lf 893003)) (lf 3539313)) (node (node (lf 999887088878043278) (lf 1035930175722176556) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8707854109071898083468) (lf 84672327663636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958563) (lf 1134993976576671774))) (node (node (node (lf 204805) (lf 1026932874152804428) (lf 204805) (lf 204805)) (node (lf 26941189316623) (lf 8486430117691059191866) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571270) (lf 747682204699901978) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326221)) (node (node (lf 3288473615) (lf 95661135872028) (lf 3288473615) (lf 3288473615)) (node (lf 1126003273486385306) (lf 15235317828) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1013431976446263456) (lf 11140530214) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539277)) (node (node (lf 14563942553) (lf 927828389891850270) (lf 14563942553) (lf 14563942553)) (node (lf 5436416069) (lf 990874390923231246) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 122060556173372) (lf 1958059) (lf 1958059)) (lf 3506557)) (node (node (lf 1335331) (lf 1144037459110920236) (lf 1335331) (lf 1335331)) (node (lf 131406606491847) (lf 972858889278570516) (lf 131406606491847) (lf 131406606491847)) (lf 1859795) (lf 117653515894789))) (node (node (node (lf 1384601) (lf 1008923973201428566) (lf 1384601) (lf 1384601)) (node (lf 3288719405) (lf 7896134317226884448332) (lf 3288719405) (lf 3288719405)) (node (lf 1843417) (lf 122056125956122) (lf 1843417) (lf 1843417)) (lf 3326231)) (node (node (lf 14027071633) (lf 126450682740764) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705583) (lf 990873291277369356) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 122060555993126) (lf 130307497435301) (lf 130307497435301)) (lf 3359067)) (node (node (lf 18143888236557) (lf 7896134291938117009438) (lf 18143888236557) (lf 18143888236557)) (node (lf 5302231115) (lf 999890386271125518) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 114362497499206) (lf 8389500973) (lf 8389500973)) (lf 102258473926661)) (node (node (lf 96218610196643) (lf 8486340039101441851438) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436448785) (lf 720658407912374294) (lf 5436448785) (lf 5436448785)) (lf 17114783975) (lf 963865986695086126)))) (node (node (node (node (lf 1597573) (lf 138546787041285) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 963882476215304246) (lf 11879653543) (lf 11879653543)) (node (lf 14430134467) (lf 990895282181341206) (lf 14430134467) (lf 14430134467)) (lf 139104999932092)) (node (node (lf 24740957921293) (lf 1135033558256893957) (lf 24740957921293) (lf 24740957921293)) (node (lf 11946721428) (lf 9372081014206750490710) (lf 11946721428) (lf 11946721428)) (node (lf 122609976598687) (lf 120957016981536) (lf 122609976598687) (lf 122609976598687)) (lf 3457327)) (node (node (lf 1237015) (lf 1135020364117164060) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 792710504392294412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047274597) (lf 14899609648) (lf 7047274597) (lf 7047274597)) (lf 3359083)) (node (node (lf 34636696870927) (lf 113254932594732) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912724033677) (lf 118756785979406) (lf 114912724033677) (lf 114912724033677)) (lf 17114718383) (lf 86870478733342))) (node (node (node (lf 1220741) (lf 1135009369000722437) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 1035953265466703926) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 118757322850326) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 96217938911371) (lf 1144001175226662940) (lf 96217938911371) (lf 96217938911371)) (node (lf 34638710399003) (lf 1130494776672829472) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025212113) (lf 122056796995620) (lf 123710025212113) (lf 123710025212113)) (lf 3547567)) (node (node (lf 5972893719) (lf 86865042833438) (lf 5972893719) (lf 5972893719)) (node (lf 127008023044291) (lf 118756651761676) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 1818680) (lf 811083) (lf 811083)) (lf 3506547)) (node (node (lf 18144022470681) (lf 1026932871938015276) (lf 18144022470681) (lf 18144022470681)) (node (lf 12322920481182758551622) (lf 747678905762365460) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 974931) (lf 95660598984709))) (node (node (node (lf 79791760605869320014184452) (lf 1144026463994478597) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510375) (lf 8486466146488078221370) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061472918) (lf 84666556547098) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260687)) (node (node (lf 5435957261) (lf 963865983540641820) (lf 5435957261) (lf 5435957261)) (node (lf 33539064438813) (lf 2056414) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876195) (lf 936839987327385638) (lf 1876195) (lf 1876195)) (lf 3457359)) (node (node (lf 3959660571) (lf 1134993975837900830) (lf 3959660571) (lf 3959660571)) (node (lf 7047094345) (lf 7969687072256372719630) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 127555966140476) (lf 2056363) (lf 2056363)) (lf 3408255)) (node (node (lf 12013838499) (lf 1144040757645852716) (lf 12013838499) (lf 12013838499)) (node (lf 8781587041621250719886) (lf 990899680093700116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389566565) (lf 126450682658821))) (node (node (node (lf 1138699) (lf 1035945568885194757) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 9371909871923351961676) (lf 11879702697) (lf 11879702697)) (node (lf 15101272217) (lf 999907979262738458) (lf 15101272217) (lf 15101272217)) (lf 3473693)) (node (node (lf 1812111379) (lf 927843783054671900) (lf 1812111379) (lf 1812111379)) (node (lf 69823216672799) (lf 999881590043754508) (lf 69823216672799) (lf 69823216672799)) (node (lf 1062975421309026468) (lf 120958090674224) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490139)) (node (node (lf 33537051025421) (lf 9298122870339612098590) (lf 33537051025421) (lf 33537051025421)) (node (lf 13758980291) (lf 96766553096206) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 118761215164496) (lf 16980484301) (lf 16980484301)) (lf 112159112134684)) (node (node (lf 8486285992611741450374) (lf 7896125293534955274286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 123709085573325) (lf 7674584207470803320854) (lf 123709085573325) (lf 123709085573325)) (lf 16510681304) (lf 1135002771930857477)))) (node (node (node (node (lf 1204363) (lf 139646903238710) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 1026933971449659446) (lf 15637815465) (lf 15637815465)) (node (lf 14564352149) (lf 972859988790198294) (lf 14564352149) (lf 14564352149)) (lf 1720444884563640382)) (node (node (lf 79174300680324) (lf 1144052852877934716) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638441930791) (lf 9371981940512506298464) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008928926440472734) (lf 108862389141536) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211577)) (node (node (lf 84023517546404981246148614) (lf 1135024762163740700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13758931139) (lf 9395699724) (lf 13758931139) (lf 13758931139)) (node (lf 128108608659657) (lf 12616958008) (lf 128108608659657) (lf 128108608659657)) (lf 3539307)) (node (node (lf 122606352326811) (lf 126450682740780) (lf 122606352326811) (lf 122606352326811)) (node (lf 130306960629957) (lf 675621312126959636) (lf 130306960629957) (lf 130306960629957)) (lf 7315726417) (lf 963857190736281630))) (node (node (node (lf 188423) (lf 1144016568860000314) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 7600977394952135344186) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12618104419007622332438) (lf 6936696432321592819738) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211529)) (node (node (lf 6420178585566483398790) (lf 112155286667292) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11584834534455803985946) (lf 15235072038) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123710025113761) (lf 7674638259462424887334) (lf 123710025113761) (lf 123710025113761)) (lf 3342661)) (node (node (lf 3825475609) (lf 1026907583170314270) (lf 3825475609) (lf 3825475609)) (node (lf 8486466154191170060422) (lf 127552744914956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 1044938474622795836) (lf 1958125) (lf 1958125)) (lf 3449251)) (node (node (lf 10625473221738958618640) (lf 1135020364117164076) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 122609573945547) (lf 7674638249566820237332) (lf 122609573945547) (lf 122609573945547)) (lf 679987) (lf 9060139052))) (node (node (node (lf 1646727) (lf 1026933971449659397) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 8486511182484352008250) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332287348761) (lf 846761396502233114) (lf 53332287348761) (lf 53332287348761)) (lf 3227925)) (node (node (lf 9731956877) (lf 1135002771930857500) (lf 9731956877) (lf 9731956877)) (node (lf 1548475) (lf 999877191997177868) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 7674728331454972461094) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 102815008776331) (lf 8264979101420431556638) (lf 102815008776331) (lf 102815008776331)) (node (lf 14564270279) (lf 720654009865863182) (lf 14564270279) (lf 14564270279)) (node (lf 893029) (lf 122060286918718) (lf 893029) (lf 893029)) (lf 3539327)) (node (node (lf 1351717) (lf 927837185984872494) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 14765162516) (lf 1712209) (lf 1712209)) (lf 8523800663) (lf 139646432804869))) (node (node (node (lf 5033271307) (lf 1144031961552699397) (lf 5033271307) (lf 5033271307)) (node (lf 3959873587) (lf 9298122896727891165262) (lf 3959873587) (lf 3959873587)) (node (lf 190221015138330) (lf 999917874867535898) (lf 190221015138330) (lf 190221015138330)) (lf 3211553)) (node (node (lf 10403111059) (lf 1035930175722176540) (lf 10403111059) (lf 10403111059)) (node (lf 12617908384) (lf 693631312589963276) (lf 12617908384) (lf 12617908384)) (node (lf 108203214782563847118798886) (lf 120958090723376) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408225)) (node (node (lf 33537050976269) (lf 9298185920734395400222) (lf 33537050976269) (lf 33537050976269)) (node (lf 1679437) (lf 990895281644470286) (lf 1679437) (lf 1679437)) (node (lf 909391) (lf 14765719640) (lf 909391) (lf 909391)) (lf 125353251864604)) (node (node (lf 1384489) (lf 8265105211006091182126) (lf 1384489) (lf 1384489)) (node (lf 123709085556937) (lf 990883187553255446) (lf 123709085556937) (lf 123709085556937)) (lf 1900760) (lf 1144009971790233646))))))
set_option maxRecDepth 524288 in
private def p22996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c02762cbdd02f22ce25f8cc4517e2064c5b14ec38032006c0b14ec188e217da75fc32d1ae13ae617782e7103d3a6e3de87b905ce1f0a737c4d50b0e179475c47d98fb21ef43dc87c309aa161c2f281e9044e3a6a3a3ce6f0e8d3af60e383069d7708943534eb983d213fa75bc13b1bcd322e01b803b19153ad62eb85670c151a463958690991711bc2194c4d806e00e46d94bb7989a2edc0b68c8a9bdb2ed45868173189130fe207847a8ea7182c6f687528daf1cac36b4b0795fa2c1c0b98c3e95fb05b40bc8afc8d4f0aec308c6110d4d3ace01b8039052d36e673a82eb1b713ac611382e705753a6e27f8e9b05751cfe34b86ac8ddf0dc420784790dde1d5437e84ac8e231c4439f86d49d5f11a4227470b8e561c2a756c46f085d3aae2c184fc8c831cf432080568e131c2439f874a9d531b94332c7410cc93a9e38986f48e671d2439985c09d4b0704340c6810cd13a8e373865d8e861972750c0f50239377e0a481248c93377c3244e9f867e0f7274ec2f513e13a465098e9114791a6e39f869a8e6b1cfc39a85c08dd31cf4374467d8cfa19463a086508d031cf434046258bba160c1eb832b0c4a388427e4e9b8e261ab274cc2e714791b862f1843b0dc213f274bc7430c913a560a780ed00e93a4e1758e9185de2792747c4730bf53a36232864380ae190c3754e8b808a09aa744c0e500e9114e23484528def177c207847b0dee1c14357875d057e059e29a862482cb059c00f81649d0f06ec2584e85862a0c442154dc58c0637126d6c27f02b236b423d86b18d621adc37c4e838c0617bc2c786289d030bac7214e7f896236d66da86ee9cd7179c7354e7d8a8e150c29f8e559caa18a236fc73f0dbd1b6638286d89b2b15f42ef8d949cf7055c6e14e798d6e1ac2389c72b0e2539de249862c9ceb0bac6fa47538ea61a9c30f85b98b720aea739cdbd0e8939c60ac847c9cdf1d2437f46d18e8a1d543684df989aa37e2736c5dd0b061872735c119055139a619684fc9c3f1c0c70f4e678a2e1692732c1a70116058a731c36700e939861b98e5f881e11e2338c7410ce1397634187198c86015a369c7190e921b4a351c6fb0d45396e207843c9cb315f47184e578c76187272ac5c90595394e2be861c8e371c6c29e46278be2189a378c32d1ae918de31b87468c771d4c3ab863b0c6e1d143788df79bee3946297860e9c1b0dc42b68e0c9c9f181411682ce9c9b08b42ad4e4b817a0f62724c327074938c63818e1f0dde187431d85ad1c61391e3aa86ee9c3f11f423d85331c3d391603680710399390e2f086208e071d4c3ab863b0c6e1d143788e428c7318e43814de580ae37941594e4388fa11ec2978e418b62182270cc0ff025938262be8e1888af15bc70444138826105401542d38c0a0b4a228c4570b8e114271fc58b0bc20bd430f4e3d86fa0dec0154e3b8bba160c30f450189aa140271cc4d90b220ce42f985129c6f086410a84f29b2b365430e47178c761c5c29e4e358a7a1d143aa87169c6718e437b4e318e8a1822717c56d1c5b38ac3048daf8e8a18ec37787531b5d38ae1b985890b5a16c430e8e29880e11e2713c7490de1383e2b0857d1c1e1872712c37906ee00aa203c4070de1388e01381629c4337f43ac4e1f8b6e187270ec4db09ba00aa70dc5df0c391b2e39586ca9c33178430e4e178b4a38563a387490e49384e6c687229c23175c3044e0f86e238363ab86370de21d4c31d87450c1216c423c4e0b8afa187a704c60f1c0f1d1431d87530c3938165ea8179165d380e05e8e01845a099a6ffcded0ea537f639f87109bf7088c13782549b27364c29e4df9865a1402370c7130e561b826fbc4790b6218326fac27f0575092e298853b0b52092c1dc4df3844e09fc1614df188f20e1c37787550d8937be3778ded8eaa1d1234bc72b0d2d37ae0fa859303f137a602481f50b26373a6f3c2b100ae379635086438e42190a6f1c31106791416024850504ba07da6f0c65d1bbf1d0c33f4ddd81a606fa6edc2810595376628483611ba9362e0e981e487970f2c6c54dd5809237526ebc20f055537560fc8029067d374e1ae83c108113746025836100e9027e01a809e9b9b01246e64dcf842a01240e981f89b9b07e400a80749b97012410b81fa9b93180c2f48dc48c2318ec3a286109b8f1a9c357863b0c721d1437b847b08fa16c429786109b8b165c3144dc3858216fc23f46158c0215cc30a47318bc20bdc31246ab86d601d2296c52d0c221d1431d86a70e620aec29c85c08a5b14b429885c105761cd439f86aa9b8311bc2654dbf8b320f726dec7550d4d36ee13f85e1058636e66d2861e9b6f36ac2564db58eaa1bf2203c6370ead1006200806d080d1aa635486af0c6e18e43ab86f70c3a14cc23e4db385020a62278c4d709e136c6334873d0ca936be2c483730c3a16dc23c4dad82b20b0a6d5cd8d0df9185e30086169b53135c19384f69b4f188431185ad0a56182a6d0cda10c761d1430685ad0b66188415e8da58eae368e3a486a89b431a9c3a982bd0b7218826cfc6010c2936761f084ac9b371bbc378863b0c6e1d143ab86091b3314ac30e4d9782b2089c6cb847a8c3315dc30084850c31365e2df82c29b2b14f43ab8d938e921c62316c6030c59364613f82c09b1f056415f4d8d8eaa1d4a6c5c313068536261b7832d076d) (ReplayFast.packedGroup 6 0x3e8e16682cf0b92153c3144fa18c9a19827cfc22d05a53e761b883889f331c647cc4f9b9d52118a7ccc6eb08c53e5e2b6860e9f2b03fc0934f938a6611e26c7c2271b1d3e462c885f3067214327c7c2f71c8539f61708e7d1b3d3e361728d9e9f1705641604f898822175238ac5e90e293b661408ed91bb53e1e16385d49f0b101c23e4e6b83d239aa7c1c6091bfe18827aec2db02ae3d727c0c46b1d953dfe29b84789efb15bc3044f7b8be218aa7bcc5e90c553dde2f585128def0bac16d81570ded3dd62f585fa9ee70b7c1814f718bd217ea787c56d1e1d3dbe2a78f429edb17840ab82eb1ecd3dae0a281249ed338847374f678e0618827b2c5150a1d3d8e1168f428a73056413f85389ec30b6c6e3860d1b221d1429d8e4708f93d7e2dd86fa9cbb39740df45c183d2337229cc73908f614e42e04f5d9b8e0af27adc14902553d6607383a89eaf0dd424f4f5580d601bc0e6472b8b2e08b43954f5382a60af27a8c14702493d3e2cc855a9e9b0a042ea4e118ace38427a5c2c702c93d261188f478466104a7a2c087013d3d0e16f8dda9e83147472a4f3f8a3a17da79ec5ef0b1e18ba6cdcd9b08f214bc2998e079c0e182279dcd8d08f214cc30e4f398a2a17da79bce3308f53cd66ff860a9e67164c2864f318bd614742fc4f2f86220cea796c18708793cae72384789e5310442154f27830e3092792c21903e93c8e3a786089e43076c0fa405786361ad402b4c9f994a327c21b8bf4864b15d419284f08e671ccc3ab45c19c66170278fc08b017d3c7623885fa9e373c5424f471588de17da371c373081e1c3c38a8e270db21b8c23f83bb032610fa78cc26704d208ac0fc46998d3218fa78bc22d05953c562ca8ede9e27022c0634f11995630f40c78d669e1f37bc3054f0d8ade182a785c327085536d60dd81551b693c26318865288db17b423685fa9c930fdc1ba857509023922783c5751c913c1604580c09e0711bc2ff4f0184f209dc03a4eff88b617fa77ec5970c5936d623d8db5095d3bee2b686089cab15d472a472187c21c82779c2271de53be617086149def15b47748ef59bde1822779c2db0c1639cc15f4ef181ca0312777c6d70de9189e2ca86268c2715dc24286129ddb03bc0e64eeb831212c2774c40f1dc30dc423c4ed58dae0ee2755cc87030e30f2750cb67031e2d4a74fc1b5060d3a6e1078de69cf7087c2944e6986e611e272ac32709e137ee11382c29be706346554dbb8bd236b62ca862e8dab1b5436f843a9b2f038c06243d58a9a0f526c9c311067d36266c9870e95fb165431447d9827e379a3aac4a11acd1d2674d87d884971634125474385da365a3a0c2251dc11cf600c8e9e8dc31354370473b86e239ea39cc2e91b591cde2f18e688e57180c72a472985d636ea390c5851b110e361c68ed4877b13541de471f82f62bf238ec03f1d411c6e26a8eaa8e1b16046fd470585ce37ca270c4d309c113f626a84fc863700cc18d431d80660c7204dc02d0135047e01f811e823b00fc08e4121807e048208dc03f0235043e017810e815700f405540ad807a02b2057c03d015d07ae02081ea822300bc08841ed808207b2086c02f02190cc602183308667010c199432f80860cba27fc4d509fd1a3e3a4868e8d8f1d2436346c18eaa1c32007c721001d1aee39086ba8d131c84344464d8e42193232bc7210cad1ae639086c08d6f1cf435c46878e7a1a1a334c73d0cd1197e39e865e8d2b1adc34a467b8d6e19ea371c7050dc51b3638286cc8cf31c1433c46fb8e561c6a35fc72b0e511ad635a86be8ddb1ad437646c38d6a1b0a359c6fb0d651a6637d86988d171bec34546478e86191a318c7430c6119ce3a186728d0b1d0434245d98e761762323c7390bb1170639b85c08a7b1c7c29e46458e3a14f202bc64700ad18fe32280568c7b18fc02b46338c7a015a007c633001d18d631a800e8c6318c400744e389a6138a272c4d309c9139e26984e68627012c189408f808a023a6efc0471bbd189e30186268a0b085c2824de9842a37a26f5c0491bd53b9e074809e9c6f135c71b4de38096378a701c5991c0538660238e189dcb162470d4ddb8c0a376a1e5c04b0795362e10a8d8a9bb308646ec4ee3810a027a0fac04903e907de02481f683f301240fc41fd809207f219fc04b067d0d0e0258342867b012c19e433b80960cea1a0c04b068118ae301862a8c53180c314462f8c0618ba0fdc04903f5079601c81e4814700d405141dd89ba077218bc4db062d030e02280c2818f0114063451389b2144a093c047024d04a60238128825b011c096412b808e04aa062c045018902fe02280be8183011406040a1806a0282052c03501490496023812489e7135c27944f589ae13d2288c4d90a21143e26c850e8a1b1364286432980760ca2165c60505950b3630282cc859f181416742d18c0a0b4227bc4d709ed184e30086129dbb150c29f8edc9dc30b6477046d38da614f2770c1591b8e363a589c239046a2c4a76fc6031dbb17a43144edb867e136c18a85d49db3154c11982310baa105e20b841900553b5e6498d4b0956353276ac3bf096e100a1dec58309fd0c4e1de83130679023e04780c09da7012c2284ed186de0f841dc4ecf9716093c66e4ecd98aa05bc58d4ecb8bda17ea764c5ed08d217ea74fc02306fa3a7a763c16d02f2)) (q (ReplayFast.packedGroup 6 0x423285fc197210542f60d181cca1770d741e2833aa1730f440d28fc2a16f0e5c05046838e321a0c0e050b386da42ca85acdb1023542ce0a7907aa16313e40fc50af803e027a856c44d08c142ae28481f8a15305cc84e50a786c20cfa852c0e70141428e6f081bea143039c04f509f81ae0e0404d509d80f6026a752c133030e3a9408e509b826a084c84cc11b212f0ac4838c6a30cd9418e098907120c53e560cd8f94a12b01e406580aca1270d7c19d509181fe04a23dac21d1ba11ece3da87b300e9423e009801b00e90046008801900e9423601f81871cb9422e2f685eb067d4226021830d00ad3fb609c8fec810f021c044855aa10f13b4194508584a602aa841c3b5015942060c9824f015541fe0c98fbea0bb00bc82e507d805e04f41aa905ca0f700d407380748c4f1254313425984b2097c2ad5061886e0472123c20520c108f611e8531048d41e625c81cca0ef1a8c1554ea3806204dc01f83591f490f360868ea308c1023e1e6808ea0eb0f447825073882211a421750719f5a0432837c08d04b2030a836c1c11bc20432835c35b07a23cba355c0f10d5541a612d81f70042030a833c03306a21c62571c08101551c7e38f8ae302e22ba2156c13f05593bfe77f8922a0cb04c4831c0f50235418614f82aaa0bf1afc37a505d8e321984086505b834a09aa82cc0e501060e6c05050578032016405050558106030a822c35f2089414e3658386a0a319e43574ea9823a3aa4230504f81961c62826c6490381412e00f80a0a09314ec23f504782ae30fa822c4d909b6110419f504386c603ac1cb840a9fd3368c15e4eff8a2e249234cc0eb1fd109d634c82749bab1be473c82bc955b0dcc23e4aab86d603c420441db807e076c5a946438c861182285c53f0a8e099a224c4630d721baa0edc04300822e3c5b881db0a12142c2fc41db80822dc40218b8f155a2aac77f81f9004a076c2248dd502513f4e0a48fd29dff010c5c7807300de3bfc5cb8445067e009c0944eff80822dc410c8efe889b1aec3754449889211342ea4dd580e201bc6ea504181f640fe0a28128a07b142428585f6a0770a1c11882ca9e4b144c792850c89e313dc10e84f093eb0fb41f489f49eb303bc7ac503981c23c7a81bc047008a06ca81ac467099d40ce21783a108593c3e1718d9e9b37177c2078d9a9cfb3c3c7744e079e6a187257ec40f20111cde26a87368aef39f4206857711c21b8457e88d51c0e1584804c6091bde39a257ece7d0b8e15dc57e88e09cfb15dc47085e90c5239f446b840f0aee238437085490b2a163c46a88dd09aa178c804827d0e6a1bcc73450098bd218142ea4e7d8aee23843708e7d0916125424c88d911aa228c7038eeb87d20dcc2bf85610c121d343a2874f0dae391c31c83b91dd611f273ec5771ef62382703ce7d11bd234e2008d7c889f0ce42f9844e8aef15dc46c902711be15842be902711be1b8446785e11c0d15de804857d0c3a1d6c3ab875d0d7e18dc31c88b911be0b846cf86150aba15dc46d88d307da12b42d1845b0a2a145c2fb85eb11b940c63a2902f9b1a39b2816c61f0a6a0aea815c7170d1940a62478dbaa04f120c813501f865a3b943ad86d7076d3b767348e330e9e183a370cedd11be175c46d901f11c217a42d885fb0bf23b2422d85150a3a235c46e857b0dc20cb457e88d49dbb407c4708edd1f19409e1728616a03f407c2d685b11dc24096719875d1ca5408e1b88382a04315f42b183ed0b45407e469901f0eae408446f85d711b63d0473688dca043184c469501f91a618dc45c861311bd3fde28a8e549b2b0dc46ca4f478ba63fdc7a382d0a03b0c7c18b501b8b920a4a80cc5610c1d405e16a860ea02b0a44219501389da10ba808cefb0b5a383a397c6950e5d403e2ba83a5075a13c407585270a4a01d2806c2db0c1d22e680688b889c3145c270500d8ac2183c16a82810ac215f4166900b82a238c2804c5e1119d401e2b086089c27384c30e48b98ac2183c45c82db05ba262a45cc8d105b222e276cc6051db1401670985a2a00717d42ea50018252040e08181010ba91b0e04180df013d196636186589fff00940d08f509ffb03840128021033a05847b180be9ff703d40874f778a7e15341d443af9eee14a21d3c3af0a8a0e9a7fcc3a30722156a7fbc28704620b427fac02d01ae18ca1cac4e9072a0ca27f9c025004205a27f8c36b08153fbe0bc810c9fdb03dc0b6810c8cdf1b0c33743db861a0c6a1eac3d507b51ad62558d808c9f0c6c35a864e9fd703c42054fe98736102a7f3c11b001607aa7f2c36106810eae29f854d0755361e2d08d869fc701cc03584089fc304647d88c369fbf0e3c1ce855a9fbb082c018803f026a1c627edc5eb0ba9197e32f86549fb304142ea4fd781ea04327eac21503e93f4e22281289fa303dc0b9810c9f9f0f04225833a9f9b02140504fcb8122058a7e4c079015a026c74b86529f8f04347d6811c9f8b17c43144fc38106037c0604fc18c3e36966d282ba9cc700ec73147098e1213827dfc081015934161aa834f1a093ef62ee8e3b1c421c6a6c9c35b1b2536ae6d584b09f770b747dcc56f0c1d3ede302828105a2154c2ea4fb59bfe183a7d9c0e701493ec60a3812a9f5f03840624fad8cba199a7d5c08502c53ea606f80a49f4f162c30f4b5f83262d7a7d2c20d0e31) (q (ReplayFast.packedGroup 6 0x474e1b985891c5147463a28d8d1ca5473e7be89aea39b18dc30751cb8756108c7bb44538822114a7f3c3d307ae02f425046878cd21a1c7f351c980f202aa092c12b024a17b408151c785120b4a8e2c661021d470e136823c9b13362473751198146446411982d09e9f08b47a7501582a23e7a6f0cda9064e4052088cde10221470607a905ca21b084c88650bf810242fa840c0cf210114062ee85009d8b374403a804507a9329e7628ca6a37f0da420151bd9b463ac2286c5ef0a1946ee10e829a8cfb036433e505387be414a8adc2e9058515ce2b9915aa37302f46df51b78dfe12b28dace731d613d4e13f82e91ea546ce2bf83e90b451b4e1b786d2a2c317c48b04eb184fe3ac27e3c0f51f8d0ca618883289eff368c7138f7ea3630fa42d451af87da158c2d451ad8afa168a754c1371d510fae1f583b6a20308942b286fa8d5309fc0ab86a9220146ae06c8e5ca2030b0c29a853b220146a618c8430a34f0dcc88151a5838e446a8d1ce790ebe1abc719840f0c3e14cc23f51a188ce132a8cfc55904c94676233844ea337055c8975197844a465a29bc1570a6d46662c4861ea32f15f46dc519582ee2c32867c58b219d464e05b81ae8643105c712832100554646111826f2269463e0aa8c84a31b088c1378240a3170404096518980d209ea8c3c047008a06aa8c2c2f51f4d460e1128db8a30300940b0517f892e02f42cc8f91067236fc6ee83d506ea099c1b58feaa2fb098410c8f18a093055c7bfd04905853c3e3a587450e6a391c7bf42e385c6376c2a38f0e8c5b165424d862ca2f7162c8bccc3f080f101c70d51778afa386a89bc2d7044a159489b5051a0a2060a8bac26f0b4945ce05e85991c9645c62ac8266a2a70dcc8a9516f8c5218ac2ca849e866f02f40d84321866e0c8418b516d8b121872280c5830a01363e0ac8dc71b1d45ae2af86fa816302c41305069842e41a28b4c0e10181363e1768d8ea2cf0a2c2ea4299807200dc14c40fb828a03ea792c3390be616447925165817a09828b1c1e90a0139361ef8e4a994b329461b818719011c5e26a83730e2d165e30185971c99458624c862aa2bf0dd41d44a5d9c2229726d6c49b1b592bee0bf8afa8a1b163c286462f8be2165c317515d8d7e1c02317c4990c5d456e01d803909ed456626a858506e61bea89bd137058144b6248912ca2af061c826512d87ee44b28aac5eb0a1913ce2ba84f2a2a7163437d515183be08fa8a7c0490096144a8a6c1eb0d1219aa8a5c1e90e1919f61f780d30b5214cc1c341c18cfa0702826c07b01a605bc826513b89aa44ea825c069209518d63458634a2930f8c1c151479bfa39ba8a2c4d50b0a1bea38bc5850e2d44fe2bf913ea28716641e95141820e05a2359c6b30cd944fe1f185a2a27b19e4349453788fe14dc39a513b8bc61cd27b2c6970d7e09542d281e71ec944e62c785ef0a1d1b8e19686e30e6d44de2de86faa26b02642b88242a2670dcc23f51319306255c0f48948a25f0dc423f512d86ea392a895c0e9014944a629f854d0749449e2c085a4a24b1474891c5eb0a1d388e0118e22866f012c19b802aa243145c553511f808e01140d8511d8aca090a88dc491017a06ba725c5991c9514f61b8853d0df639e437a873a9c53386c2078e28a233021405144e38e161afc27182350b49049e1168dda81f703ec09351178256051414a511582aa387a889c021004a058a815c26f044640ac12151118d2a1d4279acf350c3d443e28b8e6e9fc306147f04fdb89b23f6a312c4d50c4942b61a890aca0db04e48365089868e422276dc04b1db537c61b88df09b7317846dc50fd869643f2886c143056143ce1ac90f2a16b064c85a4ea581f23a9285fc0d1217d420604090809ed703ec7b5501f8b12407a873c27f21cd430e06890c2a10703448415061826e4182885c19f20f141a607190689fdf04e47f74fc981963f221edc34b07b5442609b8ffa872b0dac1ca43c386c20f0a843c367210d42ae10c90aaa0eb069c83a47378b0a1cda7e7c35d1f9d441e10d81e4877b17741de471d82621c7238dc5dd0e3523462bb88d0a0df038c83741db807a076a82ac0df20a93cbe1ad8f2e86270d741894de983a637a26f1c35b1bc5362e01c8d8aa20b166405e826aa1cf089417582ba879b0a14873413d827a0f32881c15708f91ac635882c0a20311f487fc4070c3d3f0629585311f8143f609b830d086e0c74226c44d08c543ee07580a4a1f30d741e08340a1ef00fc09b86409e0b03941e481a71e0943d62cc83d6a1e7084c878c1430c8143be0748ee29e3f038c78f4ddd8a9e15641ee46498c923772876c0eb07363f32355c21f0d5543ae10f827aa1d303bc20543c38a060f0c19e50b781d642da873c28300554396220849ea1c700a40f24fd583a63f52870c3c921bf039420150238ada408a856d0ad06353d363028f4c87070dbc1c14e159c2a16a286ec5c70bf542d683f80f9216909a6002811a84c309a42a78260a1b70a0416f8294a1b30b6447d50d78e9a1c2c27344e18abe138286ac0e11e09434e21b8d46a1a3039c77150cf844e1ca2866c09f074d432e2e385f6a0c703d48314fd782623f5a7ecc44b024d041e0838fd89b5315d46d450c983a207aa863c033069e1c62826d04d013543161af8074a187020484150c182de00b406d908d8266) (ReplayFast.packedGroup 6 0x4d415181eb05621a2435051f181d63a261cd80a495b3136426d91f0958703840e64ac18082081c31e41eb840a0a8c0f54abf808a012413544dd95862b04565829f09b2137455f920b15b215242a992071d12098a560ce8909b213748fe81fd1582279a8fec5c50a92154c13192070bf13a262e284d709b23a242fc4e8ba3fa01242a485531d1647f62e891fca41f240c0aa8964a41b05640ab88b6a4171714904c5150bf1481e26c84dd240b08640fc4abf83fa2afa901d1b711992b0655f8ac11595480628b8a9aa1af159c2eb90d71c2147fe21b8642a3fb3e7c70ec15d02be3872560c24d158147de8db89d9119a0b6c4d951b7a36e29b416e8902a36f0b6416b8934a29f03a48a0c011013d448610c81f6a05f17142fd4aa5a2422a9280fc57b0afe2a1a7f7c4d709b23e4e036806b0a513b660028fee9d1317ec1b68e7a9b6b0db42944d9d86d2102264ec2991db118ae245862a9733034c09c8179037d20ce1b48e888e4315847164701833e360a37ecca91afe12ac6bd45ef88d217da21cc7210e221cda0b5c701008a012c0b58439105a17bc37e8511104d20966bc8b99076a35c2380c439105a13040b58d828dfb0fdc1ea45ef904a10e4416816b00b2012c022805f0bde209c1ea84c11b0517be1d883e3080a35f2288cd7d1aea0ed45ce443982d6116c288882b0bde20940258047187a35d421c8ee11c8e1bf4380451188b605ac288883b0c02006402280470bda47dc20685cf22821dd46da81b30f311c060258045095a36741ef83d5104d1bbe2ca837507b9144628888250bdf05ac025804508b6327441383d506ea0f7c1ee84ad0b2a164437e902f108114460b5804b008a116c2f783d5104e0f8428845ef88b60f7c288c5ef236d05ae22d816b105a407c41386ef1076144441285ef0dfe0fb425645ef9c4e18dc77085b11df51446025804506ea15842f783d707be12b438086ff0d7e389c31b86090b623e4c28845ef8ac215e42ca85911082092c7188e6d0eae1d7431b86390c1e12bc0b887748a23012c024804507ae0f7c2d185151caa14442f78832a05f40bc12546ef82d620b422d84691056184c41283ed0ddd407e0b5882d193b116c234882b07d23272650c36f203d327625686ff185f389c73045ef8a2e092a249c58f0bde453a0b5c4bd096a116c0b58827091220ac20791fd049616442f5914e82d705ac3cc8493091a21048e9882a96c70dcc714416b897612d461784bd0096006c00c804508b6061464e8b63030e05ac5ac4c9d831a32741da8ca0985f012c0228047185e30c41da8b4ea3fb178c00d8019008a011c248848f0f3205ac4208bf10b0647f430f8a450eb21b7c79651fd831e062c5f451fb9c9647c48dc47b580721ed28fcc027067547de023804b08b147d621b8c3ca18b012c8624a5f8502297a753c3731cbe3a9c6fc51a386ea0fdc1eb42558b0e09523a9c58b0ea53bbe1b98e611dde0eea7bfc1891711059e20791a31efe0b0c3ab8166a267103c89951f39c7638841de51f186ba0cfa8b5c26d04c137e62f18df89c6b0df405c83dc9b4b134c8b5461189a6159c71a8eb48b7b1d1430745b58c220b02296c5bb0b5e16d42de852c8c4339e43a8860e8717089c3104385871614bc1c2475f8ea21d7c6d347538ea647c42d98da4a3e3187c2d68752a3df0b6487351ed8ac2182a816c5e1205947ae16c856f044a1abc3a7815723d3182c2d982c08e7f16cc305425585ce3ac40f4873f04a9479e7ea8292a3cb08740f251e3822604228f0c28704620b4a647cb1d02de323a8efcc1b031a2e0a6fcc5851bf147760d6808b03613e2e7c889509da305647c586d38b7e11ea2b4c4d30ad21b4c76851db85b6182a384c5670e1238425cac087013d2d8e5b184bd172943560ce90d4a3b30cac28651cf943644b450b4f3b9c8e3cea8c7c2d71341454e4b18f631291188e0ab8e1e8c430bb415f45b98c46188429a85b8a1ff089c8a943ef87de0e2c06a85a8a00b145c38d4ef589a60b64880874d1d6929ae2be862294d3145c39b46e38bc61b8a3a1ce471b7a1d0a52fc2df0599295e09a8de6948b43fc61f49af892618aa4b0c46f0bf50f4e1e988ff86be0cfa381c57d200a394a2dbc56d0b6e16b477a8ee084971c0c522918f14be092c4b088ff02ca26bc0dd8155013231247d98b048e07092c4b088ff02aa184c534870314ae29ac70f8e330e9e473c8a8c5ad1ca5295e8c78a5f049625847b88ec908b6295c2078db49e4736a434891508a571c0c70f8f670c4638cc2d6852b1e45475e2378f70a31f463c8eb8a690496258424088ff148a05542b6837108fa38cc3a7860f05ba26ba8ebc483231f092c4b088ff204b05948c7424b8496409452f4e7786e238a2527c5951ced27be2b880991be1092e12589ef149e3b2452b8ee91c661d748bb862d14d527be1258ec914ae0f8477486f51c66391c35f875d0dfa3b942568a6b08b617a42fb85150ac646ca125ca450c2629a41258a6b1d92295c2ef85611ca61d5c31b860f135e0b7447f424b849629a2322c3e90ac212b43a38608849717a48128a5f1d92295c6e48f790c5227bc24d8579149e0fa42b0840f06e6398480486f51c6616bc36b86bf04961912812d02514d647562498f78a04b3b2452b85df23aa120452290251dd147568ea8a4f0922360a8eacec914ae)))) (q (q (ReplayFast.packedGroup 6 0x15fc1db47a784a2093c66c478f96e62db41268b868bdf17b42f7477b8aca088c137823e8ee32f2c0bc8b248e93008c0138168888b0d4418d4299819e035456e4235811605a205dc97d12a60bac4af406780623e9200ac16f0029019609b811c80c308bc05d809280771abc73c8e330ea2394423f4039802601d410f85f8806f004c35585f8806b11147e98027067d005e1509064802b00b4069908c802700d400b80150bae159c14c8013006e00e4759829b04fa0b543dc806100761ffa030ceb30b92005426f806500ce203c2fc403b9d721a9a01ac77b053220fc2f485f90ef60a6441f801509be0194033880e802b1dec0098061006a005401c803b00ca1d243f28831046a13d40fa880310461f0c13d826f0a3a1dc4125809903d22c523a4c7a70faa1ef413f8039007613d428a877b00261e3c28e87488f4f1e9c3e8801705b2160413788091d66172490485a48fa3004c01c803b0fe613dc29f801305323b7c3ff47a7802e00e401d855d09ee48ca3c3c6910e9a183a00bc77b002e1e9c42a80130ff220e411388190fde3ac435686910fba1f4489a87868fdf005c41c87dd05ae1e1a3d3c235002e004c3fc87a700260184032827b002e0a6444e889100ca019c3f7880f9d0614a23f7c01710320194009801503ea1fe414c889d2272226428b81e919891fae2ac83a88fa3005c00987a70ff11f261f4832d1add08ee67d8b1b047632c212ac22704a91ee60098227044a1ee23d6c1e91bf10a6600b82988f4f09bc3ee477f82e6315214cc77f0b160a6401b80390ef6206441c829b044e0b546dc477f8532004c00b87f88ea70bbc3a942998efe0a643a28d8d0f4e394a3bfc2990e8a36348bb8e3f101e00dc01d907285330a642b0857d0072384430782d50eee1d6c35f87ad1b521dfc626900d10611eb6009803900761fac42784f50a2a45d43e44777a2a2401a14cc2990afa1ddc8bb8013006e00ec83987d08eef0fb42b08013007200ec3ad87570d7e18dc2d185a9202a145427a87f304de1f5214cc2990afa00dc01d90731cee21ba14ccc8b053215842be84810eee38c40ab877b10450a663f78561006e00ec30782d50f5a0a623f7c7451b1a22542be80131cee1f463f78e3f101d1eb62e98eac8f4f004c01b803b0bbe41cc3f74753844e1d4a3c7c03700720b5414d477b806e00e416f8db28ae7394c6ff900684e31d6c35f91ac846b00e401d857509ed018e2be85a4802f00dc01c923a802700dc01d877b20e6005c009857310ea184c42c884e802f00ec01b90730f1e00e440a880f1b521eb2009c063007600dc839877b0f1e018401c806500ce004c43d889109ea13dc28a851d0a7e151c2ae8dcd0afa098c13685a50e46363470d40138ef6004c3ea878f0afa00ec01b9073007236a43e88e770f91004e2b78063002600ec01b907302521dec3c780170072019c2be883505ba0b645d384f50a3a145419f82350b4a1c8c6c687a6846b00dc01a8039007609c4139823504722c3c5798ae716220d1c424c03f238120d63c7857d0ade018c0308039007601940339183174e13d428e84f70a2a373429f854710121694136826290134734392477b906a1dec3c78037007641cc64584810906384443d881f10a91dee41a877b0f1e00ec01b9073101e384440c86130f5b207c404477b807600dc839878f0ef621bc70888870c26207c426477b80c6004c01d803720e604a491e87570eba389c31c8e110f5a184c01d803720e621243bb8ee90ef5212601d803720e621240a8803502ae219c217845b095e48fe0b7816d15e1219e20685d31dc23e7c41147ad807600dc839887b1c4e103c730847b0f0e219c0a8815702aa20e43d6822d1c060b3c05e82fd035548f6704878ea02b175c77d48639e761d1241ac78f202a17848e847a780c6018403280671b9a1e3c2f0861d1cda1e9c2c488628f4f1e3c7408f8f1cda1e9c41a9239845a44128edc45b0bed405601d803720e61d146c6878f22ee203a5d3cf631061225601b803b0822119c21748598f1e207e2be8e768f1f372440f90150f1e2162440cba707591e3e6e480391b52225401d803720e622042f3840f0c2622742eb85670f1e3acc7b1827d107e3c3c8ed5015807600dc80a837f007248e4218848724770b9414d52398ba63aca80acdc9007600dc8398881081e322c75684810906174c3c78859113a4054719874f05320b547cb50159b92466c8979015107d48de2078edc9da339c429d8ed097e7064c5f952358ba610c26eac5c708612d7e6208b5f17dd212623d847d081e0dc44244bb19baa11ea5d3c37508112ba65748bb102de2e9a919c5670ade1f5275dc56f1d7548c602480450ab21534135432986b60ca2827c02d007a413a340c681037d48be20f85d4a45b1784471522b9c5a23da84dc2a3213548a60d281cca44f052c0e65079829641e2912c5e104fe059a911c30d065d45368a6811a959f2b3c817842315a13b6674b865d1db13e860698fed1f424272910c3490e31487e1a687189b6336c48324ed99db2026a90ec63d1d2e42760b7909ca43705b407b905c9f8f04c47e35207897e481a8e0c131238143c61a590f0a4330b643055217897242f290ac2a121351c262eb87089f2b051c7ca52138976067c0779211829e0732905c0e70399481e0a5819f1dd947f615287e08d13) (q (ReplayFast.packedGroup 6 0x1f7c71d82b903050e161c28535044a088c3f18dc9107a177422b43858ade00b40188786848b055c122913d0305098e57c8b37086e2cc2120c08502c108f61b1840480a31cdc7108ee4809f409c027805123ae226a028c46f0442409c0278389111e17fc7c088790b0600b401885150a4a149c2fd85c9102e01443d581c70482219439b870f0d1e3af413683030fb60b5411e4241838e00b40198491099e0f7c1fb8853070a158c366826280a3160c3b1802d00620bdc398875b0d221c4c1de87371cde079c43287f700a20724183826d0fb6159411e824105aa3c5c112883680a3166403a8b1507fa02d413285590c49013e1c48221009e01448ea889307ea3e0443f43f59e0614548ea83f510d61cdc617870e87eb4754781846f0ac214540e3857b09220fd426786cd07be098e39685a704da3af2028cf030442145413188930f4640a442f862b00a1098e8eb826310d61ec428a82211d921b8c43f4263a3ae14542b082210af611bc13187fd07ea20748a386c884c7098c38786c707e9098e3d882630d8a0fd2131c599044236f413186930d9a0fd672484e510ad098e2fd85c90bb613fc40e81e704c620f43f9878c84c700b4018822d1e2e098c16a91c30fbd0ece8cf90f480a31b8c439404f84420e241d986770bba12a4026804f00a200cc2738e0f10861584729875b0d7e13f428a91ad07ea1b6c374846508de0c9c6b544fd8bba383c72a884289cf08841c4867708de177472484e709fa17bc707884689fb392427385150b061774729875b1c1a1c4c42384fd09120cac22c44e789ce201c2ff851522ee1d6c3ab87131b4639bc3f48f630f8e47bc41046778bba204c2378e530eb61d5c3898da30bfe145473787f11ec61f4c8f7882e8ceb14542ff43b384420ecc19685830bba3b943ad871309fa145478143b388de3e042c185dd0bfe203428a85610cea1d6c38986bf09fa39bc2d187ed07663d8c8a28829044a1f3a33ac5dd22d9157e0a88a5e89cf15b41b8840f0d9e139601680331f390e26110902709ca205c2738dc91136157c1c487070bba36342c1861f05d63d8c41b44e78fee157c1c487070d82443c40b44e5806200cc86b4389806200cc28b84e484431e0411088970712139c171824a89cf0b5c3eb4389805a00bc1c485310a5e139c1258157030619d47238dbd1b8515ae2df82c089cf0e243eb8221112e15ac77c888c8713139c2d8802d006619dc428837107121b3e79586c48cef0884309889689cf088444b802d006200cc01786cf030619dc38586cb09ce3e7444688510c3212141938da905222f5a367c15102ae297c12542218fae1e0416e856f005a00c4110824b044a091434686911b7a1d340ab86d884431f5c3c082dd0ade08844308033159e181414087f9246e21da168c02d005e054c82887ee84430b44110885085a30b446d9824a85a31f5c6e6874d05a233648f642d186ea15840198acf0bae22342ba88670fae1fd4168872f0d9d37361ba8033159e1afc6e685d7111a15d416888670fe93736348870b06ea15840198acf0062139c446857510ce1fd43eb86cf805a00c48c642d18b02158472a851522ea1f5a110cdb304961584016803100660dc41c486c50d9e1b2c72386950e9a183c77d82d50b6211fc0a8828105a21f5c110822d048209bc3fa4db39b660b6c3c04db38ac200b401887d7044a1e1e3c3824499b30b743c04cc5832a04d4150889920e2375a64ec0f9032a056a419c1fb03fa01cc014833c8dab178c196858506e6103c36a83b68027004c4194c8b80263a2a626c0131c392e9e00990c4970f004c762432180260c821e6c01307991aae00986aa96e7004c7a44b6d80263d1a5a7c013201d2c560098f009623004c74a4b0f802638f2579c0131c49104e009841295cf004c6e8402b802600aa03ac01300e92b7609b91fe90df162c43749bf9182232437188a0934f269c4df82db118108de59282371971173e2e791a9159d29160fd82190bfd2276750819903222fd244cc135023522560c290248cfb158c33e48358b0220d23ffc0430ffd22461798e6a8db315bc36c488781a63b6243dc04321e11a26102868890eb0a0464e41678bbe059a437c5df1489048e24b81228f730f8c3dc48678c0a3d3a42cc56f243121560a390bc909f051c90b46e38b0a1b8a060c0e501810df61a3922280c30df4030403586be00d2100c201219118ae2f8862a909b032c8e4483f807e30f241cc19d207120d62b2902a89c7157c27148318bbe3cb2411c4351fc10fae2bf83ea903300cc84448158ac64522407c01306da087c74a480381fa39923ffc0db24411fe62f68f888fe70b6c7a94711808a012c38883d508aa12823f7c1530715115620884548fcb30ec5cd818d19511f7661d819317351f560c48b4e8fa348c487a442d882211a421647c38a7e15141eb44558096011c23485ed08a91c4602d8059039a128c388804b008a14443ce4711808a011c5ce8df318791b6611282d923d1110e2218f5a877316241f483b90b521b64396408381064292359c02d24390cbe0c3811c8013195c35c80ad00120cba155c55f0ac228e209dc13b055503061e280c085f7046c35982fa8be70f447e14459882217b4757441789fa1c441db4123802616642f983390a2646e471a81f31c7a105c09184588f7b034c84e47b986de) (ReplayFast.packedGroup 6 0x158413685c90c1e1d343488243047e02540ef829b1b5204544978b150c220c8c23889190bfa01841b08245848a00aa23bc2250b6a0b042eb86ad1e4624ba190c73f038e0c0c15b82eb0e7e0b9c47081c704fa0b5417288cd126a159411283211232446c0a8862105810c8615b82eb119a089439f82e711c21594172893505160b540e3879105060a1413e860f0e9a1d1436586bf1c8e36f4160815108ee243473087170c222484499892f091a464c19044778afe15941f1836f102a168c77a83190a2a13d449742b78fe223cc23b88f10ac215f439f82ef119e38b471888e7056e22ec22b85dd0bbe23bc8bf88e888ef23cc17788cf0eda1cfc2e485fb08ea11da39fc73f10a6215c17882e911e5215e45b82eb1149214e39f82ed10a317246e242ed90a20bb417488ce90a3228c17388a48e7f0a042e488a711c60bcc17b88d11b8a240a15dc2d9044a15bc39f82ba8a73179c20785389093322c433484782b24892421cdbd1b1a09fc175902c8c230dcc2bf8610907b15f441bc22505b236e2417cf691c7d20a607e8faa8027011400948218aa215241eb4331876a42fc32c83308123022c048826689db13b48719086903b0e5c87d468f89da362a10ccfd504321a3a40bc5932249204e0c48bf2901b01bc8c44807937e230a3fec5991fcd059e0ab816688ef11dc58a8ebc8ff315f43a346158b3218523fbcba9188205e457f46db992e2f440b68c6c8db31b6436d47f591ca243417588f48fe30b9428347ef8bd245ba3f6c11717e2061c0c68b588fd305b45f047e3a41a25923efcc3d054234da3edd0dd085d1f5e2f085dd0bbe28a23e9c5e111751b6e36d89b28f9f05cc0b78bb28f970d5423247c781c601d23e0cf1b09411eee0b988488f6f1ec4457815712bd1ec60ac815511f51eae59c8c8302e62f723d1c0e101c60c1a3c6c3750b220f5a37cc92f232e23b235ac6f50df21b2c3488e79070e44d42ce91368d13012410c80748c2b02f478c45a79e7246b22b8cdb714d50ff61fe83fb00e915a635a8d7c8a8b0f8c4fe450b9cf60c02283c6171b3e150428385c9052a10942ff85eb0c2a406c10e852906d647947648029214e17a4813801d060639146b3849d034a1f0a229c90907c6244200ecd9f0a82185c00e901b0a0d10e617a88d0817702ec178878c8597172416543bd80da01cc13d43b98bda114a135cc5518f6168464441d7817a142a053c169206d007630a8d8b1b3e14fc76f855d0a8e151430b86191e860c04181826d043603b40f2827b003a00940e781d7049209ac2d38295014e17b42f58425207e052c7fe85ff204e01d428a836b06c207347f3905b077210e43c98569077a0fa46968c330d12339a1dec5711446246453889c104fe089416b83bc8ae30bac50f8a1511ce265c269857d05ae15c22b4c56914360bac54045698ad216242c28a948ad31e8c1758a9114ee15a44e447a3942e289c4cc8569844a15a23c9c7930f460cb451282eb151d1e8e50e82eb15051e4e51882eb153d10e66a282b718ed0ee612583b914c62954526857d065a3bba1dcc3b9149229040288a3e877310e452d8a4b06e20ee221cc439103e294a3c6ca3505d2298a3c3c5470a7e2afa36dc98b05ea264a36cc6d90db51e063c08a63146a0b9c50347818f0227b417a8a0e8f030bbc17589e28ec727cc4a282f713b51d1e0ab9178854f17841534731881e2ec2397c56b0ead1cb61058eb68023004484781688e0f41ec00c90a08ae308942b8853c8dd3074434446db93460b9c4c846d985de0bac4c4456b9b46389c0ab910308f614ec2b5440d86321034215452b87da36aa27ec2f102b214aa170c53b08f103164ce82e1135a03144ea82eb0db203144ea84fd118d1b6646386d913a50b8617089d3133a157c06289d50bc23d9c17a8f6313190b8606289d5133a178417086131b3e26dc2a382cf02a20dc47c28e528dab30d47d88ca2818b03146e4898c8d9f0fa436a40c5933a3de40628499093627144de86db018f07a475340c5933a24fc1798f79018a26f42478627127e26744e281190d9e326c7d88c24818b24fc74189d1133a07a41798249076202a466e8b8b018e0314010806b03e91b6e74189d08db3055c16d8da105d6267227ec1570c2626dc1b8847d1c6613f2258c4b10e8e183a367c9cb0376231a364c28902ba0b322c3c58722c51b160aa81bb1cfe11f2360c92907da24322d5c56307da16aa2d3c5a706011ac661a838115f11a4e10e82968d1f3c84149468781c241d21fac57f07d20fd2327d09f0702193a33cc4d70ba9001e16f8874800b080c343865501560014003914c8cef068c07d4635831e0a8409041c18196070442646258602086c149460186ba0f1486f42c384fe055c16145078c2a18042fd85f90836109428385d48b4f17e42fd880f0605141e14d828323c913f63ae8a6a89cf050c6f340b3816607140d84201808218d410044e58a0e373a1fac4ad22ba168a1decee902ae1ac21c4c1c5038601d21c2c26f224d0b461bb8316848b00a4209831684433dbc76f418385be088417282d5005a00c401781830f0a20dc3ed82250aca09120c1c3850eca1f0426a81830fbe37242f487b705a215843c9860f1b5a1d3487f87ca8307060c2c18db90f750ae62b08fb522ed060e016802f0a62089c30787b70e8a1d3c6e48d8d0cf2))) (q (ReplayFast.packedGroup 6 0x17a430186290a920a32538c0e920ae00e2518c36908151fb607180388f471e8c2f4846f22dd1f567988dce8c4318843f687d517e118463088ca8943b2f7c654816d19091e9e29180748f471e8c239847114521a2405285e91b8a18b4237845b1d061fc424389d3034a1e9a4e9c47308e2461c01c83068f4f10040d182fd03ae28c42a2878f8f4e1e3c4e98cfe8f471e8c0e28a1c949b2f0c0b68c5494632f64599817318f128a62f485f8943b17a423986030c5206ac50ac5492001225e7a28ff890e7444c7618163161e225a118c2c5046608c443949fd86ea3c1a4fcc517119127d66188d2b19ca2e444e8c13513a11fae2a387ea93db0de404949c5850244624e0c9c1138a2c8c0b78c60938b05c44e245418a8215441d649dd88460eaa18fcaf3063e09124edc2330055275663c8d4902ee2cca4e9c25319810f361e6829493a30a8c00249cb82f2114a42bc03f10ad18863f68be88c233b1c5d6816f15dd170631085c10c222bec5d249c582fa2c024e0cc91161605dc62247a78f4e1e3a410d045104126fe1f688ae937b04fc6f24885908a22120ebc4531126075a4dbc28f245d114e22983ed07d224121a0c35f068126be84881b0935b15f480f499d961e0f5a4c6c9dd07da278a49fca3307d22882488cc0b1a360a94664480b90220fa4405490982924242472c0212301231e0178033005a2bb242bc04310ad22761a4834f184d225e04583d88a27110428948939126348460e82a319ad224e4498c0d053e2ff2449c2a1054a332a435c2a1054a3332127c24f10d50dee1ec83d506f60cfa020c03f0081223e04580c0911b03e484d4041808601045fd488187e21c6243fc049042e01d2422c3ed07d2211243cc89d1716326c0c68c2490ef0f34084477f84261dfa00bc195002d04e606d813890eb198432690a88f8f01143e345bb809201d2127c24f0b7606440c78b42855f0a8c15741e183c20a5a439c4130862042418f486b98922d9c0c98bf4827303345c94111827204440df47fb84360a5a1b3c7fb1036433c44f433d86ce0c44194851d06792196440840a8cf317d41b686931fb619e4294486198f6328c0c38c348a8b27d42a289f890bf04e40df4857807a2d22429c0f5023d2146797833b062b0c542184815807e2b72409c19f1bb91fd6021921e8eff0d646f2474185d21d0239fc0eb081507ae07c8cc48017002c0f5400382723fb490d866100061aec18d471f827205b47f681872145015e01980568c9f0d3c186864e851b0a349174659876a430c325c65906f90f8606b86330c821944325909507c2026a38bc28f0ba91b463688cf7041232d2368c20b041e32ba367cccf040633e2043d12b013e15d404346c182620a8484b80168c4317040be871e8c2305d40bb8ae48b832c1c57445bb97ca31040c68b54849f093c0cb818b032a2d12127cb5f0312061c5a34005849e00122d5c5ab1026061c5a845ab988e204c5b2458d84a20a9400245718bd218b431484990b1e0d0227acd7b16760e046b644b396ee0ed4685423b8416083c658423784762c4c11b44778efe2c6a191cb5303462e72190c21f15cd0a6e140829b056f1fc4480429b85020a6c47d85c912c10a6e140829b1206238c00e85c91c861d6c35f82b711ea40841f685150bfa116c2b842b785020adc47e85d305060074471829b1206390c2b0875b0d7e1dd41428af31caa15d46d483270a2a0a2c147821d235a018c21783df04da0ea48598308863f0c7c01542b785020074471829b120617842b385d71f050a6e42888d10502238c00e82830536163c12581fd0b810a6e2e48628816315bc11183730b1a02c437d86f50e9a39a42d88f7c816316ec2d79008803b0a0439f801d11c602c446882f5120617246d688f722c23a0c47c80c7049502c6140801d0fe224042b08dc9120615f43ba873f050617242fc85fb06da02c47478b148163238c6e489030bc21fc4480877506020c1c16a81c3016223f42eb8e0680c30fa42bf8373076e1b44803401d8e7e172400e8dad135e37243f88f7100c2116c2348e830ac2075c17386e111aa2bf446b41d791ce23ac47486cf11dd018647882e711bd007600e82b705d60b9c03088e08163149428e8527240a02c403a40618f22172418385f90bf60db42398b14803b0adc175801d05ca24d439f81c3038a018417e88cd0ade0b54190892905ce23842e4860b0e9a1afc2fc85fb0a2a0db48d9868922ca2462030c7910b92175c49785f91e3a149c03a401d856e0bac4668061056e0bac3c885c9003a17e440785fa803b0adc17585650e7e01840e281b5064224a414085c9003a24d48db81d70d82183c3a786390966116c2fe84871fe235220ebc2b705d60c84494801d126a0a048db8565044a1cfc03081c503860b9c470829b0aea075c497861112310a6e142879105062bcc0da829b096217442e683df07d20ea448c90a10b32021a14dc7910e7e0c6418f832706460f344978075016e175c75a82610e9a07c438584e11265018615b82eb05ce238419089290502172400e893505fe09b413c8277119a158411291b700c21fd4360860f0e9a1a4435f823f0b5616a40ef85150af60a6c2fe8933029a2e9c7994061856e0bac00e828105ce238417f88cd236e089449a856104da09f423b8151050a1e441418af3003a0a0446691b7126a) (q (ReplayFast.packedGroup 6 0x134c2eb8732907b249c49488c511f620f44754a0f924e436446240bb8176298c507895e953b2a744e64a0f85ee283a54ec22514c22a84519857d0e512a6649488eb1dfe23644178924940b2a8454e8a050a2e2a620eac21b220e362c13d81d5220903ae0758bd2843f087c573857104f52f4e87d8f451fbd2f466bf8c3b086e35ca5e6cec10b8e10aa0bdcca902f62f7a1d7c5610aca232a138c27114d501fe3eb861c80fb01fc03e86fa83bb07741d7477f82861dfa5dfc5fb0b920a525ddc1f304c92ee617882f714252ece2ef85e11449101e2be840708fd2ec62be91788577368c31b82ba975b38ac6cd45538aa6174462682d29757282474c8a6c90ef31bc5e981731659022636180a321f602241ec428390ee0c7a0f0c28303c12cf66438b3d02e62f82502ca33153a20bc50249db821247844ed82d2974b03942044ba3808a012c1ea4ba18bba1ccc73646a79c5636bc30645679d761a9c2b380c49733125c200417982f232aa3f6c0450fd90de61bc80c284bf097c6cb47e98fd237b20bccbe102f22cf25c9c18b1acd150e2a1828c9723158470b90189717158472c4b798ac2385480c4b6d8afa15ec4c24b6b9d9e09341288b708d8333e46048bc30d82340a198c34906612cbe5ea8b2f02e631c223bc47717852d7e6348b2902e62f325accb5916be06540cb8b5296bf2d740cc8bec96b32e2c612819318e11fa63f48c86969703945184b49861a0d1c1994b4786923972442c88517852d165879142968705cc1354b3f8d863b8c0d9471d8e3a00243354b398cfe2e620dfc133037d2cde07c868102390cbe07c832e803b09f414d801d0579211e17588468c6b04cc31a43858aca0e12197c133065d2cce2b091b28277082c09d488782f2221a410c1311ff51546410855090a704c44294b318296482a276c21d09d929962c08f6487df158c1f744178b0a105a359c0d30d651d8e125851714c90be617c82f10ec52bee57d8164964706c488f80ff005515562a5855507b9150e2a1855507592c4e29385f883bb08740ee4b0b81f24852162c2c50ab52c1e6818c09054233e2419c50910652c0613786d88aa315442a483d895f718147c34af98c0a0b1c62685d495e70a8414f8bfe81ef2f7c69a8d151876359464280f7198921d606b887495e334dc68b8c871ace07ac61e4aef9afa361c68b4a838b9a17441464005987a2f8469b8b9d1ace345c679813105420012538c9cf04de281a118c23105a528562cc917121e927e684583111ba9136e04f806b03c90f4e26d84d90aa215241e949f59e8a0b4a1d2c3750f860e924f1c02f1d6d27762be87d713ab384c2d449d393f203124e5ceab195524fe6548b3b02de321244ec0fd02d10c8e12a832290af034406e8b768647224c19144cd890213323b8c0d501ae3442314c7711925075e6f6923f03ae2eba2d5c5610ac6242a29fc17d02f62bc2285c4c1080113de2d58c86875732145ef81731675004e0098f78851f1fc42434107a3be324a009ca2908e2004c20f84270bd2180c74186290a7e15242ea828d0a160a3c27b401388de041c2f48013145245bc24d819f15560c1a083c857075628a42f480130c0602147d5809f1fde041a42bc3ab0026067c42b43ab8fde17a431487f12396121c1d5488582f22c6a396c28700550eae2f48013033e126c31483ab0e59215e87783068e5b32a459d8d7b13962f7a009c46f00251ba60ec81f48c2f05b40bd8c628ae30dd487a41d183a234622a6c2371141141e5b68fb6855705cc0ba8b248027004c3f741d782f22c120e8ccc709f6342a009c01303a217a44e9401388e617a430182ab03ae074400981aa85572854314401380d611cc2f4801301be472c31441d18bd23714238849b03ae15c431481a3034a074410085f921d60c02100c54d0a7e03bc073850683a317a4314858f0af2153429f88571b8a11cc23881850c26116c16a8a830bf2145430b84090d120bf437483a9030645040ff8527043a0aac44988850e5a227449f8d2116f2349c62c8d291966094404080f9061a0744100493f826a0ac434e866520ca046c07c8baa913b2efc67a86c119f91cb65b58ce1197e32b466f8ccb0e5a2ee2442c857180a30a46168ba1181a2d2c5fb872d868e033c39643239a2233a46978c35110a2e4a155c1b5030a275419187dd055624fc307874d0e9e1afc31c85a5095e278c1268ece8647215c191889d18262e8c3d180d11d6d27565dd8cdd199e1b0460146e988460c9c294821d0dd1270668689f5019e2e42002c0cf00092216067813500091f7615282a31a491e8e6128c03053e304a374c78f197634d467886e91875185e7c983271eb1141e4ee8f5883af075c25a87a30a0e121a12acb9318f6064c61a41d788de11c423982550f460c0c3d1845b06023fac076887f1d063b7c42a859503ad15163ee8c8484ab11cc23885e90f4609544e08a7106110956239847108de1e8c30b87a304aa07340738d53190a05dc59d42559b9217a431681c508023a0c7d1830104da29c401c89d502d6221442288890a8a0b6c12a881093eb27d46864aed804623fa574cae918922fd40ca8c9a8b432c6c59f85a116692ba65748c71031e2fb2574c18b1e4d2b965e18be30b422f6a55fc18917151e8e3d184250f4617a43018abe95bb35ec68a85a11b092afe568828c9507) (ReplayFast.packedGroup 6 0x15e40ee88708127024c00c801b014d024e7bc8092806b00d416f830083bb45e444541098c0a0da40778409029e40dc2a981090366400409485c90bd6009c16988ff1bb904268f0836901de102487481a101720f14361831f08260a2408482d3084a109c2a38864806b00dc1b480ef081243a41ba80231ef2053c0c28035033a3e543a481dd03fa2e9c47f908b0a4617e20fec7811fe60dd41ee859103fa2e246918d011846336c0f7c0cf13a107768b28dbf23f607c45d34035806e0da4077840921d20dd43f880231ef2053c81b8075059206cc16381dd059617e4291803503dd0946128825319850b2e1b485f520821e0472a87331ac61a6443b42c9806e0da40a780ef004640dc03a81ff21d20dfc2048f79034202f41e287811a4634046118d5b026a1b0c59680d5103235642118d62858f152456c83dc83df155480041dda2ca36fc0f8803482bb314c58c8173178100de0e28023029e004c01b85f506da057430281dd07a62e8c5c39001101e148c1808af1033a0b1c76d83d483bb0574009803706da053c0e286890bea008c0f7819d02be0b3c407807506020984293852305920b1c57c859b0682077420941ef94be05760098037004605745d1880f22e607ba0aec013006e0db40a781c50d12008c0ae819d059e203c13081ef8f02359a0aec013006e0db40a781c5004640dc40780750a460d044d6830105aa1fc40ae81d594c22b1c531415d9ace1e4c6ba4037806e008c0f782cd03aa06745d1815d20762c3c16583d8859b008c0ea82cd03dd0b2e2a782cb0bf10b3611782cc83df008c0ea8023006e2e8c0a7830101271fc42388b15141e1e0469e4037812600dc0e283010bf2172478b862504f5024e0f7819d006e008c0a78093059f012c288885c858b0a54117c5c90bf107be01b8023029e0c040f786c9059e04a483781b283df008c81b8037029e024e3f8830108e22c54507809283ab0bf4577403785fa2bbc011c1ef06d21fc40778023033e053c204849b14be07542fa8301045e00da0eac02303de0da407790e906d2102472a81d484d7317c5e481731641075618085f903aa406a122cb0f048908c69008a9e83df044c24d8023060207140cf81a50346053c0c281ef059e0b342a785590b9217e419083d683df1fc418081ef101e08be444887110221df444586f7105907be0a7830103de1fc4180814f08e221fc3c08a0f18be346c60a8d3f111a33420f7c7f104ee283c5d38571090e354469d8c611a3a2c2c60b411380261272049c7811a81008e0cf81a50346053c16a82fd004603bc1b487f10226004c0f7849d077e0f041628317081608bc03a8b13064609ac8f082310512024c18f43238a82109c2a1431786d21fc416a85c90bb617d42058e55045e0c5c21388650a8e0b4c3c087330b42167463643178b9208c44fc42c58046067c00981ef093a0f1c0a782fd06d2044c07782c521d20e5c1ce8317150627d43c08acb0f022b345ca43178b9e2e542e58430858b170c2e280ea83df008c0778369071a07bc20d84250846053c17e811303461fc416a819f093a0f1c1e08487062e0e64117807509e209ac30289db0aa60b12135c781165e1cca117c88910e20ae444541ef81de3a22089c0ef033e06941308049074a01d42e48fe303de08546e990e9169a08bc18f8113052d008e1358023038a0bf40d28261029e10941d285c90bd6373c14b426b834a004c01182fd033e0714191849d0aa20b543f88487083609ac52f8781090e0b545668a150baa15e42c8827d051636a439987810aae2a3c531859d0e61155e3c087d7124615842ab426b8fe217242ed85f513ea39543c087330c3e09aa399c7331251187e2ce85a1924618ec729459d82ae298a191c1c50026127430f802305fa0b540cf81a50346053c3f8848708460dd47bb87eb07520f5c2ba8ba70b420e942fc852306462a64502847714e21674563c7d71cad16862e485f505a6168441e4a15912e02922d0cae5168616824fcc781165e20f230fc4250045155e30f87570c6e183c50240238026008c2ab849d05fa0694130814f142a0d7c4fc81c50749155e0d2801305fa2b1c24e859904ce155c56e828c958f154424e402380261274011801305fa06942a88add051a18143c08ac6862b359461d8d351a2a07ac64240f791fe364c18a4023833e008c17e81a5038a2b740a780f7074b3c7434485f881ef1e3c1d588d88047004c0d280e7093a03dc2138b57004617ac7d983a515da43325abd1291f652d362cc8f4504cd2b762fa8adc8047039c0a78fb306ea0f5c5d385f90a4623fc6c98023219903de0cf81a305fa03da0c4c1891f9108ce102820f198d024e119809280e301c40348408959f2d5c5678c1f03262e12567c195032e2d322a0cacf063215025a8cbf117da06545a845698ad232aa5b0cbd716c232525c9cb9319552d865eb8c43032e2d825abcb5718d606645f34bf1832e2fb2117c22f13d92fb65c48c6f0326308a5f1cc83187206546b140c18182008c85d4be197c2062c7bf4be198de06445ad4bdb98922d9c0cb8c9a97b30a8444c4bd797ae31ac0c48b8497af062c0c88b5697ab2e24611818d1931283e50789ab97aa0b7416d89aa97ab273416b8a6097a7273c4cd82eb1355248e5468a611466055c9124733924e246c47d88eb1246103c2ef827f22ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2f7a044c023045208c404441f19d262eaa0a2c591066a14848aa409183e2148c8914089853a166489680bd0922071c8d283370112447c7f9874901fe2c8c58780911c9609dc1fe814502f10a7614e82bf8922071c1db429d853a09fc15f822705ce055c16186af1c660b348678a96859b059c0ea8a7c857f09fc504831714010a765158a3d13ca0bbc0ab886e8463008c1148a4f053a008c11482bf1082296c01181c70ac21244207823113e602f489691a5036229244d981511fe603fc1b88099225e2c3c37a90531c9508c61188023038e12441db8a4920321d34348919113650afe0e3856109220afc5168883059a280c05e912d234a06c453b89c901fe3fcc1b8809923d62c3c3668386859b055c16d8561044e16041738ef30a5a175c29e83a4857f071c24882bf017a44b42cc91a50362447c0a880ff1fe605a458780911c9609b41ef82cd05b6103c01d8b790a6a3642166ca191346103c166919a857f0eec15f82e7081e055c16d803b1b2208944c842bf838e124419183b7057d0c8e13f82db1f2e1d141918e471b7a16c482442bf93f6089c15f43bb838e1244207815705b640643a28e47225e0edc50c4399817a16648d281b101fe1cf40b4429d804608a414e8398870f39341c3439988de0eec16e89a9038e15f4248839922f10a762be87470ac20b6c3a983b1053a1d147238dbd108627848e7873b044a26621ddc5610922071c26783df20321d3435f867523590ede1fb84cc874b2a447248a7687471a4c6da42bf85b6103c0ab803b057d08c616e89b28453008c8ea83a5045208c454b8a5b15022a544d682db06e6135480c874d22022722118c229074a08c453f8a9314b239b43ab8e27234d08c61d18229874a06141df83d3154e2a2444d8a6d01570cb42c285e309aa103c1b982310dea1bcc36b87130dbe0eec1db83eb0e6e10ec21f859f07ce146c87b90ff22b2195411480aa87a70efc1d283d314a6092c1968e610dea1b5c38987b914d21cdc5248ff714cd0f4e16d8561246e0b6c2078157203200ec3a28e4708fe14ec6c88a22877f0e941df89ad07a62d8c52843d3935a177c30e87571c4e0f4c11882d7134d0f4e2ef861d0eae389c11885df0c3a1d5c713840f02ae11fc29d8db914410efe1d283bf0496160c70d87571c4e398470d863b05ba269a1dfc3a5135a1d1a1d1c561074638b452543a385b61a9c16d8a1b05d617840ab83a2874b0b8c01143a38ac215f47058f350eae16cc7f4432384fe179c191439982e232aa1c8c2db0ac2382c3a9838d8eae18dc45c43238e8a391c3a5840f0a6d0c864218fc10b790c5e175816685c717ac4b042e19b1a45da165cf4316e63d3201cc60b0e8a391c0ab847d08f614ec2df85b4804700e40118f70858f164489140398fe200e416389290593246c7b18a5f11b205448bd42c7807220f2145c5c90bf500e601c82e30072297c14582ca857b162c73b428b8fe200e41458a8d13860b7480c87451b1a0af47b189fe857b38fc512428b80720b1c52f427d865a105a118c15722650756207919a80731fc40ea8a6315420b6c01c41d5851608c42be89ab03a908c61458231062e09f214ec2db20310a2e011828b14aa29848bb87570c6e07f452e428b84622ecc13ec57d0c3a0b6c31d4039946a09fc2ce8038846328cc175892283fb17ac79f402380261fc401182c91236249c49491770eae18dc80c8a5f141d008e3f880228127179c13f8734804708c423981fd15422a3c16480930046273c16e849d04fa24fc14e840f139e1584445809505160dd415e8a9b1d6a1d343a286911c8e0b84121429d84da380c538428b812a273c53c912b1cfa0dc470185af106a281a13ecaa1081e0c82118c2c9084a008c19185c103fa273c20d8aa109ba2a3c243840f064218141188e551b520a2c8014231951e28d42f38605081e273c16e845b1536175c75a874b1e1e1b7c13e8e5b0cf23f6c14e82311a710c8e04a81fd1542273c2b782dd151e024c24383a30722127420783211092281c538822304861a343488e470e9a37da190ca630b3a3cdc8f5431f9796324c0b68c62862f177c2ee8a8a85a73b3464642cf8b9240020fec2c914be1fc416781fd14aa0ae453041fd82ae07f2167c7f1141d0b26164891b058e24a20fecbb103f90b2e547840f02a20b2c55042cd9c6647aa164c7f102a20b245478aa1081e0b2e23d8e330e9e3eec4e742c982a207f4163c15117610af61938b4e83fb15f454685611c61077673c817b8ea24062049cf790125057e3fb87cf161205b457540e382f6354a061c4251aa502ce66a80a79faa32e2049c473014e008c049836d0bea1fb44d781ae814f008c7b980a70126008c0598149066e2032059c0a70126008c88f80b3035a06bc094904101c602f408083bd0ff601d2059c0a70126008c88f890923ba02cc23880750bf2172444e87fa814f024c011911f014e06b40d781490252038c00f81090185029e04980230fe224248ee81b101c63b8c7b980a6821311cc2388b14814f05a441e8ff3020a03f46538297090e395488340359a4600d4611409380460c1a01cca9d20321d146de82bd058208945e9403784fe3d7201ac2a319b5008e01b836900463de4077814f21d2102401a82fd01260424364903b02a206740af80a700962e9c01c821b2035029e1ba83dd063e) (q (ReplayFast.packedGroup 6 0x10665c98c8685df10e447182ef119d08361068cb887f711bc1cc41f3883207cc33a43eb8a2a44fa1ccc483009d0c7e29f831e809f098c25b8f79009d07062f1827c8283248447989190f5a24ca027c481009e050449a8ec90ded05062408ecb0d9e1b5c0278263096e0fac490840f121a0dc42b68903030a0f7c254839912323ba46f8857f15aa32ac6c086f521fe05040e08ed4873323cc48183fb12c217fc2f58515126615ec26a839911c1135626a82271b111b3e36b804f04c612dc1f58165116e240c0ac8c868d630b7c18243eb8bfe0c0c183851505aa09b439d404f89521ac436b804f04c612dc0b28c8702ab05540ab896287470e8c1f542cf87460b3a364c3a314290b2e1d182ca8bab0e8c38b40eb874603aa146c3a30519165e1d18afa8ab70e8c4db44cf8746459a043c3a3010d11f61d18866824b0e8c09243fd8746165a12cc3a304b10ee61d18f8882070e8c081433d8746400a16bc3a31fbd03061d1855a81330e8c2ea404f890212a40278ecb0111013e36b816504c612dc02780c105ae1e040aa809885af05941ef84cf013225e44b6840f13de250a060c3b90bde3dac19e409985ae11f43648c7f188e2c0c719842901f605f43a78c7317d613dc75a90fd018231da027c6d71d92013c39886cd0d9d013e76486d701321b5c13184cf12c217ac0278ec902ca12dc3648c7f188e316c21480fb022a06e4639883f07fa0d440ff89bc8c7718ec4b747818ac215f471689671cee25ba36bc2630bfe1b5c16f8309022a1aaa39ec2eb11e11cee2be8b908e6705946244333861a0cca01cc2db00711cc60aa8b8a84c71204131443985d610e237bc57d0e651bce76484a689db12a4246808884c7098c21485ff0bf6172427682968daf0b7c5df46cd85ba0b6c49c45ab9ebe1d3223ec155187e2ab423e837114dd133e0aa87e284c71bcc8eb82630d9a3e048eb85ab099e124436b857d0e6638b42db89048daf248449a890d12323ba477b83e30dea175c8208d771ad230d436b90fd0f711b368eb826309521ac67c0808884c71bcc1318ec901f61cc4358816515d11ac639880fb0b561ac42be873320162ba2358c90d124223cc08c8c2b0d620b7c4e242639d92098a2a9c3a31e99098e37980fb04c605945748553013325b44bc89650132250a2a9c57d0d9a0594367855305b63ea412785b712b5098e26784a70de603ec39d80fd2226388c7d58e650bfe17ec2f590a7133a15e443c873d130e25e42078263193e05f437b473d8d9a15f42b0900a8e770b7c4e282c28e67242c73b891e8e6322a445a85b7116d1bde80c87451c8e1bdc8148e691dc2259a37bcee112d91bce75685c712c11b3e80c87451b1a394c8bb85e10b6e285a366c9771cee25aa17cc61b05f11b2616b87e88d6b1ad45f08c47032e2d9235acbe119311a667d4869885af3ea416b84f68d33093c16bc12b209604b204cc2d7013119e60a88b508ceb2e8c5a2465fa316445a0c4c16f0311174613f915a855f04d4157422b8b2608aa048c593012116de70685b71ca50f8601e83e08b8b0d2c40a42af840a0aba26cc24b11920b6449844d783423daa1d1d02f0cbe40bc2e285d109ae13641d185f88cbf10945684659886e19620f8ce9103e23a7231dce2f12d10ece2cc83b28817017c02c840a87d703a41f580a48c3f05947e58dda8c2f0b5c16e8962847708ec6f341eb990230dc6b08d3103d6344a305c65f1041173e7b581d68b873eb441044cd899a35922aac7a3054215522e0c2a1187508ce1e48ba4832308cc367418b97b606440c58b5c8b7f323c62b45b587923bc22d0c0ed04f5167e0778dd28a9f3d5c1eb454799ba1f74612431f863e153c2a38bb48b370e6c200424181fa09022c6c4690025161607692268587154c16145719f8a127a2a1c4130a850cf6839833d08b1081e10387f48aaf033c2c64555854a333a2a9c553232a31222a9c17102fa2c122a8c0db218d14fe876853e8a5314a44888c15054633422a7c61702ea312229fc6290a7e2c340bf8bb48a93352c59a817718f5151e0b88bae8a870c9c217454197be32140ba8d528a5b14b4688453d8c2610020b6caaf156a05b455e453796d6340c663825316ed14d63618b3c8a5b342c5bb8d070cb23152295d055167907be0f78ab88a532444150829f17f1148e28491208a43104421844dd80d242ba266c86b15e6303a0f7cab115522aec0f78ab68753083c1018bb686f3457c1bc83a889370d54746447f8a421e9a23dc0e51ba5105e6698d3b04a62dfa203d03b1fe50ffe1ae840887d703a444b43e7978e31740b98b1e87a70d7487443bf8c6e40321ddc49d1aa90ede2959176874b17a479c43878ade48da19fc51516650af61a082bc866f103c78741dd83ba3ac219ac40f10c50c8e70880c4862f103c20342cd80520cfa15ece85068502260448023038e3dca13bc48108de0b8c26883ff060e17fc86e82771e1614a2133c59322a907562c9826681331594112815703aa0dc404c86b4846315941378223048508a626a8ba081131fc40118229149e08c4044822900460af48968a4714b212440e391a513620cdc07f883b1fe6103c5878e4d13dd0af61188089004608a453689f10922071c15e83b7148d0af615e8a58811308a40118a4f01110b0e6498b2502de318a115c22b17750a7659d8d5302fe) (ReplayFast.packedGroup 6 0x1544683413b814a0dfc0a88cf9030a2c6c09d8c8d05a604fc32487bc82771b0458d80a5010633e40ff818516ee04ec6468477181204d407c8189209e19ac3d1418988ee302409a80cb00de01ac03981891a220d5c1a783551a32341c6898689198e0a8c85a83b11e5e110468b41898312341c1c98d1483131e04374413b96ee076c58d80a506fe020c67c81ff00d60614398813f0312413435983b107ca0ffc68840a5810633e40358073030a1cc40d38b770276029420183c11a2d0296646813f02a207fc0358d11035202946468b1b05a61a0a10ecc090896345a09dc1a716ee076c23b8c0901f204ec7d98b1a827733e410e813b1a210876065802d19f211dc604813503fe06140d486330cca1e8a0d4c34f0351069e0418cf903fe06143988fa90c022c6c688802d0ee2069c64684771812340c01f813501f22f6433590c70e3206a668383551a2a108c68941a781061cc43008d111f522c6c0ff8d170352302437090c08107061468581a7043a31541a98c8d19f211dc60480f90c8219ac32b86351636345404191f116ee430c68846359a2a087462a802d19f2342c1a98c8d08ee302407c86410cd604d40d3806b00e61cc431a87710196100c5bb83c91a2d18d602181ff0e320d2c31a464188ee30240c287a286a70874685804319f207fc0c2813f06a62c6c766802d01a619045a38d108c830614039806b03fe33e468581a7043a31541a98b1b1d9a34543208b770e62438468b464181a600b409f87350c82344239ac3490d051906021873108060ec47df86550c8221ec31ac3471a26108c6834353834e01ac052421d9a2a08740d38d0b00d63f341a9879319190d4e6048185160e0d4c21b8d13084a2f0c442906286a733e4604813503fe340c58390970c69087623b8734834f3454685804319f207fc0c28353163600b40d38c8d08ee302409a821d1a221dc41a487190f2619ac62a80f90f472f64681421d99f2069c6468477181204d41a98b1b06fe342c1c98d07043a032c3608b768f27067c68b41a786a62c6c1bf8d0b19f207fc09f80d3034e34441c988191a0d069e6858043030a0d243598ff518aa19443c99095034e2dda3c9c1a709650d4e1bf8d0b19f20e6c1d08d111a0e1e4c1a98c8c8f27342c67c8477181204d410e86c110ad1dfe25986c1834a345a1a9c13f01b608760ff8818834f069c68b413b82761e4c58d413b80de1cc4776835308ee302409a806f00e603bc0c286c11a3208743448cb1198e0a8c3bf8c5501f2046c33686a302762f0c2148d148eff061423b87a318111b060c2802d03fe11dc3d68c55033a2ddc06586c108ee302401f84270efe344a1a9cd070f0234643d38353005a11dc604813503fe00fc3d68c55033a2ddc58380cb1bcd1eb60c28477181203e460492151a051e9e03787311dd91e0603787311dda01bc03980ef0d12331c23b8c09030a1e0407c8c550f4706745bb800b1a051e060c28477181201bc03980ef0d12331c151813503fe426223bc73108ee344407787808f2747c468a44778e6211dc3c0c8551a2d11de3c08d0301fe31540a3873100da038407381c50f262ddc58d8477032e26fc7e44793876212cc68b8fd9089647e23c0cf6b0346345a3a1c36b0d1103fe07f819b1ea11cc639887359d3e3232398cd170972345238bc3c11e5d1bde33f865d1fad1ba61a98d188dc30d541a4834f1a26342c68383d108823cba36bc0f51fba4712369c22304de2992367c5911c72030471b86e88d530bac2f086a88d5f072c0e4807484c7098c268469d9b9e074c6f591548d0b03e4152811a8d0701e401e80d3005a0f8434146758b32164c6f145b583320a946d890848b3b0db48dd80748b2f2dc41518b528b1f121c6bd451384fe089c39c85b102b21d0c6fd87450d5e1824719852f1ce1040e0818dde896b3cf42c78512809f12e425a804e847f15bc7869111047d15de0238ed28adb165c29fc5e90bda128229ed16107f5126624684990fe22a8424b82b50ada24a42ce853d0a7d15b624684990fe224a451a8aa1056a16747b0453f937638ac4e740a981521fc453a441781fa187a054c4170ada29dc81480131ef2372429f896914de27dc054856d14ee3a0c53984171096285c52282f303d22da42da8faf073213422b6ca170a7e25a44838f8f0eae389c88a453f882e12a4044890689930e642644417920e1fc453a853f082e29044da853d85b6371c11291eb058238cc36944178fe2121c483853d14ea297c16f82811ec627dc4da82dd1a9e069c8f384168a7f241c0a8815714be290229ec7ef0fe2121c29cc4a11b0511ae2f683b885df0bbc13ec27d11c21b846cd8ec911ad0bbe3f888de84fb11ac17788d90a72235c31688d5119e179c13e4539a2c211ae45182ef11b20fec31388d50aee234437083e902ca14fc7758c7b0a7a237a1fdc0131ee10bbe7c088d705de228c46886e10a72233a177c2ef08d6235a177c2ef23aa2382177c5df11a215dc37088cf05de09fc1fd849111aa103c8cc87590e6a44ec26988dd1e62236a1fdc1c70ed60fec6e0446b8ed612340e3846b08430fec265427d86e6235c2f4801307d23a0c2fb88dd0a2a09f2123c56115f9002e1508135048e094c34e86650d0a002c44c42958ba6108414a453f82ae0564451400981a20ed400444d5a41a483a241c4b50731))) (q (ReplayFast.packedGroup 6 0x1e7c3ce80c70f290d86011803686b715f44ea4357809601240238c0319c610dc67643539b0247d46ba43479b6e18721a1ccd50546347a19bc04b008e2f42152c04b008a1f42134c2a504d24212199c7f110350cc6918878707f90c6e2478ba2862f01140238b5885f7092c40281e90fcd0b4e02580450a9e127a10ec21d1a1109f613e87f10f1509f613e87910afa15848058a5f0eda1dd413e87910afa20dc3b442cd88ce15da157c1851d8509f6249878300b2012402f91d70efa37243b6827d03d23b7c2ca877908120fa4674423f8ade1d4c13e423b8afe46c2115c5e50b0d0416082872d02c108765ba83b51a1d07ee022804b17461bbc20541f985b646d480641ed8bce0cda0efc6972295077614d83b883a30d047f285f6835312e424141a78d5a1d6c2dc41718b32380209fc20f0426169209ccc7b1a9615240b88fb31945048664d8abf18e1040e0709226812f040c2238f5a806f254c45787f112f60484110895f012e00da090c7f112a625f42f0897b12fa15f4090861d0eae389c3d084a11c3e395c2f681510f6e0b542834121915e1fc44bd812112be0b6c09c894703ba254a09cc8af0fe225ec090895f05b624f46e4897d0afa460c4a9412182423de44be4121927a3d8c4a3826f04461fc44bd88af05ba02ec0ef877b047e1a342d689531b1a461205dc2df05020a4a050c371062d025e4af895301760b9c6e4894680f306642ab400196fa00045a0804716a604fc024859710a604d45b88205212d000604b813f0092011c2cb8b71040a2d4c09a804b171e016400c81db0142069c1bf81a90cda1af408f8121000200340c2863f063601e45c68b67216e04e20d4c049008e165c5b8820516a604d483b40978092011c2cb8b71040a2d4c0258b8f03b62b8401681a714ae1db404b87be834f0d1c1a58b8d084e2e5a09fc049008e2d4c0258b8f086e2e5c5b882af0d3e19744108b41084a2e6a041c355028618fa03cc14b01ce07342408b9a80073a7c6468477181201e40018c55032a340a001ce9f191a000c0b280831ec620e2041ce9f191a11dc604807916ee066468140799d3e323423b8c09027e344c09b803f00061cc40d48bc302962cc49138eed16360324688802d06aa01e467d8cf9160e0a4411d40798e62000c74f8c8d03522f0c5988b1b05aa01e40bb841718a901e639880031d3e32340d48bc316622c6c91380e116ee01e409f8d1302963bb46888355005a11dc6048137115e15341f08d1519f2064410981d31a32069c3298e97213e020a0d4ce9f191a11dc60480f519f2340c2e18bd8834f01e4841884d1a160924291413f9d3e323423b8c0900061cc40a78d1519f23bb40e68d1101c2039c5bb8b1b084a2f0c07a8d0317b219ac32b9095027e345a0c4c6f710bd04fe001873107624394259413ba1ba15b2057c503079e3f92052c68120c1020e2148d0680a710d459b400380060c1a007c65d0cfe217a001c18508ee302468b819f18aa340c07c80030caa19a40524003830a11dc6048d17034a067c62a8d03001e000c66380531a262ddc12980810e622b8c05780c910ae0ec46ce8d1080a70a945bb8253086a04dc21b86851a1619b4335868b0cae2b8c029885703da344427c90f88007003c21a84771812345c0cf8c5501f206945bb803f000606140248083027e00a40e7822b03a6185465883430062342c21b8d1302760e2209fc04900060e240418249001e11dc6048d17033e31540d28b77007e061409f8d13086e342c1ae836106b6344468c8d0710ae00cc571865521e633e209fcd17034a000c0cf8c5516ee340c1b4836506be34446838d0b061a42c4198413b81020da41b28d111a0e430c1868f088107020c689814f0092345c68181a516ee067c62a800303f613e40e28389174e0da41b28d0b1a22341c18683308107345c0cf8c5508ee302407c8d03030a020c33580a597b233e2041c00f086a11dc60484371a16020c68c8d17034a000c09d835d1a22215c052413b80920e22041c3610a461424166400f9a2e067c62a81a516ee020423b8c0901f2340c0c280831a2601943358657001e344442b90c3210a2b8c0568d0b198e09241d888331a2e067c62a818508ee302407c80831a2601943358657034a2ddc0078d1110ae340c0409085198e2b8c1248d19014b3a8c7ea8cb0801f061423b8c091a2e067c62a80f90106344c032866b0d7206945bb8081007e000c052834506d60d8c1ae8d071a1600cc1868333001e13e40e881cf03f1029668b80ef030a11dc604819f18aa03e40418d13026e340c0d28b770006070c1c485bb198e098412982a50ed6055c17d408388ee302468b819f1a0606945bb8003030a053c052813b01de020a09dc1851a2e067c0d280a5000604ec02583888277345c0d28d1110ae11dc604819f16ee0614685852d0efe0d2438e8427178502961b4836506be14b2041c5bb00ea331c130825323f9000e18380030f263152001c003191a11dc60480f919f207fc0c28c09026a340c583909717b1000e09d80a500060e6c68a4003834e2ddc06681db19f204fc09d80a502a2020c0ff87311a22000c01184350352345452683a10312109410e40039a220dfc0ff84ab1a2a344c1d08d07069e10940018bc2843b1bac6898d0508c106a621a80cd1d4a08720d3c6c3027506261cd83a11a22) (q (ReplayFast.packedGroup 6 0xb2447d82e5106e2312164c31b05f60b2218dc22112510bee2f68006847b1864242858d1bc1072e17d837f06660c7c199837f063611bc26584c7039608f218dc331066a0ccc18d82fb0de611bc2b1848d12423ba437a86cb0d7e0e0c18c842b07d6432a19ac3351f020cca19ac33308de1fc418d82fb0ac60cd448f8ee519421d6c49886bf0bd6169a19bc74d0eb61dda19ace2f06350cc62c685e90bee0cc43f8831b0ac6145489f87271bfa372417788f11cde3a0c49843319ef2163418d82fb0ac60ccc38a8515227e1c9471386c706610cce3f882fb06fe10042c7433186de06a4811840d08f10c7e18f81a91af908f6202823d06d62f3218fc4010a160aba18dc2f90b6e09ec48c42fb87c60bec48c837f23ae114a182ce471dd10bee1f1881f121e0dfc7c0845285f31fc448b42e58fe2249a169c3a3078e166a049c9031d6a1d2c2eb84d3081e024c47942cd859a0fec49042cd8afa23e43f8891f118620dc47442cb84223e62157c4c502710a96244919c81331054144809885070fa42ee870283bb077447c427d84f627cc13e89eb05061fc44f885611c5a27a424b841108d2113c45c9031049509f613e82ef04f627cc2ef83351f76262a141c7f113e209ec4f98283071a29aa141c94504f60be44f9427d8fe227c213dc5e90b1a17ea114c40f045107463f8890a820b041445b87f1116a07443a28d8d1c1222920e8c105116e15842be81d12032401c70882d50b6216b44588e311e7639540a887231142145416c8385114e098e72782ee83a3041445b90111151041608281d1092a0fea0e8c263115a074445587f1116a398428a86f51c661c4c3a787371c2222cc28e88b084c71fc445a85f11156371417780b1114107460e885ef1159074608284350e2a127a082cf3d11663b2445685e91b76074437888aa8003000408241a9800206a2129c0010b390916000848283f70004210416b8002098a0b4c0010d5d001e000800682c70004264404f8002013a09cc0010731048e00085428213000423f40c780020e22055c001021101fe00082ca80eb0004122405f80020a0a02ec00113b5016e00083cc80b30004091404b8002203a024c0010d55011e0008e62808b000458a402b80022c4200dc00108250066000802a8023000403a400b8fe2255a000c0450096006400083d5055e00443ce800b008a012c00c800107aa115415781fb06c235f430988448017002c022804b003200041ea845504fa004442d886d10d20ae416e87cc8023000400c83648003016c008819f04fa006c22a82af06c2006402580450002184c1728f8d02721f0c42240018002002e22a83fa800309f400d8011036a1154157836100161584000804705b64034258874507d2202c6c68e8110d9011e02c8455055e006c1b080190092011c402805f104d000600080590036115400c804b008a0a9424383750f1a0f5c2bc805d105605ac17d835680bb004413e84550092011416d900d04a61d1417e8d8d000601fc5b588008017016c00d805908aa0abc1b0889f107602ac2be83e08003011400082af0092011c6b28cf11876002c69a401180b2004402d405980b201740b1827b0d62031c02d416380b6006c22a8049066248e424e40c7833e297a055c0190092011c3f8833310d2017e1f4889280b71fc4157845500360d8402f84930f5202ac3ce859500b502ae15784550f3e006402587c880bf115400d84a080b7016c00d845500320b4c243405b88aa0abc00d879f00321c4400983368037115400c82af04fa016c02c805d00be006c0b187610f3e1ecc249831b0f521e7405587990662031a0b1c4ed04f9006e13e84ed08aa0064157804b008a1e7c2be85df00361e7430e8e770eb61e6c38591a3090244a43c68e4906321ea43d284e10bae409c3d7401b88aa186c1d884a680331fc400c401180b60164022804700ba017c00881aa80330abc0b48305059a006400d81630926123c063416382d20c14166801b055e00643ca8049008a2dac1b3401b855e1ebc2b0805b00b2017402f848b09121ecc716879c80330b3415783050f5e05a402d805900ba017c00c848b09121ecc390879c80330abc182801904fa006c022804904c209b40b18169059a12ec25b879f06ce0e6c19881570f310b3618282af0f5e016c02e805900be0c7c3d9857d02d21c843ce83f70f3639dc166879e86cf0abc02d805d00b2017c18287b30f3e177c3d7856107be0d6a18fcf7b09260abc1828dbb1dfa031a182c16903f709f427681c7223d05a602c805f08120c140fd8169113e15f441d831f08160dd4025804507c236fc81b815106cd0f8613e84970e8e21f20b4c27d060a0f840b482dd0f890f8613e82db02d30c1418f8561003600640b4805900be10241ef82af206e461c24b81b509620d8218fc05900be102418281fb07be0abc13e805b0092011402e87af0f661e642b0857d05b61d4c5bc916b0f2907ee157827d0c5a07ec24a87af0f321e7c2b090471bde4032182c2df00b2017c204831f04fa0c1418b431f80b601640258045039a3d0c4098a5e860b0164025804500ba3d0c7b18a5f04f637749038304862f0c7c07142af855e0c5a1e7c19917d50e6e025804718fa31d421b8be886e312f42618d8284a7011c02480450a521f840008d4104a633521b2c04b008a1442063c7970f52) (ReplayFast.packedGroup 6 0x540528d46802b000c87c80150422080c6ab850919a9005601380151835015e0298d53084a003476b8d4d0852350c1a88c93164a034c0db8d55004e306c099803f01e2056c21b8d4707820d74555833b0806355c1858d1f06fe084c02b415b80a62c9403c8c6300f6324c0138c1b030e03e4161832f0cce19cc0ad82b50599014e592807918c6324c0138c1b030e0b0c069813300a501e66a98425001a3b5c2148d431a9a2c940db8d55004e324c4018b83020e06e47648027183604cc03c41b9804e306c1e090d3037101e60138c1b077635042038e8321f2351c0ba8aab240a000c03c8cd483730ec41e090950c96351a006cd530852350c59281b71aaa009c006837f0702352c0dc8803020e00dc5cc8360837306dc161801c801b354c59280271836324c099800d22ae318a006c4251a9a10a46a18351036e35540138c1b192604cc401810706c210d400690ac836f35541228d52831b1c5c6a1400d801a3aa20bfc0db02fe352a0b6c0d302da2c920bfc0d3019a057c5928b8307ee3ea20afcac501b2034c0668cfb164a2e0c7d49055071e0e7412c4027804e35520a3c2ab18c504468f882aa81e7130c6a940278606068c22183030346009c0798b250196035c06a8b831a9633ec1e4825f097e15c42514027804e2c94079c303031a354a013cd1f1a9a050c0dc81b718c60c0c0a381a302fe351c22581111fb219dc01380f317963f3c6a580df0702350c0af816120b905fe68f8d4d02860d2c016804302fe1c6433081b918c60c0c0d18fd11ed62f2a0bfc1b918c601ec0db8d1f0606051c107821302c233ec6ab817f0092352a0dcc0ff060506de18181a31ed62f2c631854105560636073884e82ff193c6a141619a3e082c0b08cb882fb3b5c8f88d5282230d540888fcf1a9505d66a190fd007e355c6a18437026e0d34224817519f60d340168b4906fa13e427d8519076233547cc906901962e0a0bac34d005a03541654173826a347a0b6c0db019a354c6a590591705058668f8205042633543478d5682bf010c0ed906b1a8d048e84a8b82822b13ac8f2411186960d446a383111a85037e43a8fd0813b395408a8327013a172c217836d0c06152c302857509e239246d4837520e611cc091801122be032407380e901be0f5c1ec90a70942009c3a481851b9e04a40f7816d02222aba04ec09d064e045423987da813b0c9c2ba8e5509e20274091c36b07f2004204ec575064e13c472a915f013a1494383409d9caa1494193857522be36a40f1811509e23954008914f013a048c00d85f5099e0c2208ac575064e13c472a815f06d60fe408a801082bf0c9c6d4857522be045472a829102be03a407382910611057e361821f060104ee1cb8fb2825f4184337843716910496230843506c1020e18883c3072a42ac28481d90626030203fc4c3242100ae10b802a80df01bc64d803d1ed601bc03f8037024a063409782fb006e1f04041412f81fa09040b0808b15b504964148af481072f543618b2c80ff01bc7b5803d006e007403f8083024a109464d802d037206dc5ea8d5f1a4604ec097820f040a340466d825b1e3d04ee1aa834b1aba223c6ad412f807e0cc43ec41259ac6020e01e8f6b00de00dc04180fd1cca1f92041c0fd0c3e109409d407f803a2fbc0be8c151842109409d8c2280df3dac59892270b0a0324077807f005a01bc6118d23026a34041078d5d007e0acc35086a3218e020c6af84271ab101fe57a8b17163a2ca401f8135041e0acc35086a5218e1bb459387cb084e2caa037c03d0a7e01fc0b2403d806e04bc01e806f17ca00fc0928b31244e161457f80c901de0384628802d04aa057c567813706aa05cc21a8643041e315a0b9c037024a1f04172415fa44e03842128544824b01bc01b81250d862fb476487c0824b04bc0378be5175204c4017803f007a007457f817f18be31b417e8c5718a2083c06a812501c2484463585ff02be319c0b98c4f0546379c1aa835118d231941c9860082e73b246ec415f826200bc01f834b23fd0496164806f807a00dc1138124807b04bc01b8227003a31040dc81b702e63dac5d4815f0db600bc3618b550d6a00f476484430d3204ac0968b61074201bc0348025003e31943648ee706a237ac62883a91d1905ce00e8037188206dc0dc89cb049e2f943618aff02be00b40be8c5f18da16fc0ba8173068a08cc212886106aa32920bac20b0522312a0b9c03f1bce04643218425194904be01b812f003a0c6c0af8f6b1936061c0b78af4825f0c6c01b8227025e04960a38124825f391401b801d0592038491381cd242204bc43b823316be0c7c01f817315d62c74595802f02ea0d5413582fd162e083c06e833113c505ce01f802d02ee05cc06b826b179e2f1417e8355177a3a6c10783318232190a18fcb9f02e62bd218dc31b006e1b0c7aa8e450e0e051c5ac431b806e1b0c1278ec90256137409642278c0a089a172cf6b1396489c0708bec85932d6401b42278f622aca10cc7eb13d9007618f831b22c20cc408282c911f60074177822706360b9447585d10d5a1c4c16a831f0be23dc42fc82190a2a12d4737892485cb0414198801d05de0b2447d838b1cf21d4480c82e4803b0b2417285610fe2283c2de831b063e18bc19885f10c0636f400e83b886630b243db431f87f60c6e47589290afa)))) (q (q (ReplayFast.packedGroup 6 0xa421a8d55005a0d840d4854121a20a72016c00d004e041c071824506c100ae01580091a9a009c60d800d179604c423086e70cba4422015c0091a9a009c60d800d179603d4098835506a20d641a58d4b1a86355c6a38d1f0056170c08f402b804e306c56282a301063352014c029001235340138c1b001a2f2c07a8131158a04f4086835506a20d641a5865b1a96350c6ab8d470cca214c0418342805300246a68027183600345e580f5026200fc21a8d55086e351c0868661005241f4833818d1a9500a60138c1b001a2f2c07a8131021a198c37680091a9a0154232401783323502004c027183600345e580f5001212a400b8c9302fe00a48368009002e003407181a91aa900a600b8c93004e014c60d401781e600266aa800d005200240cf90db02c900260148009002e352c0138c1b001a2f2c07a8131005e324c0158185020e3c7c789804d00060f440868d470cc21ffc1018209016500ae00b8d4b1926036c0148009001a00ac31480e30d86108c5c18d43004e306c0068bcb026200fc6a084071042196c33086510cca431c13481ff019900ae00b8d4b1926036c0164029802e352c0138c1b001a2f2c63180291926036c38f402998c6002400b8d4b004e306c0068bcb026200fc0a7802900ae150415580e7084607340158d43034a0d3c5c18d4104a602042da88211aae33543308067014d015e6318027183600345e580f502620434831865b0ca219c408281a517063504040805b05ce3272014c0270052306a004c0271836015c0a78009030a01ac631819315862e0a035c00900ae053c6a980271836442c6a080e103322e0a004c057001201ac0cf810480d7009c60d800d179603d40988009021a196c3288057029e092400b8d4b18c6016c5c180e12451016e0688ae28013015c12480171a9600345e580271836002463185410556039c03f802b034a2e0c3058ae28013015c0a780171a96067c0e680e100d600245c14057802e352c0138c1b001a2f2c07a81311926036c38f8c6300ae041c0078629010a049c3a4805a80d7059439584a080af009c60d800d1796324c06d80f5026201340078053831e3502026c00d00671b0c314402b81ae034459286c3170500260138c1b001a2f2c07a8131086a110408e8d470cd60d2400440178056318c0198c93002e3502019c02b18c6354c8f88b250092009c60d800d179603d40988187021a3e8432d837f0ca200ca00bc36901de053c00881ff004e306c0068bcb0262347c00b82a1212d0126631800d179604442a0403386d21cfc2008b4b164a0ec4091402b8fe2355478280272426324c083802b1aa500b60138c1b001a06245e5400f801e0432015c00d179643b42438b2506fe221c59c400d801a00540298c62802b009c60d8015005306546a04015804e306c07c8029002a05cc08d802b0601005600680151a96009c60d8d4d20c235546a384bf0b3d00ae00a8d4b001a009c60d836900560d0a014c66d0d4600a46a6800d002a352c077814b06d200440ff8027183605cc68f82b105423502014c00d002a352c0778029170601ec6a94029804e306c07c800d002a352c0408029009a032c0678b2519f600b409d8d42805b00546a5800d029601246ab866d0d46199c0138c1b005a335468f82a3221900b600680151a9603bc0a58027183600fc562887f042e0d746a3830d025e18c427c81cf03ee097412b82d721f500a60408027183604dc33586570cce03e400680151a9603bc0a5803f15c609240148cfb0092355c7518cb9043600441b1835d1a86351c019830d025e081c31884f919aa073c0fb4029804e306c09b8657001a00546a580ef029600fc8408cd50e86355c1ac821120ce413c6a1881d1649005600a805718c601e4064800d01da000c0708b8301ce2c9401680c31a9a0d5405283b100da0ed46a3833b0052009c60d819300d602b45719081049203360fa8cd4815b003403c80e7164a005402b8c63019203b400180e1170600b40618d4d06aa02941d883b51a8e3cbc6a1838100da0cec18586550d6e1112052c0271836064c07c907f0caa19a487b90610422080c6a38d571bb2335203cc0c3001a354c03c80d880f7034c6aa40799a9a0d540138c1b007e029409b80ad164a3fd432880d700ae318c03d8d53002a00340c98078815b02940068d531a9a0d540138c1b026e015c6318015007e10a46a180330d862e0c0c9808101a218cc3288079815a35541f48078814b354c6a6805718c600340a58027183607fc2148d43019a355c5738d47014a03666aa8b8301a7069483c40cd8426347a052c1930cb1021e1068d5680f306a4011907880af0034029c053082d005600a8417001a0054029c19f1aa900566aa800d00a6318c00a8d43004e306c07c80c31a9a0d4409b843500ae3e6c0324057801a009c60d81850326489c0708b8280a712e46a9400d801a030c6a6400d801a350c00ac4291aa500366498d5500ae014c67d8015001a347a02bc0db019a352c5c183c902bd003600680e9158a084c10582051aae32e466a81d30a0a021c6c540539926036400a820f1a3d005622d800d036e35540be80271836324c099803f20ce1bac1a880330b8a04946a381850be6041a006cd55004e306c6498133164a034c6a98425085235346a18351001a3b5c03c8c63058603e40c3805300ae) (q (ReplayFast.packedGroup 6 0x116c7138f291cc2230a02cc087119a180c01383750b2a02342ba832700b227f2046c087119a022c01387f11196023428a89d30a1a44e47c880132079023606288cd0c5a1c2418c858d1e521fba045c087119a022c81488c08117021c46683b10116023472a85151e824754403408d8116021c46683b123aa3a0c4e988068117021c31588cc810f184c46583af010e01e471688c0810f031430988cb0bae1f4c2b940838c26232a02cc0eb0759009e0418059004e0ad414d860508d62484043870f1c4e157c61f408780b2020c4798027056a0a6c302846b1ec60b7c86d80bb05de0a542ea85eb126605048878079125d020e110802781060b342078485004e24044658225010e041439c88f0810f01642428027126a020c16689011196089431689171cc21bd41b983af0afe36948ac892d1e8224c2041c485004e016449a84691ee1009e04384691ee2020c0138059090a47dc46689190ade08941b9857f1f7216ac76e4087804e016424282cd07f647dc46683871231020e02c808192060fec2f48603086a0772013c059010223343168105117a372417780270a2622ea040c08111c6016403c80830bae020416c88590e8a391c6de8ed1020a18b447940839e2a24ba040c07900b2020449788fd0c5a1d04082408180b201e424285d701060bbc0408f151205020e6e491f71d92024c490408184460b6413f82e70acd016602c80810106178404388bd0ade38b447b8079010a23f2043c0830102022c39088c100f2021c062408b81061784040856f1c5a022c7a08e5500f214542be89151c62115c417815105aa098a045c081010615bc0438e2d12260bec48e82b905aa02ec81d8f631faa47941778439058e38fc49581df0eb5021e2f080858bae15ca041c08101060bbc0428605117602c4473807911da175c7088d9b0e8a23a46c6846b1cda0a1c79288ee810b0164471408380b23d8c4714081890a01644808f63090a232c0408a6b0eb60bbc2c58083123e474c71489170a5e23c434b914b126217ac2c886d28107121402c82fb120102062428059120223c47b1843880b3121402c88cb00f6020453587571b46439c4784081890a016439e407b85aa00b202cc2b5090a01ec02c82eb01020b644d38a6b0eae18dc03c832281030bac13f85e10641016603d82b5090a13f408288e7117600bc11f8fb905721d141668d8d00b239b4477407b890a01ec15a802f0d4d01ee2c482b5106e3a043ab86a70c6e181c1918f411caa136428a85610506014400e8f81059901e67a0809c80ef1d14723904680db4844183405583e22eaa017c02f00a901ae10a869c80cf107c2a9406586ee407202fc6050131016e2e682ce80af11a4227404b89820aba016c02d0601006e00d805e805b0024181402b88e211cc0084009805600b43f88008805b0bf47b182810c4a1682004c04b05fa002401688f30fe2015401688bb11e215bc52f8f6302a20bbc2c58e3080ab238c47882d91175012e17e8009005a00be01782db231d00be4c982dd142500b601782fd005a0a4c029804b007d014e3ea8d8a809b1f7c6b3404b9d924102024cd650b8234d201fc5550a8d00a61778439005100ce0d18d66805f0bf4162804b177d00ae2f4802b1ee100b614585c90057012c2fc402985ce240a013c2ef020a0bb417988e2802b11d400a40178c2e250200ac5250bfd003e3618c85075624fc59d8177002a135c17e8314801b0db43444001800200240b68c928013000456280091706034406580cf1a962c9467d8d55097e0b4c6a940098d86000459280d71a9635540d283c9097e39145d24001804e306c0068bcb01ea04c408780091a9a009c60d8001086e351c21a800f1a9635541aa800d179604c4017803f158a198438c8d1f0dae081410782131972335467d8d5703a6142429180af022a0f2c12b80c08003009c60d800d179604c407a80091a9a003c6a5835500022e0c23186e50cca005c032400f9aaa00040138c1b001a2f2c07a81310052324c0838317001d00a601484a90056167c6a3402b805600a425480091a9a009c60d800d179604c401f834b086e00cc0b08d4308020dfc22683da8057009c0048d4d183600ac6a38437076200345e5802d026200fc01981611a8611241be4033805e3e62016c0091a9a0d2c6a3802b87823552000cd55005212a40048d4d00020d141aa82331a95000601480090056351c0168d4b1dae0694019808b1072059471180011e2d00ce63186c3164a00cc0068bcb004e306c0b087ba805b00246a68027183610dc2548f050792318c01681a51f8608cc592836306d605d2016c00d1796009c60d8c93062e0132015c029001200345e58027183600ac016804919263b5c7828c63009b061c7e34049805200ac1e884a901c242e40d2868722d2023c5928faf18c6023423d8027183600345e580f5026200fc5628d4b1aa600cc33a80c1073e0ca427484ef010e4172019c027183600345e581311a860e0406f402d80560f4425480091a9a009c60d800d179603d4098843520d6350c08686610c9a1aec0168d4b1dae42e40d29169164a01dc84f402d81ca0d7485d840306160dfc222402b801201240268ed6805300246a6800d004e306c014802b1aaa10dc6a3802d006601360068bcb21721a1c0a340499e0a0122016c0271706306c00b800d0056) (ReplayFast.packedGroup 6 0x9d48d5802f112205ca014c0c511e6004401482e9020a071c237827703f6243424881ca81bb0414423812e818b10d41fd4081818a405402c4011856e004400e80810311021e2f581090bf10206008801d08de004400e818b059a02043b9876f010e06d40e381c90012238c09581050232304c36a80031046050c10780dd0935062e0088f8100390206008801d2052240c15b83f70b6e23d2008c081056e158491582b70316092c2ee818d1c1e00420c5c18b11fa15f47a085eb0a3a23d47c883ed059a177c8ed8346831b062c03c88fc83170adc2eb922d0ae5062647b872123ae240a0c3c159020905fe2dc8e731b4d039671386371bed011602283068033174c14482d10031038e6e5803e810b007408e8561010a18243a686bf1e82395428a811d003a2ccc04e8918810b395428a811d0b623d0404e89191cd2417c5994011941609ec52480e50bc200440428a4280233cc44d281870a2a149c292827b1492092c417827d134a00440bf8044802309ec524824b01ca20bc13e856f0b06038c30a895b1f1e0bdc3ad8fbd23e61afc19581e70b460f7c1d980b5002205fe236817e830f17bc0bfc0a901df09ec52480e522ee1d5c31b8fbb11e903b614291e281c728fc47a827b1492039435380e505ba269203fc6c30b9d019e22e845f1bcd0006212807f01ce03bc21383a701da05fc03384f515a60a342ad8001046e22fc4d282db01c505fe03f846f084a07142f4853882fb2704266878f1319023600380d50d5203aa03fc42500fe1c04046408f904a023a046c07f0026002418a407f80fe02349084035a07607d40be8d3d1a0200d45968239000d05f60be817f1832301c6008c1104720a7c003417f83322dd45bd8b8104720a84003417d95ee066456f40178d9a005a0bbd033051d05d63f8920282ab1fc40aa40178fe2005a0b9c7f109b105b63f88bb882d71fc455240558fe201520b4c7f1075d058e3f8876282c31fc48a9415f8fe21e120adc7f11425051e3f88a2a82831fc44bb413d8fe225c209dc7f1129104ce3f88a5882631fc4465412f8fe223c2093c7f1126104963f8878882471fc451941218fe22a8208fc7f1130d04763f8893482371fc44f241158fe228f2088c7f112c5043e3f88982821b1fc450441078fe229b207ac7f1154d03ce3f88a8881e31fc453e40eb8fe22762074c7f112d503963f88a4681c71fc44dc40df8fe2263a06dc7f1138d03663f8894081af1fc44e640d58fe226c2069c7f112fd03463f8892c819f053c00640cb841e082465b40c38fe244c2059d0d5001d029e0078620810738cc3a780579f76250a027c00f0a8900560048536800f1fc4003899b002a015c4cb83f7132a013c4d185b71341015e3f889a1009e1c844d1402f800e3c0c4cd40158fe22684003899b005e1d5c31b8e11018a3c0c0418015018500be02789a3005e45dc4cc402f80ae1d5c31b85ed005d015e3f8804f1346015c003899b1342158471689970166267c2ee89891f4e033436c40578fe2268402789a30ac2001c4cd80a7133238b44cb8057133e17742f691d1005f1fc44d090190822154c01740a78fe2268405387570c6e40647b1802e814f013c8bb89a280af0a9471c8339091207ca027c8bb019a1fc4003899b1326475449b805713123bf4027889480af1fc406589a0800f033c3f889a11346001c06987451c22031449b84fd132603444cc8057132e029c2db899481a71fc44d089371c8e445445d40a786ea18142ba809d08fa1b3a02bc7f10e422682003c7f11346268406889990b6e0cdc39089950e26265c24b841100f2029c02b8007065640144cf40d18fe2268c4d08bad1b36265c2eb80c50b6e01e44ca40cf9e2a14f44cb83e9126e033c3a786391d0e22ea067c7f11342158445d900d0442264a066c2df0059016602c88be81970b6c6c740c38a4e05a2060cf63129500ee306860f0b6216cc298803b058102c61b580ef0021023e3c784cd13bd016e33c8bed079e2d6a019c5db1ca5009e3f88027090d004e76481a10012004c13080330336068c0e181c501620bbc094801f2082027c59e40138342068c0e3800903863b24820812900b6009414b82151faa37a46e781e5018e075428f83250ab2023c57740078186030451780071476032c0098627143e0dcc1f486c511d9032e0038f711475030e0608a2f000e28ec4aa8f1522c2287c7418a2700260fa451b8373074a0702060c007147603048ea89548183001c51d862b1d0640a45138a37143e1b8c28a8714800f001c3a288ed0fe20302003c8ed0186391c3f885ed1472001c3118a108187289c8bb87570fe218dc060ca391f760312059c489067211a479283d508a23ffc0b140b184a22dbc1268b74815f062c09040ad9ed62872053c49708b102960048002813307d46f58e00812730e467782a31a65023e1e983dd0801022e0458431082a14846ea92350866023c07785f90d2600aa047c009029e023c1d390d102520c52047cfb30e020eaa046c4bd1b05022e219842d08de1fbc29c408782721342041c46f02d5018606e80d51669016604388cd0116007402c88c1011a03140478319010603142eb870900c214548ec89d2811f230400e80270c26232c2eb8645048e116c79488c2811b0164460808b003a021c4668027064e395428a823d11960ebc59983f50e4a))) (q (ReplayFast.packedGroup 6 0x3ad43a686bf047602140a28959001209b400a82df12c900564a182d500da3cc44c08eb50e8a36f43a68691056a3ac41128d911296090c0a880291eea011404a814d03ad002e7bc80151d92002c07d80091c3204b400f8d831dce1fa4013400b802a3b2400482d51e22013400589590572254200ac009002a06b487781b11b06009c16f817901fa08d200acec9001200546c1802721de41040bc4015802a00240d7801b029215a400c807080373b240949041003e040400481af1d9200ac1de8f9f1dce006a015c7fb0f8d006e0eb802e802b3b240118014803302f44064015801200dc20c8e191e210036234800c801f065461e400d801a00bc00090da801b0dc40078113001a003c00c80130002071401a814f036614ac05b808706822cfc3d5841b005601940f0801a801b000400c81c5002600340c28014801f000400c81c5002600340c2800f002b067c0ce80090009003e00c8001002a003c00c800106e2008c01a8009002a02e40d281c5002600348b2862d21b6116c0da802b0836108c0f080ed00ea2cfc1e283790aba01540ae8b0110ed015613e84af10ee1bfc1df8054802b0714009800d0012459431690db002a014613e803f13ce046c0ab8b8a806b014400c8001038a00d40048013001a45941b8818514620174007817c80bb07141b88a3100020024009800d22ca06140ce817c80a30dc4147403580320714000800d00560064000837100e6014401a81c5237e004c004828f10a202cc24e808e80a300640e2800106e200240068261034a3ea40ce8050801b053c006805d00d608545d3405d845e0a5a01acdc900320dc40e291bf002607140c2837100123de42f481a50bf20a3c067817c803300641b887c080330dc40a781cd01ce038477680010102006401a85eb0b22017c1ec887306ea014614787aa806b053c77681cd01c20f54722800106f603dc100828e803300647bc80508033000400c841b083a022a00cc001029e0dc477681cd01c2039c0408f5b0142424c04e883f01923d5400480192226026401a8d33041e024c6bc8bdd1ae20d244f14035801202041b88f5b029e07340708f5500023bb407380a121260064889809908460a3c8e587eb04ca01747a5803480bb0024302833d15dd00661b887ab08460a3c10c805d050e0062050c371029e073407380011c462cf2040c165010102760048c0716ea087404281991a0102466b38b9d033230f2040c371029e07340738001167901b6040806d018602843aa406d813a002c040811f05ea04ec04880c3018a02d4055846f00d903160408050816b09e405a8170818711a4048409d8222020408f800b013a00b2050c46f012300b40488081023e0b7c00582eb0221027616a919701b102460058081023e3dd408785ff0a2a3b240a08e3b0eb61c4c737816104fe059c08240819d06002c04087131b9204ec2c0810f0186179427f85151451020604082210221020615a86ad1b9204ec08281550e0a002a028c0850afe024408f814100a239dc07440518102024408f8141010a3b943ad871305c6043c0288a690a2a3954069409181061c84042408392f202040418085012226047a0808512f2129c2408985057a3afa048c5d7048d020e042809d012204140418e60813b02448e98084812318ec4bc4081810a129404081410e4225e2040c0850122027401b808507d2175c469856101423b944c080811caa1c9419f40a18ac202043ab409d810a091c048d1d3023d02160428605027a0a04235896f1276041416e82b9044225ca042c95d027a253c13d89731eda041200bc0170209020671386371c8239a203dc60d0c1e16b46cc403b82ae188c6f7803a805f00741664029803a3b24166401d80520074008802f00f6074404091d305f1020615f80dc80f705a4008801d0052020411281cb1b2a02840ac807b15a900be0148081005e0042040c81f00b101ee2488104805303140ba811d203200740628175119a1d146de88f3002208940148df4805f0b6415c401d802200bc112801d018a01ec040811d0afa05a40978729030e031408e801105d6465c13f80850452049a042d1770eb61a5c35f808505de0b543ac869b0afa177c092815f0bd6024404e81e7054e0aa409f813505661a84068851504ce17f41af80c701560bfa068c06304e209cc440409d8b2617ac40b850f01a21454271408584de0e148a5870d0476145409381e7058e0be2040c0c5002200bc03d808105b23c34479827f03d9020616c8f0d05c21d1203dc02f018a0044040807b05b2175c37c407b802200bc062811d025e01ec8cb4081802200bc11280c5010204742be8085003a0314040811d22ee05a400885af005e08942be875b0df645dc3ac86df0eb61afc36581690afa04940af84df0b5a16c4084843d087e191c2ec845b08be117418786bb03fa0c74093832d05f202740e8902107de146c31e4109a2ee1d6c389815f09be16c421a86470cfe042422d845f08ba10dc0fe81270a021c6c560827307e62772084d1770eba18e43ac86df095e12b441883f3037d0216394812e8103004401782d90572004401782d9018a3ee40428745060a2432017c01d018a04c43b38765119a15f42b091770bbe01643ad87590eae0fb436586bf0d3618dc1db8d9b05720d1c1ad85a3010219f42d9845b08be117428a821103fa) (q (ReplayFast.packedGroup 6 0x3b2404440018002171c01b800d0bf50006764800f005a09ec01b800b000217ec2f585ff029600248208291004600140038fe50006004c00883f307e2127400c8cbd06a6360401980cb028600c47cc4011830a35bc61a8c7b1aee03e400840139fc602c2003c00f005a09ec01b800b000217ec2f580090bfe41040028a5f0026001c0524013817a010a003c5fb0bd6001c522826f00a1002e00a800b000a075a005c00d001e005400481c5001e002c2ff8693018e0d140e180b100260a5c2fd84e5000a1ed40238041118e02940f5803f03220f9c03084e6802b002c0078015001a039c14b809f004217fc349802e802b002c00a829704f6003c00286c3035e06ac0a48129004a007c26d801b0145005600a9043085d0056007802302ee1bf2005c02d00160052007c27b1d9200140074007800e0b7c16a86d9007203ac4c889b3003a07e2002c03b005a06140058035002a0c1c14b819b033e0674029800480770334472802d001600d400a8307052e00347aa81e50bfe43748094035819a3b24016800b060e00d40ce8102806b00b416a810b02a2002c8208035060e06d40c0867b0ea240648688f750306000c7b8829103b600ec36880491afe34d414c814700ce048a01dc02d05aa042c0a881b5030219ec3a89019006a4374820803d002e067c026803b02b500f60c2803d012100d60168469000200d2007c4a1001d00ee08a87f9028d00be0f28525018d00ae76480cd005d00a60c280ad014d009e0b2800e802304dc830834b086e3e6a007c00f1ed6004429a8c870076005a008cd67004e475c014800f190e005c008802b0075004600b80450021003e6438017001e359a015c02b045a0152022c2f109a900a656b802703f6005c014809709ed00a60148f6b00b100a60228029004e012c8d04045805240d40134029808a015c3618611005e3d8c0144057802e272c01380970271009e0138ec900ad009e00b8be3008a005c02d81030d862cf401340599396005a02bcfb1006d015607f91c71ea101164e581ad002d00ee6b38197173900e600385e11c861d5c6d1803907223ac406f403993520ae406a40178076475c0368105002e00e44b680570e8a391c7648ee912f100e60828017007601b424085611d92020c72483f71302015c2eb874d0d2200e44b2804506320e9c4a1809505ba08c40604045820a01b400b803b1d92015c3a6870b010639244c085d709c20b8c4c240438b3245f201dcec907f6005c01d896512f201b4082807700ad00ee00b8ec907f625647b180bb1faa436c16f865f07f6005c7b1894b12f201b42508093052a1094082855300ae17ac3a689850e2607a41158c01086e33aa00bc03b002e01b407280450eae1d147238e1f02a2297c021403b802e00ec0364017802e01b42af8b8a808b03943ab807a807700ec08240439c122532014c12b025a01a4014403d835215b201bc02d006b002c1834033808635d2015c01301c23d44014c01f017d006624e8d36802b0c1c006828a80170b7c014800b001209ec00a801902a6061416a8733037604842b0860f0e8a36f43f98a3480330614481816515d201fc0574015802a0b7c004801100160b54764801905ee05b415c8a0c8033061464d81bb193600f403790ef1c09005600582f10012326c00a8019005606ec098402b8032005406b401980120b5400582f1034e2b2464d8d25002a09b41129197024606ec0de86bf0d220b54156869f1d2e15f42b291af223a01f404d4015802a002c17882d51b42054c3af8e790b721d5c31b8f9700b1005600582f105aa0aec3ab817e8017005400580190ac209b416a860f0e761d1428a8d8d006617e200cc27b04da0b5416f8ec9005e00640ad81470e5e45da00cce090eae368c01580190266465c06d402b8a62159473a80d4803315f40118e090eb61afc8d780630a2a17e42f58515005e02348cb80ef1caa058a005c01504f6002c00c82df14c612640114019802a09ec00e80190bd609b416a82df1d9217e401485150056183c5c887450a66391c01a8e5f14b500d62fc851504da2e4429991028057041c07585eb0bf214547ba80ab021a0e1439291bd0229006613d8019003b15842b280ea803309ec005826d05aa00ac11d803500321b7437f803700aa125c00e85330af62a8c54a80451d690076136827b0476015416a85a90b4a46bc1ef85150bfe116c02e89d715462a540bd8eb5095e1a543a28e471cbe30fc29d824302de0b7c00e405d8a2a17fc22d8517152229ec2f1840f1cb60dd421d811706561ff40718a3a80ab2a144d68e67150d00de764803504f60b5401b85330af6275c54a8fb9008b37bc72f40379d9200d400c86dd005609ec13685a5235e14542ff85f908b6176c72a80ab143202a46e58e5b022e00fa01ac26d005608ec13d800b01ea03cc2bd84970b4a46bc0b5801b01e100ae13d872500320b5416f811d0ad6041a00dc0790939006631b8018802b0b5403680150ac2006c404827b130a2db40368561006e09b42d291af0a2a145c4b685ff130211a42798f5b1b9e00fc4ac401b80da00542b0826d00361d343a286bf1b1a018c8bb8e6d0a2a17bc4ba401b80da00662b09016802b01b42b0801500da00dc13682d50c1e1d343a286bf1b1a08ec0318e0922ee021428a8f8a802b3cc4036827b006e09b416a89810ac2) (ReplayFast.packedGroup 1 0xac0018001000a13b40668164800b000400184ed002e06a40148ec91f62013a001c0010952000c06680268007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22996 : (runProg 6 (evenMask 217) (s22996,get4 s22996 0) p22996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h56 h64 h78 h86 h90 h91 h95 h96 h106 h109 h120 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s22996 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4252,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z5283,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2077 u120 120),(R Z7224 u47 47),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z186 1),Z4618,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5724,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u106 Z2385 106),(R (R Z7391 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3471⟩,⟨⟨(R u65 Z427 65),(R Z4824 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z6775 u46 46),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨Z2639,(R (R Z7657 u47 47) u95 95),Z2639,Z2639⟩,Z3761⟩,⟨⟨(R Z675 u46 46),Z5046,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1937,(R Z6998 u47 47),Z1937,Z1937⟩,⟨(R u56 (R u53 Z2810 53) 56),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4373,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5462 u91 91),Z1023,Z1023⟩,⟨(R u106 Z2169 106),(R (R Z7261 u46 46) u95 95),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z277 u86 86),(R (R Z4733 u78 78) u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1347,Z5852,Z1347,Z1347⟩,⟨(R Z2450 u109 109),(R Z7475 u46 46),(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3585⟩,⟨⟨Z518,(R Z4875 u78 78),Z518,Z518⟩,⟨Z1744,(R Z6839 u95 95),Z1744,Z1744⟩,⟨(R u124 Z2700 124),(R (R Z7699 u92 92) u95 95),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3823⟩,⟨⟨Z736,(R (R Z5100 u86 86) u91 91),Z736,Z736⟩,⟨Z1968,Z7047,Z1968,Z1968⟩,(R u56 Z2878 56),Z4096⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4420,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1099,Z5523,Z1099,Z1099⟩,⟨Z2220,(R Z7298 u95 95),Z2220,Z2220⟩,Z3353⟩,⟨⟨Z329,(R (R Z4757 u78 78) u86 86),Z329,Z329⟩,⟨(R Z1472 u61 61),(R (R Z6490 u64 64) u128 128),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2491,(R Z7574 u46 46),Z2491,Z2491⟩,Z3647⟩,⟨⟨(R u4 Z564 4),(R Z4919 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1816,(R (R Z6900 u64 64) u128 128),Z1816,Z1816⟩,⟨(R u117 Z2738 117),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3866⟩,⟨⟨Z780,(R Z5147 u86 86),Z780,Z780⟩,⟨Z2008,(R Z7115 u47 47),Z2008,Z2008⟩,(R (R u57 Z2929 57) u61 61),(R Z4133 u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4533,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1176 u95 95),Z5570,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2264 u42 42),(R Z7358 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3417⟩,⟨⟨(R u68 Z365 68),(R Z4783 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1530 96),(R (R Z6730 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2581,Z7612,Z2581,Z2581⟩,Z3721⟩,⟨⟨(R Z646 u78 78),Z4974,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u68 Z1854 68),Z6941,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3898⟩,⟨⟨(R u90 Z892 90),(R Z5213 u91 91),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z2032,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2032,Z2032⟩,(R u57 Z3012 57),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4322 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z5312,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2081 u120 120),(R (R Z7237 u64 64) u128 128),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z208 65),Z4668,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),Z5752,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2432,(R (R Z7397 u64 64) u128 128),Z2432,Z2432⟩,Z3503⟩,⟨⟨Z436,(R Z4842 u78 78),Z436,Z436⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z6784 u95 95),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2649,(R Z7670 u47 47),Z2649,Z2649⟩,Z3778⟩,⟨⟨Z707,(R (R Z5058 u86 86) u91 91),Z707,Z707⟩,⟨(R Z1949 u46 46),(R (R Z7006 u47 47) u95 95),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2820 53),(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R Z5476 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u106 Z2180 106),Z7266,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z301,(R Z4739 u78 78),Z301,Z301⟩,⟨Z1367,Z6044,Z1367,Z1367⟩,⟨Z2454,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2454,Z2454⟩,Z3591⟩,⟨⟨(R Z543 u91 91),(R Z4888 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1761,(R Z6850 u95 95),Z1761,Z1761⟩,⟨(R Z2715 u120 120),(R Z7712 u92 92),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3829⟩,⟨⟨Z749,(R Z5106 u86 86),Z749,Z749⟩,⟨Z1973,(R Z7059 u95 95),Z1973,Z1973⟩,(R (R u56 Z2883 56) u64 64),Z4104⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4478,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,Z5531,Z1129,Z1129⟩,⟨Z2230,(R (R Z7306 u64 64) u128 128),Z2230,Z2230⟩,Z3373⟩,⟨⟨Z334,(R (R Z4763 u78 78) u86 86),Z334,Z334⟩,⟨Z1481,(R (R (R Z6597 u64 64) u95 95) u128 128),Z1481,Z1481⟩,⟨Z2502,(R Z7578 u92 92),Z2502,Z2502⟩,Z3674⟩,⟨⟨(R u68 Z581 68),Z4935,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1825 4),Z6910,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z7755 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩,⟨⟨(R u96 Z803 96),(R Z5164 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2012,(R Z7128 u95 95),Z2012,Z2012⟩,(R u121 Z2938 121),(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4548,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1180 u95 95),Z5579,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z7364 u95 95),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3425⟩,⟨⟨(R u68 Z372 68),(R (R Z4804 u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1565,Z6738,Z1565,Z1565⟩,⟨Z2598,(R (R Z7622 u64 64) u128 128),Z2598,Z2598⟩,Z3727⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4993,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1862 68),(R Z6962 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z3980 u78 78) u86 86)⟩,⟨⟨Z935,Z5224,Z935,Z935⟩,⟨(R u56 Z2038 56),(R Z7184 u46 46),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u124 (R u121 Z3026 121) 124),Z4205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4344 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z5425 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7245 u47 47) u92 92),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R u65 Z218 65),Z4686,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u90 Z1331 90),Z5806,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2436,(R Z7449 u46 46),Z2436,Z2436⟩,Z3531⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4852 u78 78),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u65 Z1689 65),Z6799,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R (R Z7677 u64 64) u128 128),Z2662,Z2662⟩,Z3787⟩,⟨⟨Z713,(R Z5072 u86 86),Z713,Z713⟩,⟨Z1959,(R Z7023 u46 46),Z1959,Z1959⟩,(R u117 Z2844 117),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4398,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5489 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z7279 u46 46),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3319⟩,⟨⟨Z315,(R Z4745 u78 78),Z315,Z315⟩,⟨(R (R Z1419 u32 32) u60 60),Z6176,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7511 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3596⟩,⟨⟨(R u4 Z548 4),(R Z4896 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1788,(R (R Z6868 u64 64) u128 128),Z1788,Z1788⟩,⟨(R u53 Z2725 53),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3833⟩,⟨⟨(R Z756 u95 95),(R Z5113 u86 86),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1977,Z7072,Z1977,Z1977⟩,(R u57 Z2917 57),Z4117⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4493,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1137,Z5540,Z1137,Z1137⟩,⟨Z2237,(R Z7334 u95 95),Z2237,Z2237⟩,Z3382⟩,⟨⟨(R u4 Z341 4),(R Z4770 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1498,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1498,Z1498⟩,⟨(R Z2506 u128 128),(R Z7588 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3680⟩,⟨⟨Z599,(R Z4957 u91 91),Z599,Z599⟩,⟨(R u4 Z1833 4),(R Z6914 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z7764 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3879⟩,⟨⟨(R u1 Z814 1),(R Z5178 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2021,(R (R Z7141 u46 46) u95 95),Z2021,Z2021⟩,(R u121 Z2943 121),(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4596,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u56 Z1195 56),Z5662,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3441⟩,⟨⟨(R u68 Z379 68),(R (R Z4811 u78 78) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1569,(R (R Z6747 u64 64) u128 128),Z1569,Z1569⟩,⟨(R Z2607 u122 122),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3735⟩,⟨⟨Z655,Z5010,Z655,Z655⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z6970 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2763 53),(R (R Z7827 u46 46) u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3994 u78 78)⟩,⟨⟨Z950,Z5233,Z950,Z950⟩,⟨(R u56 Z2047 56),(R Z7198 u46 46),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u121 Z3037 121),Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4362 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z5453 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2125 121),(R Z7254 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3208 u128 128)⟩,⟨⟨Z248,Z4702,Z248,Z248⟩,⟨(R (R u90 Z1339 90) u122 122),Z5841,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2446,(R (R Z7458 u47 47) u95 95),Z2446,Z2446⟩,Z3550⟩,⟨⟨Z512,(R Z4858 u78 78),Z512,Z512⟩,⟨Z1712,(R Z6826 u47 47),Z1712,Z1712⟩,⟨Z2670,(R (R Z7687 u64 64) u128 128),Z2670,Z2670⟩,Z3803⟩,⟨⟨Z722,(R (R Z5093 u86 86) u91 91),Z722,Z722⟩,⟨Z1964,(R (R Z7031 u46 46) u47 47),Z1964,Z1964⟩,(R u117 Z2848 117),Z4068⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4414,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R Z5497 u91 91),Z1090,Z1090⟩,⟨Z2204,(R (R Z7287 u46 46) u47 47),Z2204,Z2204⟩,Z3337⟩,⟨⟨Z322,(R (R Z4751 u78 78) u86 86),Z322,Z322⟩,⟨Z1461,Z6304,Z1461,Z1461⟩,⟨Z2484,(R (R Z7530 u64 64) u128 128),Z2484,Z2484⟩,Z3635⟩,⟨⟨(R u4 Z557 4),(R Z4907 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1808,(R (R Z6878 u46 46) u47 47),Z1808,Z1808⟩,⟨(R u53 Z2732 53),(R (R (R Z7732 u64 64) u92 92) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3843⟩,⟨⟨Z760,(R Z5136 u86 86),Z760,Z760⟩,⟨(R Z2001 u47 47),Z7101,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z2922 57),(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4510,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,Z5557,Z1158,Z1158⟩,⟨Z2241,(R Z7347 u92 92),Z2241,Z2241⟩,Z3390⟩,⟨⟨(R u4 Z351 4),(R Z4777 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1509,(R (R Z6710 u64 64) u128 128),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7601 u46 46) u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3686⟩,⟨⟨(R u45 Z615 45),(R Z4965 u91 91),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u4 Z1838 4),(R Z6928 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R (R Z7773 u47 47) u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3883⟩,⟨⟨(R u65 Z849 65),(R Z5192 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2027,(R Z7159 u46 46),Z2027,Z2027⟩,(R (R (R Z2972 u26 26) u42 42) u60 60),(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4613,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),Z5692,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z7384 u46 46),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3456⟩,⟨⟨(R u1 Z398 1),(R Z4817 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1573,(R (R Z6763 u64 64) u128 128),Z1573,Z1573⟩,⟨Z2613,(R (R (R Z7642 u64 64) u92 92) u128 128),Z2613,Z2613⟩,Z3741⟩,⟨⟨Z663,Z5028,Z663,Z663⟩,⟨(R u117 Z1907 117),(R Z6986 u92 92),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,(R (R Z7837 u46 46) u47 47),Z2806,Z2806⟩,(R Z4008 u78 78)⟩,⟨⟨(R Z967 u91 91),Z5251,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2060,Z7217,Z2060,Z2060⟩,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4314 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),Z5284,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2078,(R (R Z7226 u64 64) u128 128),Z2078,Z2078⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z202 65),Z4620,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5737,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u106 Z2386 106),(R (R Z7392 u46 46) u47 47),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3472⟩,⟨⟨(R u65 Z428 65),(R Z4825 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R Z6776 u47 47),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨Z2645,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2645,Z2645⟩,Z3762⟩,⟨⟨(R Z677 u46 46),Z5049,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1945 u46 46),(R (R Z7000 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4374,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z5463 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2173 106),(R (R Z7262 u47 47) u95 95),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4734 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1349,Z5856,Z1349,Z1349⟩,⟨(R Z2451 u109 109),(R (R Z7478 u64 64) u128 128),(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3586⟩,⟨⟨Z532,(R Z4883 u78 78),Z532,Z532⟩,⟨(R u106 Z1749 106),(R Z6844 u46 46),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2701 124),(R (R (R Z7702 u47 47) u92 92) u95 95),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3826⟩,⟨⟨Z738,(R (R Z5101 u86 86) u91 91),Z738,Z738⟩,⟨Z1970,(R (R Z7052 u64 64) u128 128),Z1970,Z1970⟩,(R (R u56 Z2880 56) u64 64),Z4097⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4469,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,Z5526,Z1100,Z1100⟩,⟨Z2222,Z7302,Z2222,Z2222⟩,Z3355⟩,⟨⟨Z330,(R (R Z4759 u78 78) u86 86),Z330,Z330⟩,⟨(R Z1473 u61 61),(R (R (R Z6530 u64 64) u92 92) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2493,(R Z7575 u47 47),Z2493,Z2493⟩,Z3651⟩,⟨⟨(R u4 Z566 4),(R Z4920 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1817,Z6901,Z1817,Z1817⟩,⟨(R u117 Z2739 117),(R (R Z7747 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3868⟩,⟨⟨(R u96 Z790 96),(R Z5158 u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z2009,(R (R Z7117 u64 64) u128 128),Z2009,Z2009⟩,(R u121 Z2935 121),(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4534,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1177 u95 95),Z5571,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7361 u64 64) u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3420⟩,⟨⟨(R u68 Z366 68),(R (R Z4799 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1533 90),Z6732,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2582,(R (R Z7617 u64 64) u128 128),Z2582,Z2582⟩,Z3722⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4977,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u68 Z1857 68),(R Z6942 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3966⟩,⟨⟨(R u90 Z899 90),(R Z5215 u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u56 Z2033 56),(R (R Z7172 u64 64) u128 128),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u57 Z3013 57),Z4197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4328 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R Z5419 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2082 u120 120),(R Z7238 u92 92),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u65 Z212 65),Z4672,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u90 Z1319 90),Z5797,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2433,(R Z7412 u92 92),Z2433,Z2433⟩,Z3505⟩,⟨⟨Z440,(R Z4847 u78 78),Z440,Z440⟩,⟨Z1659,(R Z6789 u46 46),Z1659,Z1659⟩,⟨Z2659,(R (R Z7672 u64 64) u128 128),Z2659,Z2659⟩,Z3780⟩,⟨⟨Z708,(R Z5059 u86 86),Z708,Z708⟩,⟨(R Z1950 u46 46),(R (R (R Z7008 u64 64) u95 95) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2821 53),(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4388,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z5479 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z7271 u64 64) u128 128),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z302,(R Z4740 u78 78),Z302,Z302⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z6098 u64 64) u128 128),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2472,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2472,Z2472⟩,Z3593⟩,⟨⟨(R Z544 u91 91),(R Z4889 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1765,(R Z6851 u95 95),Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R Z7719 u46 46) u92 92),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3830⟩,⟨⟨(R Z752 u95 95),(R Z5108 u86 86),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1974,Z7062,Z1974,Z1974⟩,(R (R u56 Z2885 56) u64 64),Z4113⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4480,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,Z5533,Z1132,Z1132⟩,⟨Z2233,(R Z7311 u95 95),Z2233,Z2233⟩,Z3375⟩,⟨⟨(R u4 Z335 4),(R (R Z4766 u78 78) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1495 u95 95),(R (R (R Z6598 u64 64) u95 95) u128 128),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2503 u128 128),(R Z7582 u92 92),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3675⟩,⟨⟨(R u68 Z583 68),Z4936,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1827 4),Z6911,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R (R Z7758 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3876⟩,⟨⟨(R u96 Z804 96),(R Z5172 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2014,(R (R Z7136 u64 64) u128 128),Z2014,Z2014⟩,(R u121 Z2940 121),(R Z4145 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4549,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1181 u95 95),Z5580,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u124 Z2274 124),(R Z7365 u95 95),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3427⟩,⟨⟨(R u68 Z373 68),(R (R Z4806 u78 78) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1566,(R Z6739 u95 95),Z1566,Z1566⟩,⟨Z2599,(R Z7624 u47 47),Z2599,Z2599⟩,Z3729⟩,⟨⟨(R Z651 u109 109),Z5000,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u68 Z1863 68),Z6965,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z3984 u78 78)⟩,⟨⟨Z938,Z5226,Z938,Z938⟩,⟨(R u56 Z2040 56),(R Z7185 u47 47),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u124 (R u121 Z3027 121) 124),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4345 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z5429 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z7247 u64 64) u92 92) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z225,Z4689,Z225,Z225⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z5809,(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨Z2437,(R (R Z7452 u64 64) u128 128),Z2437,Z2437⟩,Z3533⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4853 u78 78),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u65 Z1698 65),(R (R Z6805 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z7681 u64 64) u128 128),Z2665,Z2665⟩,Z3789⟩,⟨⟨Z716,(R (R Z5088 u86 86) u91 91),Z716,Z716⟩,⟨Z1961,(R (R Z7026 u64 64) u128 128),Z1961,Z1961⟩,(R u117 Z2845 117),(R Z4049 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4400,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5492 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z7280 u47 47),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3323⟩,⟨⟨Z316,(R Z4746 u78 78),Z316,Z316⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z6260 u95 95),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7516 u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3611⟩,⟨⟨(R u4 Z551 4),(R Z4897 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1789,(R Z6870 u46 46),Z1789,Z1789⟩,⟨(R u53 Z2728 53),(R (R (R Z7727 u46 46) u47 47) u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3835⟩,⟨⟨(R Z757 u95 95),(R Z5114 u86 86),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1978,(R Z7073 u95 95),Z1978,Z1978⟩,(R u57 Z2918 57),Z4118⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4505,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,Z5541,Z1146,Z1146⟩,⟨Z2238,(R Z7340 u47 47),Z2238,Z2238⟩,Z3384⟩,⟨⟨(R u4 Z345 4),(R Z4772 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1499 u95 95),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7593 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3682⟩,⟨⟨Z602,(R Z4959 u91 91),Z602,Z602⟩,⟨(R u4 Z1834 4),(R (R Z6916 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3880⟩,⟨⟨(R u65 Z840 65),(R Z5181 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2024,(R (R Z7142 u47 47) u95 95),Z2024,Z2024⟩,(R u121 Z2944 121),(R Z4165 u86 86)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4597,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u56 Z1198 56),Z5675,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z7374 u47 47),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3443⟩,⟨⟨Z387,(R (R Z4812 u78 78) u91 91),Z387,Z387⟩,⟨Z1570,Z6750,Z1570,Z1570⟩,⟨(R Z2608 u122 122),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3737⟩,⟨⟨Z657,Z5011,Z657,Z657⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z6978 u46 46),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2784 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z3995 u78 78)⟩,⟨⟨Z956,Z5234,Z956,Z956⟩,⟨(R u56 Z2050 56),(R Z7199 u47 47),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u121 Z3039 121),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4364 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z5455 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2163 106),(R (R Z7256 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3211⟩,⟨⟨Z250,Z4729,Z250,Z250⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z5842,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨Z2447,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2447,Z2447⟩,Z3575⟩,⟨⟨Z514,(R Z4869 u78 78),Z514,Z514⟩,⟨(R Z1734 u42 42),(R (R Z6828 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2673 56),(R (R Z7688 u92 92) u95 95),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3806⟩,⟨⟨Z732,(R (R Z5095 u86 86) u91 91),Z732,Z732⟩,⟨Z1965,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1965,Z1965⟩,(R Z2857 u120 120),Z4076⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4416,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R Z5498 u91 91),Z1093,Z1093⟩,⟨(R Z2210 u47 47),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3341⟩,⟨⟨Z323,(R (R (R Z4753 u78 78) u86 86) u91 91),Z323,Z323⟩,⟨(R Z1469 u61 61),(R Z6308 u92 92),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2485,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2485,Z2485⟩,Z3637⟩,⟨⟨(R u4 Z560 4),(R Z4910 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1813,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1813,Z1813⟩,⟨(R u53 Z2735 53),(R (R Z7737 u46 46) u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3847⟩,⟨⟨Z762,(R Z5141 u86 86),Z762,Z762⟩,⟨(R Z2003 u47 47),(R (R Z7106 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2926 57),(R (R Z4129 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4520,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1161,Z5558,Z1161,Z1161⟩,⟨Z2242,(R (R Z7350 u47 47) u92 92),Z2242,Z2242⟩,Z3412⟩,⟨⟨(R u4 Z352 4),(R Z4778 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1510,(R Z6722 u95 95),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7602 u47 47) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3691⟩,⟨⟨Z620,Z4967,Z620,Z620⟩,⟨(R u68 Z1848 68),(R Z6929 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R (R Z7779 u47 47) u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3884⟩,⟨⟨(R u65 Z851 65),(R Z5208 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2028,(R (R Z7162 u64 64) u128 128),Z2028,Z2028⟩,Z2999,(R Z4181 u86 86)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4614,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5697,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z7387 u64 64) u128 128),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3458⟩,⟨⟨(R u65 Z415 65),(R Z4819 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u32 32),Z6764,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2623,(R (R Z7651 u64 64) u128 128),Z2623,Z2623⟩,Z3756⟩,⟨⟨Z664,Z5040,Z664,Z664⟩,⟨(R u117 Z1909 117),(R (R Z6989 u47 47) u92 92),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,(R Z4014 u78 78)⟩,⟨⟨(R Z968 u91 91),Z5257,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2061,Z7220,Z2061,Z2061⟩,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4316 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z5296,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2079 u120 120),Z7232,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z206 65),Z4656,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5742,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u106 Z2391 106),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3498⟩,⟨⟨(R u65 Z430 65),(R Z4838 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z6778 u64 64) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2646,Z7662,Z2646,Z2646⟩,Z3763⟩,⟨⟨Z705,Z5050,Z705,Z705⟩,⟨(R Z1946 u46 46),(R Z7004 u95 95),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2818 53),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z5474 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2175 106),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4736 u78 78) u91 91),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1358,Z5862,Z1358,Z1358⟩,⟨Z2452,(R (R Z7482 u64 64) u128 128),Z2452,Z2452⟩,Z3587⟩,⟨⟨(R Z540 u91 91),(R Z4884 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1750,(R (R Z6847 u64 64) u128 128),Z1750,Z1750⟩,⟨(R u124 Z2706 124),(R (R (R (R Z7704 u64 64) u92 92) u95 95) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3827⟩,⟨⟨Z740,(R Z5103 u86 86),Z740,Z740⟩,⟨Z1971,Z7053,Z1971,Z1971⟩,(R (R u56 Z2881 56) u64 64),Z4100⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4472,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,Z5527,Z1101,Z1101⟩,⟨Z2224,(R Z7303 u46 46),Z2224,Z2224⟩,Z3357⟩,⟨⟨Z332,(R (R Z4761 u78 78) u86 86),Z332,Z332⟩,⟨Z1478,(R (R Z6568 u64 64) u128 128),Z1478,Z1478⟩,⟨Z2495,Z7576,Z2495,Z2495⟩,Z3671⟩,⟨⟨(R u68 Z574 68),Z4923,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1818,Z6902,Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R Z7751 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩,⟨⟨(R u96 Z792 96),(R Z5159 u86 86),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z2010,(R (R Z7119 u92 92) u95 95),Z2010,Z2010⟩,(R u121 Z2936 121),(R Z4136 u86 86)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4545,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1178,Z5575,Z1178,Z1178⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z7362 u95 95),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3422⟩,⟨⟨(R u68 Z367 68),(R (R Z4801 u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z6733,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2583,(R Z7619 u46 46),Z2583,Z2583⟩,Z3725⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4978,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u68 Z1859 68),(R Z6943 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,(R (R Z3977 u78 78) u86 86)⟩,⟨⟨(R Z913 u86 86),(R Z5220 u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2035,(R Z7179 u95 95),Z2035,Z2035⟩,(R u57 Z3014 57),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4333 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R Z5422 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2083,(R Z7242 u92 92),Z2083,Z2083⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z213 65),Z4673,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u90 Z1320 90),Z5800,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2434,(R (R Z7433 u64 64) u128 128),Z2434,Z2434⟩,Z3527⟩,⟨⟨(R Z462 u42 42),(R Z4848 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u1 Z1663 1),(R (R Z6792 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z7674 u46 46),Z2660,Z2660⟩,Z3784⟩,⟨⟨Z710,(R Z5067 u86 86),Z710,Z710⟩,⟨Z1952,(R (R Z7015 u64 64) u128 128),Z1952,Z1952⟩,(R u53 Z2822 53),(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4396,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5480 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u106 Z2185 106) u122 122),Z7272,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z303,(R Z4742 u78 78),Z303,Z303⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R Z6100 u64 64) u128 128),(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7495,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3594⟩,⟨⟨(R Z545 u91 91),(R Z4892 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1782,(R (R Z6853 u47 47) u95 95),Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R (R Z7720 u47 47) u92 92),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3831⟩,⟨⟨(R Z754 u95 95),(R Z5109 u86 86),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1975,(R Z7064 u46 46),Z1975,Z1975⟩,(R u57 Z2914 57),Z4114⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4486,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1134,Z5535,Z1134,Z1134⟩,⟨Z2235,(R Z7321 u92 92),Z2235,Z2235⟩,Z3376⟩,⟨⟨(R u4 Z339 4),(R (R Z4767 u78 78) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1496 u95 95),(R (R (R Z6600 u64 64) u95 95) u128 128),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2504 u128 128),(R (R Z7584 u46 46) u92 92),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3677⟩,⟨⟨(R u68 Z587 68),(R Z4952 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1828 4),Z6912,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R (R Z7762 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3877⟩,⟨⟨(R Z806 u78 78),(R Z5176 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2018,(R Z7139 u95 95),Z2018,Z2018⟩,(R u121 Z2941 121),(R Z4148 u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4552,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,Z5586,Z1182,Z1182⟩,⟨(R u124 Z2278 124),(R (R Z7366 u46 46) u95 95),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3428⟩,⟨⟨(R u68 Z377 68),(R (R Z4807 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1567,Z6740,Z1567,Z1567⟩,⟨Z2602,(R (R Z7626 u64 64) u128 128),Z2602,Z2602⟩,Z3732⟩,⟨⟨Z653,Z5001,Z653,Z653⟩,⟨(R u68 Z1864 68),(R Z6967 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z942,Z5228,Z942,Z942⟩,⟨(R u56 Z2044 56),(R (R Z7187 u64 64) u128 128),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 (R u121 Z3028 121) 124),Z4217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4346 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R Z5443 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7248 u95 95),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z228,Z4690,Z228,Z228⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z5810,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2444,(R Z7456 u95 95),Z2444,Z2444⟩,Z3534⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z4854 u78 78),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u65 Z1700 65),Z6806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2666,Z2666⟩,Z3791⟩,⟨⟨Z717,(R (R Z5090 u86 86) u91 91),Z717,Z717⟩,⟨Z1962,(R Z7027 u46 46),Z1962,Z1962⟩,(R u117 Z2846 117),Z4056⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4402,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R Z5493 u91 91),Z1087,Z1087⟩,⟨Z2189,(R (R Z7282 u64 64) u128 128),Z2189,Z2189⟩,Z3325⟩,⟨⟨Z317,(R Z4749 u78 78),Z317,Z317⟩,⟨Z1447,(R (R Z6292 u64 64) u128 128),Z1447,Z1447⟩,⟨Z2481,(R (R Z7518 u46 46) u92 92),Z2481,Z2481⟩,Z3613⟩,⟨⟨(R u4 Z554 4),(R Z4903 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1797,(R (R Z6873 u64 64) u128 128),Z1797,Z1797⟩,⟨(R u53 Z2729 53),(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3837⟩,⟨⟨Z758,(R Z5129 u86 86),Z758,Z758⟩,⟨Z1984,(R (R Z7081 u64 64) u128 128),Z1984,Z1984⟩,(R u57 Z2920 57),Z4120⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4506,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1151,Z5552,Z1151,Z1151⟩,⟨Z2239,(R (R Z7342 u64 64) u128 128),Z2239,Z2239⟩,Z3385⟩,⟨⟨(R u4 Z346 4),(R Z4773 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1500,(R (R (R Z6705 u47 47) u64 64) u128 128),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7596 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3683⟩,⟨⟨(R u45 Z603 45),(R Z4960 u91 91),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u4 Z1836 4),(R Z6923 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5182 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2025,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2025,Z2025⟩,(R (R u121 Z2945 121) u122 122),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4598,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),Z5678,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u124 Z2285 124),(R Z7379 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3451⟩,⟨⟨(R u1 Z389 1),(R Z4814 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1571,(R Z6755 u95 95),Z1571,Z1571⟩,⟨(R Z2610 u122 122),(R Z7637 u92 92),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3738⟩,⟨⟨Z658,Z5024,Z658,Z658⟩,⟨(R u117 Z1900 117),(R Z6979 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z3996 u78 78)⟩,⟨⟨(R Z964 u91 91),Z5247,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2052,(R (R Z7201 u64 64) u128 128),Z2052,Z2052⟩,(R u124 Z3086 124),Z4233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4365 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R Z5457 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2164 106),(R Z7259 u95 95),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z258,Z4730,Z258,Z258⟩,⟨Z1344,Z5845,Z1344,Z1344⟩,⟨(R Z2448 u109 109),(R Z7470 u46 46),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3581⟩,⟨⟨Z515,(R Z4870 u78 78),Z515,Z515⟩,⟨(R Z1736 u42 42),(R (R Z6830 u92 92) u95 95),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2694 124),(R (R Z7693 u46 46) u92 92),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3808⟩,⟨⟨Z733,(R (R Z5096 u86 86) u91 91),Z733,Z733⟩,⟨Z1966,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1966,Z1966⟩,(R u56 Z2869 56),Z4080⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4417,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1097,(R Z5508 u91 91),Z1097,Z1097⟩,⟨(R Z2212 u47 47),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3351⟩,⟨⟨Z327,(R (R Z4754 u78 78) u86 86),Z327,Z327⟩,⟨(R Z1470 u61 61),(R (R Z6348 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2487,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2487,Z2487⟩,Z3639⟩,⟨⟨(R u4 Z561 4),(R Z4914 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1814,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1814,Z1814⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7738 u47 47) u95 95),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3854⟩,⟨⟨Z767,(R Z5142 u86 86),Z767,Z767⟩,⟨Z2004,(R Z7109 u95 95),Z2004,Z2004⟩,(R u57 Z2927 57),(R (R Z4130 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4528,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1162,Z5566,Z1162,Z1162⟩,⟨Z2247,(R (R (R Z7352 u64 64) u92 92) u128 128),Z2247,Z2247⟩,Z3413⟩,⟨⟨(R u4 Z353 4),(R Z4779 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1520,(R Z6727 u46 46),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3718⟩,⟨⟨Z637,Z4968,Z637,Z637⟩,⟨(R u68 Z1851 68),(R (R Z6931 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R (R Z7784 u47 47) u95 95),Z2753,Z2753⟩,Z3885⟩,⟨⟨Z859,(R Z5210 u91 91),Z859,Z859⟩,⟨Z2029,(R (R Z7167 u46 46) u47 47),Z2029,Z2029⟩,(R u57 Z3010 57),(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4616,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1235,Z5707,Z1235,Z1235⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z7388 u46 46),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3469⟩,⟨⟨(R u65 Z418 65),(R Z4820 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1646 96),Z6769,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2634,(R Z7654 u95 95),Z2634,Z2634⟩,Z3758⟩,⟨⟨Z666,Z5041,Z666,Z666⟩,⟨(R u117 Z1913 117),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,(R Z4024 u78 78)⟩,⟨⟨(R Z969 u91 91),Z5261,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2065,Z7221,Z2065,Z2065⟩,(R u124 (R (R Z3102 u92 92) u122 122) 124),Z4249⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4321 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z5297,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2080 u120 120),(R Z7235 u47 47),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3158⟩,⟨⟨(R u65 Z207 65),Z4666,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),Z5746,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R Z4840 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z6783,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨Z2648,(R (R Z7666 u64 64) u128 128),Z2648,Z2648⟩,Z3775⟩,⟨⟨Z706,Z5056,Z706,Z706⟩,⟨(R Z1948 u46 46),(R (R Z7005 u46 46) u95 95),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2819 53),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z5475 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2177 106),Z7265,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3258 u128 128)⟩,⟨⟨Z281,(R Z4737 u78 78),Z281,Z281⟩,⟨Z1363,Z5868,Z1363,Z1363⟩,⟨(R Z2453 u109 109),(R (R Z7483 u46 46) u47 47),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3589⟩,⟨⟨Z541,(R Z4887 u78 78),Z541,Z541⟩,⟨(R u106 Z1755 106),(R Z6848 u95 95),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 Z2707 124),(R Z7706 u92 92),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3828⟩,⟨⟨Z746,(R Z5104 u86 86),Z746,Z746⟩,⟨Z1972,Z7058,Z1972,Z1972⟩,(R u56 Z2882 56),Z4102⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4477,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1102,Z5530,Z1102,Z1102⟩,⟨Z2225,(R Z7304 u47 47),Z2225,Z2225⟩,Z3359⟩,⟨⟨Z333,(R (R Z4762 u78 78) u86 86),Z333,Z333⟩,⟨Z1479,(R (R Z6588 u46 46) u95 95),Z1479,Z1479⟩,⟨(R Z2501 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3672⟩,⟨⟨(R u68 Z577 68),Z4930,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1822 4),(R Z6908 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R (R Z7753 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩,⟨⟨(R u96 Z794 96),(R Z5163 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z2011,(R (R (R Z7127 u64 64) u92 92) u128 128),Z2011,Z2011⟩,(R u121 Z2937 121),(R Z4141 u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4546,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1179 u95 95),Z5576,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2269 106),(R Z7363 u95 95),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3424⟩,⟨⟨(R u68 Z371 68),(R (R Z4802 u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1564,Z6734,Z1564,Z1564⟩,⟨Z2585,(R Z7620 u47 47),Z2585,Z2585⟩,Z3726⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4991,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u68 Z1860 68),(R (R Z6945 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z3979 u78 78) u86 86)⟩,⟨⟨Z917,(R Z5221 u91 91),Z917,Z917⟩,⟨(R u56 Z2036 56),Z7183,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u57 Z3015 57),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4334 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z5424 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z7244 u46 46) u92 92),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z214 65),Z4685,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u90 Z1322 90),Z5801,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2435,(R (R Z7435 u92 92) u95 95),Z2435,Z2435⟩,Z3528⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4850 u78 78),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u1 Z1672 1),Z6798,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,(R Z7675 u47 47),Z2661,Z2661⟩,Z3786⟩,⟨⟨Z711,(R Z5071 u86 86),Z711,Z711⟩,⟨Z1954,(R (R Z7021 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2843 117),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4397,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5488 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7274 u46 46),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R Z3263 u95 95)⟩,⟨⟨Z307,(R Z4744 u78 78),Z307,Z307⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z6168 u64 64) u128 128),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7508 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3595⟩,⟨⟨Z546,(R Z4893 u78 78),Z546,Z546⟩,⟨Z1787,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1787,Z1787⟩,⟨(R u53 Z2724 53),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3832⟩,⟨⟨(R Z755 u95 95),(R Z5110 u86 86),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1976,(R (R Z7067 u64 64) u128 128),Z1976,Z1976⟩,(R u57 Z2916 57),Z4116⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4490,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1135,Z5537,Z1135,Z1135⟩,⟨Z2236,(R Z7323 u95 95),Z2236,Z2236⟩,Z3380⟩,⟨⟨(R u4 Z340 4),(R (R Z4769 u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1497 u95 95),(R (R Z6626 u64 64) u128 128),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2505 u128 128),(R (R (R Z7587 u64 64) u92 92) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3679⟩,⟨⟨(R u68 Z590 68),(R Z4955 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1831 4),(R Z6913 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R (R Z7763 u46 46) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3878⟩,⟨⟨Z811,(R Z5177 u86 86),Z811,Z811⟩,⟨Z2020,(R Z7140 u95 95),Z2020,Z2020⟩,(R u121 Z2942 121),(R Z4153 u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4594,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u56 Z1186 56),Z5654,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z7367 u47 47) u95 95),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,Z3430⟩,⟨⟨(R u68 Z378 68),(R (R Z4808 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1568,(R Z6744 u46 46),Z1568,Z1568⟩,⟨Z2605,(R (R Z7627 u46 46) u47 47),Z2605,Z2605⟩,Z3733⟩,⟨⟨Z654,Z5003,Z654,Z654⟩,⟨(R u53 Z1874 53),(R Z6968 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R (R Z7822 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3993 u78 78)⟩,⟨⟨Z944,Z5230,Z944,Z944⟩,⟨(R u56 Z2046 56),(R Z7193 u95 95),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u121 Z3036 121),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4361 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z5445 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2123 121),(R Z7253 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z242,Z4701,Z242,Z242⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5816,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2445,(R (R Z7457 u46 46) u95 95),Z2445,Z2445⟩,Z3540⟩,⟨⟨Z493,(R Z4857 u78 78),Z493,Z493⟩,⟨Z1706,(R Z6820 u95 95),Z1706,Z1706⟩,⟨(R u56 Z2667 56),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3801⟩,⟨⟨Z719,(R (R Z5091 u86 86) u91 91),Z719,Z719⟩,⟨Z1963,(R (R Z7030 u64 64) u128 128),Z1963,Z1963⟩,(R u117 Z2847 117),(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4413,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R Z5494 u91 91),Z1088,Z1088⟩,⟨Z2198,(R (R Z7286 u64 64) u128 128),Z2198,Z2198⟩,Z3331⟩,⟨⟨Z321,(R Z4750 u78 78),Z321,Z321⟩,⟨Z1450,Z6300,Z1450,Z1450⟩,⟨Z2482,(R (R Z7519 u47 47) u92 92),Z2482,Z2482⟩,Z3620⟩,⟨⟨(R u4 Z555 4),(R (R Z4906 u86 86) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1805,(R (R Z6877 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u53 Z2731 53),(R (R (R (R Z7731 u47 47) u64 64) u92 92) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3840⟩,⟨⟨Z759,(R Z5132 u86 86),Z759,Z759⟩,⟨(R Z1998 u47 47),(R Z7096 u92 92),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2921 57),(R Z4121 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4509,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1156,Z5554,Z1156,Z1156⟩,⟨Z2240,(R (R Z7344 u92 92) u95 95),Z2240,Z2240⟩,Z3386⟩,⟨⟨(R u4 Z347 4),(R Z4775 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1508,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7599 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3684⟩,⟨⟨(R u45 Z609 45),(R Z4964 u91 91),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u4 Z1837 4),Z6927,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),(R (R Z7768 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3882⟩,⟨⟨(R u65 Z845 65),(R Z5186 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2026,(R Z7148 u46 46),Z2026,Z2026⟩,(R u57 Z2951 57),(R Z4169 u86 86)⟩⟩,⟨⟨⟨Z175,Z4601,Z175,Z175⟩,⟨(R u96 Z1213 96),Z5679,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u124 Z2287 124),(R Z7380 u47 47),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3455⟩,⟨⟨(R u1 Z392 1),(R Z4815 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1572,(R Z6761 u47 47),Z1572,Z1572⟩,⟨(R Z2611 u122 122),(R (R Z7639 u46 46) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3739⟩,⟨⟨Z660,Z5027,Z660,Z660⟩,⟨(R u117 Z1903 117),(R (R Z6981 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4002 u78 78)⟩,⟨⟨Z966,Z5249,Z966,Z966⟩,⟨Z2058,Z7209,Z2058,Z2058⟩,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4366 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5458 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2166 106),(R Z7260 u95 95),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4732,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1346,Z5846,Z1346,Z1346⟩,⟨(R Z2449 u109 109),(R (R Z7473 u64 64) u128 128),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3582⟩,⟨⟨Z517,(R Z4874 u78 78),Z517,Z517⟩,⟨(R u106 Z1743 106),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2695,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2695,Z2695⟩,Z3809⟩,⟨⟨Z735,(R (R Z5097 u86 86) u91 91),Z735,Z735⟩,⟨Z1967,(R Z7044 u95 95),Z1967,Z1967⟩,(R u56 Z2871 56),Z4088⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4418,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,Z5521,Z1098,Z1098⟩,⟨(R Z2215 u47 47),Z7297,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3352⟩,⟨⟨Z328,(R (R Z4756 u78 78) u86 86),Z328,Z328⟩,⟨(R Z1471 u61 61),(R (R Z6446 u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2489,Z7572,Z2489,Z2489⟩,Z3641⟩,⟨⟨(R u4 Z563 4),(R Z4915 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1815,(R (R Z6883 u64 64) u128 128),Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z7739 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3861⟩,⟨⟨(R Z779 u32 32),(R Z5146 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2005,Z7112,Z2005,Z2005⟩,(R u57 Z2928 57),(R (R Z4132 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4529,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,Z5567,Z1165,Z1165⟩,⟨Z2249,(R Z7353 u95 95),Z2249,Z2249⟩,Z3415⟩,⟨⟨(R u68 Z361 68),(R Z4782 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z6728 u47 47),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2560,Z7606,Z2560,Z2560⟩,Z3719⟩,⟨⟨Z639,Z4972,Z639,Z639⟩,⟨(R u68 Z1853 68),(R Z6937 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R (R Z7788 u47 47) u95 95),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3886⟩,⟨⟨Z864,(R Z5211 u91 91),Z864,Z864⟩,⟨Z2030,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2030,Z2030⟩,(R u57 Z3011 57),(R Z4185 u86 86)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4617,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u57 Z1248 57),Z5723,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z7389 u47 47),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R u65 Z424 65),(R Z4821 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z6770 u95 95),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨Z2635,(R (R Z7656 u46 46) u95 95),Z2635,Z2635⟩,Z3759⟩,⟨⟨Z669,Z5045,Z669,Z669⟩,⟨Z1924,(R Z6997 u46 46),Z1924,Z1924⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,(R Z4026 u78 78)⟩,⟨⟨Z970,Z5278,Z970,Z970⟩,⟨Z2067,(R Z7223 u46 46),Z2067,Z2067⟩,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z4250⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22996 ok22996)
