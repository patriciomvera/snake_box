import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s16521 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646433361974) (lf 90117) (lf 90117)) (node (lf 62125695688749) (lf 107763951239216) (lf 62125695688749) (lf 62125695688749)) (lf 13134568226422340206660) (lf 9060139052)) (node (node (lf 11476770955) (lf 1144040757645934694) (lf 11476770955) (lf 11476770955)) (lf 103366442483872) (lf 16040911055) (lf 123154228805728)) (node (node (lf 117657945956486) (lf 107761669537806) (lf 117657945956486) (lf 117657945956486)) (lf 130306960629957) (lf 3326229) (lf 102262903357468)) (node (node (lf 2886000675) (lf 87971265249306) (lf 2886000675) (lf 2886000675)) (lf 12618104419557713788950) (lf 3293529) (lf 1008901980485500974))) (node (node (node (lf 1204363) (lf 102262098395194) (lf 1204363) (lf 1204363)) (node (lf 11363464596172608782372) (lf 114361826410556) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 57731273498665) (lf 117656670355508)) (node (node (lf 5301739535) (lf 81373255860236) (lf 5301739535) (lf 5301739535)) (lf 98531217821735768226848774) (lf 8121147495) (lf 139646903238768)) (node (node (lf 14563877015) (lf 84672327663636) (lf 14563877015) (lf 14563877015)) (lf 131405666967751) (lf 3408175) (lf 123152819290140)) (node (node (lf 783718705347707014) (lf 14765211674) (lf 783718705347707014) (lf 783718705347707014)) (lf 12691900403601495359512) (lf 3408231) (lf 1008901982096457774))) (node (node (node (lf 188423) (lf 112158508449868) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 127557308317776) (lf 1531963) (lf 1531963)) (lf 892971) (lf 8926462006)) (node (node (lf 5435957261) (lf 7674638245168773726220) (lf 5435957261) (lf 5435957261)) (lf 7047094345) (lf 208915598770236) (lf 139646432804892)) (node (node (lf 102264984453258) (lf 127553281785876) (lf 102264984453258) (lf 102264984453258)) (lf 62127843418129) (lf 3391803) (lf 139646433427484)) (node (node (lf 12416524455) (lf 108862389141536) (lf 12416524455) (lf 12416524455)) (lf 123710025162959) (lf 3506547) (lf 113258019799092))) (node (node (node (lf 1187973) (lf 117656066588758) (lf 1187973) (lf 1187973)) (lf 33538661785629) (lf 7315693645) (lf 1144026463994478599)) (node (node (lf 1812111379) (lf 999881590177972238) (lf 1812111379) (lf 1812111379)) (lf 647243) (lf 3383707) (lf 102258474139676)) (node (node (lf 2214780943) (lf 7969822184643240591382) (lf 2214780943) (lf 2214780943)) (lf 680003) (lf 3342663) (lf 102262098051116)) (node (node (lf 26941189349415) (lf 14899511332) (lf 26941189349415) (lf 26941189349415)) (lf 123710025179345) (lf 3359103) (lf 113258019799094)))) (node (node (node (node (lf 548871) (lf 7896134307331279798330) (lf 548871) (lf 548871)) (node (lf 11216124826914795126824) (lf 14765391920) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 108203214782563847118798918) (lf 139646903238700)) (node (node (lf 11476885643) (lf 139646433427568) (lf 11476885643) (lf 11476885643)) (lf 11953832472922519257092) (lf 16040714415) (lf 8053882887)) (node (node (lf 2214797335) (lf 122060555796494) (lf 2214797335) (lf 2214797335)) (lf 8707854109071898132620) (lf 3490077) (lf 112157702848540)) (node (node (lf 29140078338083) (lf 96767358402586) (lf 29140078338083) (lf 29140078338083)) (lf 119311441649815) (lf 3440987) (lf 95665833558062))) (node (node (node (lf 1597587) (lf 102262635364410) (lf 1597587) (lf 1597587)) (node (lf 11437512781245968695318) (lf 127555966140476) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 66527500755017) (lf 8926396468)) (node (node (lf 783705509597364358) (lf 7969687071156861091852) (lf 783705509597364358) (lf 783705509597364358)) (lf 8486430125394151096454) (lf 8523800663) (lf 8322482183)) (node (node (lf 12416458905) (lf 999887088138846228) (lf 12416458905) (lf 12416458905)) (lf 122609439694991) (lf 3211569) (lf 126450683117596)) (node (node (lf 1035923583015338118) (lf 91270202834976) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14564384969) (lf 3391851) (lf 1035923579860729902))) (node (node (node (lf 1237127) (lf 1144026463994871884) (lf 1237127) (lf 1237127)) (node (lf 11584825526706189451290) (lf 1818844) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 811083) (lf 918836587491065914)) (node (node (lf 9731956877) (lf 999902480764993548) (lf 9731956877) (lf 9731956877)) (lf 14564270279) (lf 210015244697710) (lf 963865983540641820)) (node (node (lf 33537319477275) (lf 6789122477532624715798) (lf 33537319477275) (lf 33537319477275)) (lf 123709085573325) (lf 3522875) (lf 113254932578348)) (node (node (lf 15637815465) (lf 999917875270189088) (lf 15637815465) (lf 15637815465)) (lf 123160269340878) (lf 3424633) (lf 1144037459110920244))) (node (node (node (lf 1253521) (lf 1035951066443448416) (lf 1253521) (lf 1253521)) (lf 1548474) (lf 7315497005) (lf 113258758275150)) (node (node (lf 83417800140907063963435012) (lf 84671925010446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1679437) (lf 3260681) (lf 7516635164)) (node (node (lf 157232310468622) (lf 108861718052886) (lf 157232310468622) (lf 157232310468622)) (lf 14832836757) (lf 3457359) (lf 123153624596524)) (node (node (lf 11142328842871013457934) (lf 96768163708966) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 123709890961569) (lf 3473791) (lf 117656066375734)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927843786141843514) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318457376912) (lf 108863999754296) (lf 97318457376912) (lf 97318457376912)) (lf 131407277777063) (lf 963865986695086126)) (node (node (lf 80999653353768227677749252) (lf 882787996981035030) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 918844288368394372) (lf 13577312605488510992432) (lf 126451354222597)) (node (node (lf 3825410069) (lf 5682272796012252938260) (lf 3825410069) (lf 3825410069)) (lf 43435743043599) (lf 3522847) (lf 963883575726948380)) (node (node (lf 92370051022980) (lf 990895282449776666) (lf 92370051022980) (lf 92370051022980)) (lf 118761685827734) (lf 3318163) (lf 8264979110216524578862))) (node (node (node (lf 172037) (lf 927853681746493516) (lf 172037) (lf 172037)) (node (lf 66524279136309) (lf 114362497499206) (lf 66524279136309) (lf 66524279136309)) (lf 15638249672) (lf 102263507337270)) (node (node (lf 927837190347636870) (lf 6936696424625011425292) (lf 927837190347636870) (lf 927837190347636870)) (lf 4899528773) (lf 7986667575) (lf 3624239132)) (node (node (lf 237595) (lf 90169885884436) (lf 237595) (lf 237595)) (lf 1712209) (lf 3424565) (lf 126451354222620)) (node (node (lf 7046766631) (lf 7969822190140798730272) (lf 7046766631) (lf 7046766631)) (lf 15101272217) (lf 3375473) (lf 1144009971320356910))) (node (node (node (lf 335889) (lf 113258020077646) (lf 335889) (lf 335889)) (lf 103366643761306) (lf 1941707) (lf 102263507681338)) (node (node (lf 10805715085) (lf 14899314700) (lf 10805715085) (lf 10805715085)) (lf 15638012101) (lf 17114718431) (lf 95665833492508)) (node (node (lf 18143888187405) (lf 90170020102166) (lf 18143888187405) (lf 18143888187405)) (lf 1008921229322191048) (lf 3195205) (lf 139646432870444)) (node (node (lf 3959808043) (lf 14899478560) (lf 3959808043) (lf 3959808043)) (lf 1843297) (lf 3219847) (lf 102262098051126))) (node (node (node (lf 1646745) (lf 1144037459111116896) (lf 1646745) (lf 1646745)) (lf 17047175342) (lf 7584210991) (lf 117656670470230)) (node (node (lf 83572884127876) (lf 90169483231246) (lf 83572884127876) (lf 83572884127876)) (lf 114912724082829) (lf 3244301) (lf 918836583665713180)) (node (node (lf 2214830097) (lf 14899396630) (lf 2214830097) (lf 2214830097)) (lf 1810629) (lf 3244369) (lf 8322416684)) (node (node (lf 11879702695) (lf 114360350015526) (lf 11879702695) (lf 11879702695)) (lf 8302034753247350751392) (lf 8925904924) (lf 1144037459110920246)))) (node (node (node (node (lf 1597573) (lf 963872583160873018) (lf 1597573) (lf 1597573)) (node (lf 33538930286629) (lf 14899675192) (lf 33538930286629) (lf 33538930286629)) (lf 130857387475110) (lf 1144009971790233646)) (node (node (lf 918813498284261508) (lf 5903624713299868942348) (lf 918813498284261508) (lf 918813498284261508)) (lf 56630687948871) (lf 811091) (lf 8322416645)) (node (node (lf 5973155865) (lf 5903651739295679725588) (lf 5973155865) (lf 5973155865)) (lf 114912858300615) (lf 3227941) (lf 117655261069340)) (node (node (lf 30239724216359) (lf 108861986488346) (lf 30239724216359) (lf 30239724216359)) (lf 66526963769431) (lf 3514795) (lf 9371783754641110941742))) (node (node (node (lf 1220741) (lf 963882478765523020) (lf 1220741) (lf 1220741)) (node (lf 11511025036863824265240) (lf 8560262142076933308496) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15638003880) (lf 8926396470)) (node (node (lf 3288473615) (lf 87970325725196) (lf 3288473615) (lf 3288473615)) (lf 5436416069) (lf 1693419988264353848) (lf 123151745122332)) (node (node (lf 483355) (lf 103364025614356) (lf 483355) (lf 483355)) (lf 62127843434569) (lf 3473719) (lf 8053981212)) (node (node (lf 7046832169) (lf 103364830920736) (lf 7046832169) (lf 7046832169)) (lf 23220273178) (lf 3482023) (lf 1008908577555300404))) (node (node (node (lf 1187975) (lf 1008923972597448790) (lf 1187975) (lf 1187975)) (lf 68723570860085) (lf 8389533805) (lf 112159112495180)) (node (node (lf 14027071633) (lf 5903624714399380570126) (lf 14027071633) (lf 14027071633)) (lf 8560262142083443769540) (lf 3416479) (lf 123151745187868)) (node (node (lf 10478020867438799962132) (lf 8560036930209727168534) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1008921229322158224) (lf 3342661) (lf 7516635180)) (node (node (lf 33538393350157) (lf 101166076067876) (lf 33538393350157) (lf 33538393350157)) (lf 193520556703776) (lf 3441021) (lf 112158239719478))) (node (node (node (lf 1006739467) (lf 8322482276) (lf 1006739467) (lf 1006739467)) (lf 1515697) (lf 8523735119) (lf 117656670666838)) (node (node (lf 5838921751) (lf 96766553096206) (lf 5838921751) (lf 5838921751)) (lf 114912724033677) (lf 3178773) (lf 102261292744732)) (node (node (lf 15100813465) (lf 6936696432321592819738) (lf 15100813465) (lf 15100813465)) (lf 1761367) (lf 3178841) (lf 95665833541678)) (node (node (lf 131403519221903) (lf 8560118009296671146032) (lf 131403519221903) (lf 131403519221903)) (lf 827491) (lf 8926461980) (lf 126451891093558))))) (node (node (node (node (node (lf 155653) (lf 8322482230) (lf 155653) (lf 155653)) (node (lf 62125695688745) (lf 108863462883376) (lf 62125695688745) (lf 62125695688745)) (lf 13134568226422340206628) (lf 8926298156)) (node (node (lf 10403045515) (lf 126452159676518) (lf 10403045515) (lf 10403045515)) (lf 4765294659) (lf 16040911023) (lf 126452763508836)) (node (node (lf 117657878806662) (lf 108861181181966) (lf 117657878806662) (lf 117657878806662)) (lf 121509793800333) (lf 3162391) (lf 1144016568389681180)) (node (node (lf 11208532131) (lf 90170288537626) (lf 11208532131) (lf 11208532131)) (lf 12618104419007622332438) (lf 3342681) (lf 1035923578652377134))) (node (node (node (lf 1335435) (lf 1035930176930496570) (lf 1335435) (lf 1335435)) (node (lf 31339772796967) (lf 118759872987196) (lf 31339772796967) (lf 31339772796967)) (lf 66528037642343) (lf 123154228576308)) (node (node (lf 3154239499) (lf 82472767504396) (lf 3154239499) (lf 3154239499)) (lf 127008023060679) (lf 8121147479) (lf 139646433361927)) (node (node (lf 10805780629) (lf 6789122476433113088020) (lf 10805780629) (lf 10805780629)) (lf 114912858267791) (lf 3440943) (lf 123153356161052)) (node (node (lf 8486285992611741450374) (lf 14899429402) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 103972048137830297584074776) (lf 3424615) (lf 1008901982364893230))) (node (node (node (lf 319495) (lf 1144026463994773580) (lf 319495) (lf 319495)) (node (lf 1414163272303001642) (lf 14765719640) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 909411) (lf 8053506055)) (node (node (lf 3288604689) (lf 96766418878476) (lf 3288604689) (lf 3288604689)) (lf 7047159881) (lf 208915598770236) (lf 95661135872028)) (node (node (lf 102264984453258) (lf 990876590483390486) (lf 102264984453258) (lf 102264984453258)) (lf 62128917192777) (lf 3440955) (lf 139646433460252)) (node (node (lf 15637749927) (lf 7969930276531855818784) (lf 15637749927) (lf 15637749927)) (lf 140202833862871) (lf 3252619) (lf 117655261069364))) (node (node (node (lf 1253509) (lf 1144031961552912470) (lf 1253509) (lf 1253509)) (lf 68723570810925) (lf 7315693613) (lf 1008919575154917454)) (node (node (lf 10134659219) (lf 82472901722126) (lf 10134659219) (lf 10134659219)) (lf 614467) (lf 3178761) (lf 112155286749212)) (node (node (lf 1812127759) (lf 101165136543766) (lf 1812127759) (lf 1812127759)) (lf 679955) (lf 3375437) (lf 102262903357484)) (node (node (lf 26941189316623) (lf 127554355527716) (lf 26941189316623) (lf 26941189316623)) (lf 123710025179297) (lf 3383707) (lf 1035945568885194806)))) (node (node (node (node (lf 286731) (lf 8486430117691059191866) (lf 286731) (lf 286731)) (node (lf 11216124826914795094032) (lf 14899609648) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 108203214782563847118798886) (lf 95666437521454)) (node (node (lf 13624369291) (lf 139646433460336) (lf 13624369291) (lf 13624369291)) (lf 11953940559313576148996) (lf 62129856716849) (lf 8926494820)) (node (node (lf 3825410071) (lf 14765113358) (lf 3825410071) (lf 3825410071)) (lf 8707854109071898083468) (lf 3359007) (lf 112158239719452)) (node (node (lf 55528894341157) (lf 999900282681229338) (lf 55528894341157) (lf 55528894341157)) (lf 122609976533143) (lf 3473755) (lf 1144009971319881774))) (node (node (node (lf 1597603) (lf 102262903799866) (lf 1597603) (lf 1597603)) (node (lf 11437512780695877238806) (lf 7969930296323065118788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 66527500754985) (lf 8053489671)) (node (node (lf 927820697673220230) (lf 990876589812301836) (lf 927820697673220230) (lf 927820697673220230)) (lf 8486466154191170060422) (lf 8523800631) (lf 139646903238776)) (node (node (lf 14563942553) (lf 87970862596116) (lf 14563942553) (lf 14563942553)) (lf 122609439662223) (lf 3244337) (lf 8053882908)) (node (node (lf 1384489) (lf 7674638256163890004000) (lf 1384489) (lf 1384489)) (lf 123709622509769) (lf 3457387) (lf 1035923580129165358))) (node (node (node (lf 1368199) (lf 963883578277150798) (lf 1368199) (lf 1368199)) (node (lf 1414162721943142426) (lf 15571058792) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 811051) (lf 927843786745823290)) (node (node (lf 10805715087) (lf 103363488743436) (lf 10805715087) (lf 10805715087)) (lf 15638012103) (lf 25636626550) (lf 1008901980485435420)) (node (node (lf 15944730714125) (lf 990879889018322966) (lf 15944730714125) (lf 15944730714125)) (lf 123709085573321) (lf 3350935) (lf 123151745187884)) (node (node (lf 15637881001) (lf 118757993938976) (lf 15637881001) (lf 15637881001)) (lf 139653010940118) (lf 3449251) (lf 8322416692))) (node (node (node (lf 1384593) (lf 123153624727648) (lf 1384593) (lf 1384593)) (lf 1532079) (lf 7584211047) (lf 113258624122958)) (node (node (lf 10182728842672787832836) (lf 990879888481452046) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 44535388872717) (lf 3293449) (lf 8053506076)) (node (node (lf 157231907782670) (lf 114359276273686) (lf 157231907782670) (lf 157231907782670)) (lf 1777861) (lf 3490127) (lf 126451354222636)) (node (node (lf 11142328842871013425166) (lf 8560118003799113007142) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 123709890896033) (lf 3506559) (lf 123152819290166)))) (node (node (node (node (lf 1138821) (lf 8486466146488078221370) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 114361557975096) (lf 3691421747) (lf 3691421747)) (lf 128108608413863) (lf 95666438012974)) (node (node (lf 81000833945388945089052676) (lf 15570108515) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1630279) (lf 13577312605488510795824) (lf 126452763590758)) (node (node (lf 5972893717) (lf 5903633724897170210836) (lf 5972893717) (lf 5972893717)) (lf 12322920481182758551622) (lf 3178785) (lf 113257214492700)) (node (node (lf 11275640964) (lf 999902481704517658) (lf 11275640964) (lf 11275640964)) (lf 999917878962077846) (lf 3375457) (lf 837765195719196718))) (node (node (node (lf 303109) (lf 9371873843126332932172) (lf 303109) (lf 303109)) (node (lf 66524279136297) (lf 118760544075846) (lf 66524279136297) (lf 66524279136297)) (lf 15638249640) (lf 112159112134710)) (node (node (lf 1187857) (lf 7674566187574735667212) (lf 1187857) (lf 1187857)) (lf 5436416071) (lf 66527500640313) (lf 102258474057756)) (node (node (lf 3959660571) (lf 96766955749396) (lf 3959660571) (lf 3959660571)) (lf 53331750412365) (lf 3473717) (lf 126451891093532)) (node (node (lf 3288670245) (lf 101165807632416) (lf 3288670245) (lf 3288670245)) (lf 1008925627905540248) (lf 3408241) (lf 95665834098734))) (node (node (node (lf 335897) (lf 1144027563506401358) (lf 335897) (lf 335897)) (lf 1548349) (lf 130857723052202) (lf 102263507779642)) (node (node (lf 11879456909) (lf 127552744914956) (lf 11879456909) (lf 11879456909)) (lf 14564335817) (lf 17114710238) (lf 1144009971319816220)) (node (node (lf 33537319477269) (lf 6494001593950499291158) (lf 33537319477269) (lf 33537319477269)) (lf 8265082710607389065360) (lf 3227973) (lf 102258474139692)) (node (node (lf 12550758563) (lf 127554087092256) (lf 12550758563) (lf 12550758563)) (lf 53332287299617) (lf 3375485) (lf 102262634922038))) (node (node (node (lf 1646761) (lf 126452159529060) (lf 1646761) (lf 1646761)) (lf 1548473) (lf 8523735143) (lf 117656670568534)) (node (node (lf 1237015) (lf 7305658328797149446158) (lf 1237015) (lf 1237015)) (lf 121509793849485) (lf 3260685) (lf 927843783054671900)) (node (node (lf 6509830173) (lf 127553416003606) (lf 6509830173) (lf 6509830173)) (lf 14832672917) (lf 3408215) (lf 139646433361964)) (node (node (lf 97318524477583) (lf 118758396592166) (lf 97318524477583) (lf 97318524477583)) (lf 1013431976714764448) (lf 9060122652) (lf 126450683117622)))) (node (node (node (node (lf 1138823) (lf 1008908578629353530) (lf 1138823) (lf 1138823)) (node (lf 33538930286613) (lf 127555697705016) (lf 33538930286613) (lf 33538930286613)) (lf 1908841) (lf 8925921332)) (node (node (lf 112159850864772) (lf 6051198665889813790732) (lf 112159850864772) (lf 112159850864772)) (lf 98530627489893313900199942) (lf 679987) (lf 8926494832)) (node (node (lf 10268893333) (lf 6936669407425293664276) (lf 10268893333) (lf 10268893333)) (lf 122609573945547) (lf 3309863) (lf 117655797940252)) (node (node (lf 30239724199971) (lf 114359544709146) (lf 30239724199971) (lf 30239724199971)) (lf 66526963769417) (lf 3424613) (lf 927837189072076846))) (node (node (node (lf 1351813) (lf 9371909871923351961676) (lf 1351813) (lf 1351813)) (node (lf 11511308765289750265880) (lf 118761215164496) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 909421) (lf 7516635143)) (node (node (lf 5435957263) (lf 6789140486433576091660) (lf 5435957263) (lf 5435957263)) (lf 5973286981) (lf 25502392428) (lf 7516553244)) (node (node (lf 10403070090) (lf 114359142055956) (lf 10403070090) (lf 10403070090)) (lf 62128917192783) (lf 3277113) (lf 8322416668)) (node (node (lf 7046897705) (lf 7674728328156437577760) (lf 7046897705) (lf 7046897705)) (lf 190221015138330) (lf 3391859) (lf 102262098051124))) (node (node (node (lf 1253511) (lf 1035945569556414550) (lf 1253511) (lf 1253511)) (lf 33539064438813) (lf 7584194637) (lf 112158508154885)) (node (node (lf 14027202705) (lf 999880490666328078) (lf 14027202705) (lf 14027202705)) (lf 1663051) (lf 3482023) (lf 7516618780)) (node (node (lf 10478020867438799962124) (lf 91269531746326) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1008921229187940496) (lf 3162439) (lf 8321941548)) (node (node (lf 33538124849165) (lf 999902482375606308) (lf 33538124849165) (lf 33538124849165)) (lf 123710025212121) (lf 3473789) (lf 112158508154934))) (node (node (node (lf 1812045835) (lf 139646433460324) (lf 1812045835) (lf 1812045835)) (lf 1515681) (lf 8523735087) (lf 117656066375687)) (node (node (lf 84023517546404981246148614) (lf 8560117990604973473806) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 130306960662733) (lf 3195157) (lf 1035930175722176540)) (node (node (lf 15100813457) (lf 7969714100451206758426) (lf 15100813457) (lf 15100813457)) (lf 48934106587207) (lf 3211609) (lf 837765192095285294)) (node (node (lf 11745452175) (lf 101166881374256) (lf 11745452175) (lf 11745452175)) (lf 843875) (lf 8321728517) (lf 126452159529014))))) (node (node (node (node (node (lf 548869) (lf 139646433460278) (lf 548869) (lf 548869)) (node (lf 62125695688721) (lf 114361021104176) (lf 62125695688721) (lf 62125695688721)) (lf 1892455) (lf 8926396460)) (node (node (lf 11476787339) (lf 1144040757646032998) (lf 11476787339) (lf 11476787339)) (lf 13356277955) (lf 17114718415) (lf 8926396516)) (node (node (lf 1253401) (lf 114358739402766) (lf 1253401) (lf 1253401)) (lf 130306960629901) (lf 3277079) (lf 927853678659469340)) (node (node (lf 11476983971) (lf 91269800181786) (lf 11476983971) (lf 11476983971)) (lf 122610110881991) (lf 3359067) (lf 95665028251694))) (node (node (node (lf 1597579) (lf 1035930177198932026) (lf 1597579) (lf 1597579)) (node (lf 31339772698647) (lf 14765490236) (lf 31339772698647) (lf 31339772698647)) (lf 62129454243913) (lf 6711312391)) (node (node (lf 5301985295) (lf 5903651734897633214476) (lf 5301985295) (lf 5301985295)) (lf 127008023109831) (lf 8121147447) (lf 8322482181)) (node (node (lf 12416393365) (lf 6936696429023057936404) (lf 12416393365) (lf 12416393365)) (lf 131406606508239) (lf 3457327) (lf 123153624596508)) (node (node (lf 1035920284480454790) (lf 127553684439066) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12691900407449987383320) (lf 3457383) (lf 95665028628526))) (node (node (node (lf 581639) (lf 112158508515404) (lf 581639) (lf 581639)) (node (lf 1414163272303001626) (lf 14899937368) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 909387) (lf 8926494774)) (node (node (lf 5436088337) (lf 101164465455116) (lf 5436088337) (lf 5436088337)) (lf 13490512069) (lf 2089087) (lf 837765192095219740)) (node (node (lf 18143888236565) (lf 999883789738131478) (lf 18143888236565) (lf 18143888236565)) (lf 101553901283135817486237712) (lf 3473723) (lf 95661135872044)) (node (node (lf 11879653541) (lf 999913477223612448) (lf 11879653541) (lf 11879653541)) (lf 140202833862863) (lf 3375481) (lf 123153356161076))) (node (node (node (lf 1384581) (lf 117656066654294) (lf 1384581) (lf 1384581)) (lf 68723570810909) (lf 8389501005) (lf 113258623959118)) (node (node (lf 10403094675) (lf 990876589946519566) (lf 10403094675) (lf 10403094675)) (lf 614411) (lf 3211529) (lf 117653515976732)) (node (node (lf 1288047087359016974) (lf 999902481436082198) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 14832836805) (lf 3457357) (lf 113258019799084)) (node (node (lf 11142049619144025096206) (lf 6789194543922755797030) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 123710025113761) (lf 3408255) (lf 117655261069366)))) (node (node (node (node (lf 548875) (lf 927843785336537146) (lf 548875) (lf 548875)) (node (lf 11879702697) (lf 127555160834096) (lf 11879702697) (lf 11879702697)) (lf 108203214782563297027211302) (lf 95666437537838)) (node (node (lf 24740957921293) (lf 139646433460344) (lf 24740957921293) (lf 24740957921293)) (lf 13758931139) (lf 62129454063665) (lf 139646903238756)) (node (node (lf 5972893719) (lf 14899331086) (lf 5972893719) (lf 5972893719)) (lf 1695823) (lf 3408159) (lf 112158508154908)) (node (node (lf 88253503491431971867082756) (lf 101165404979226) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 122060287959238) (lf 3490139) (lf 7600896323561772761134))) (node (node (node (lf 7158066364012550996100) (lf 1144016568390123578) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515577) (lf 8560226106682844512324) (lf 1515577) (lf 1515577)) (lf 66528037642341) (lf 8926494772)) (node (node (lf 7600842263877932630150) (lf 84671790792716) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8486466157489772093574) (lf 7986798679) (lf 139646903238780)) (node (node (lf 14564139161) (lf 7231862348601457147924) (lf 14564139161) (lf 14564139161)) (lf 8781587041621250719886) (lf 3260721) (lf 8322318364)) (node (node (lf 3288670247) (lf 8560081971703559094304) (lf 3288670247) (lf 3288670247)) (lf 123709622509721) (lf 3539307) (lf 95665565597742))) (node (node (node (lf 1630343) (lf 1008919574550937678) (lf 1630343) (lf 1630343)) (node (lf 12685107355) (lf 15571075176) (lf 12685107355) (lf 12685107355)) (lf 614443) (lf 963872583764852794)) (node (node (lf 11879456911) (lf 114358605185036) (lf 11879456911) (lf 11879456911)) (lf 14027399365) (lf 25636626542) (lf 95665028186140)) (node (node (lf 33537051025429) (lf 999887088273063958) (lf 33537051025429) (lf 33537051025429)) (lf 123709085573265) (lf 3547567) (lf 7516618796)) (node (node (lf 3154485291) (lf 122060555943968) (lf 3154485291) (lf 3154485291)) (lf 139653010940110) (lf 3473785) (lf 139646433361972))) (node (node (node (lf 1646737) (lf 1144037459111051360) (lf 1646737) (lf 1646737)) (lf 2089147) (lf 8523751535) (lf 113258624155726)) (node (node (lf 10182836929063844724740) (lf 999887087736193038) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12249124497688531386436) (lf 3326217) (lf 8321941532)) (node (node (lf 1318945) (lf 118757322850326) (lf 1318945) (lf 1318945)) (lf 14564237461) (lf 3178833) (lf 126452159529004)) (node (node (lf 11142328842320922066958) (lf 101166210285606) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 123709622460577) (lf 8925839388) (lf 123153356161078)))) (node (node (node (node (lf 1204357) (lf 963872582355566650) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 118759604551736) (lf 3959857203) (lf 3959857203)) (lf 130857454854342) (lf 95666438078510)) (node (node (lf 81000834017446539126980612) (lf 78074720927756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 56630151028807) (lf 974947) (lf 126452763656294)) (node (node (lf 3825475609) (lf 6789077440436839301140) (lf 3825475609) (lf 3825475609)) (lf 12322920481182758551566) (lf 3211553) (lf 113258019799068)) (node (node (lf 1368103) (lf 103364428267546) (lf 1368103) (lf 1368103)) (lf 122060220711062) (lf 3408225) (lf 837765196256067630))) (node (node (node (lf 565253) (lf 8265105227498765598796) (lf 565253) (lf 565253)) (node (lf 66524279136281) (lf 14899789894) (lf 66524279136281) (lf 66524279136281)) (lf 128108541313192) (lf 8926298166)) (node (node (lf 1140973581) (lf 7969714092754625363980) (lf 1140973581) (lf 1140973581)) (lf 5973286983) (lf 1693419988264484952) (lf 112155286667292)) (node (node (lf 221203) (lf 7969822183543728963604) (lf 221203) (lf 221203)) (lf 62127843434573) (lf 3408183) (lf 126452159528988)) (node (node (lf 3825541157) (lf 7969840204539308245024) (lf 3825541157) (lf 3825541157)) (lf 23220338762) (lf 3441009) (lf 1144009971320455214))) (node (node (node (lf 598057) (lf 113258020143182) (lf 598057) (lf 598057)) (lf 33539064504365) (lf 1941613) (lf 102263507845178)) (node (node (lf 14026940557) (lf 5534689832924518449166) (lf 14026940557) (lf 14026940557)) (lf 15638077641) (lf 3162371) (lf 3624304668)) (node (node (lf 33537319477261) (lf 7305658333195195957270) (lf 33537319477261) (lf 33537319477261)) (lf 941365585509941392) (lf 3260741) (lf 117653515976748)) (node (node (lf 33538393350181) (lf 91270471270436) (lf 33538393350181) (lf 33538393350181)) (lf 193520556769360) (lf 3391869) (lf 102262903357494))) (node (node (node (lf 7379454317793767374980) (lf 8322416740) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1548465) (lf 7449927759) (lf 117656670634070)) (node (node (lf 3691192343) (lf 91268994875406) (lf 3691192343) (lf 3691192343)) (lf 121510062301381) (lf 3326221) (lf 963872580610506780)) (node (node (lf 6509830161) (lf 6125039693076896153626) (lf 6509830161) (lf 6509830161)) (lf 1810581) (lf 3424599) (lf 139646433460268)) (node (node (lf 11879702671) (lf 14899527718) (lf 11879702671) (lf 11879702671)) (lf 1013431976446263456) (lf 9060139036) (lf 7517012022)))) (node (node (node (node (lf 1204359) (lf 1008908579166224442) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 107764756545596) (lf 31339638464533) (lf 31339638464533)) (lf 62129454243941) (lf 102263507337268)) (node (node (lf 1171471) (lf 6936642381429482881036) (lf 1171471) (lf 1171471)) (lf 98531217785703672605851654) (lf 1666396739890462770) (lf 8322416647)) (node (node (lf 10805780631) (lf 990876590349172756) (lf 10805780631) (lf 10805780631)) (lf 114912858300559) (lf 3522861) (lf 117656066375708)) (node (node (lf 56628540203047) (lf 118757591285786) (lf 56628540203047) (lf 56628540203047)) (lf 66526963769369) (lf 3457381) (lf 963865986091106350))) (node (node (node (lf 1613957) (lf 1035940072803582028) (lf 1613957) (lf 1613957)) (node (lf 11511308765289616048152) (lf 14765654096) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 893027) (lf 9060614198)) (node (node (lf 2214731789) (lf 6936714439023520940044) (lf 2214731789) (lf 2214731789)) (lf 7047028805) (lf 208915598770236) (lf 8053424156)) (node (node (lf 12483518610) (lf 14765162516) (lf 12483518610) (lf 12483518610)) (lf 62127843418185) (lf 3309881) (lf 139646433361948)) (node (node (lf 11342766245) (lf 7969876233336327274528) (lf 11342766245) (lf 11342766245)) (lf 15101305037) (lf 3424627) (lf 102262903357492))) (node (node (node (lf 1384583) (lf 1035945570361720918) (lf 1384583) (lf 1384583)) (lf 68723570860077) (lf 7584194605) (lf 112158508154887)) (node (node (lf 1204243) (lf 81373390077966) (lf 1204243) (lf 1204243)) (lf 5302231115) (lf 3514795) (lf 8321925148)) (node (node (lf 2214813719) (lf 8560081966206000955414) (lf 2214813719) (lf 2214813719)) (lf 712787) (lf 3211591) (lf 1008908577555300396)) (node (node (lf 90673421238059478307651620) (lf 103365099356196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 123710025212113) (lf 3506557) (lf 113257214492726))) (node (node (node (lf 9597722763) (lf 126451891175526) (lf 9597722763) (lf 9597722763)) (lf 1450145) (lf 7449731119) (lf 1035951068523839584)) (node (node (lf 83573018345606) (lf 101164599672846) (lf 83573018345606) (lf 83573018345606)) (lf 121510062301325) (lf 3227925) (lf 102262098051100)) (node (node (lf 123156108083344) (lf 990879889286758426) (lf 123156108083344) (lf 123156108083344)) (lf 48934106488855) (lf 3227993) (lf 927837185984872494)) (node (node (lf 11745419407) (lf 999902483180912688) (lf 11745419407) (lf 11745419407)) (lf 811075) (lf 8926494748) (lf 8053981238))))) (node (node (node (node (node (lf 90119) (lf 7896125300132025040954) (lf 90119) (lf 90119)) (node (lf 11215841098488869093392) (lf 118759067680816) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 57731273252903) (lf 8926494764)) (node (node (lf 13624270987) (lf 8322482288) (lf 13624270987) (lf 13624270987)) (lf 13624729795) (lf 17114718383) (lf 8926462052)) (node (node (lf 1677910037) (lf 118756785979406) (lf 1677910037) (lf 1677910037)) (lf 8117504253868195217548) (lf 3293463) (lf 963882476215304220)) (node (node (lf 29139809902627) (lf 8560081968405024210970) (lf 29139809902627) (lf 29139809902627)) (lf 122610110881943) (lf 3391835) (lf 95665565122606))) (node (node (node (lf 1335443) (lf 9371981919621785370682) (lf 1335443) (lf 1335443)) (node (lf 11437512781245968695334) (lf 14899707964) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 62129454243881) (lf 126452763508788)) (node (node (lf 81605370723237347941498886) (lf 6936669403027247153164) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7896134315035445444742) (lf 8523800679) (lf 8926494840)) (node (node (lf 14563877013) (lf 7969714097152671875092) (lf 14563877013) (lf 14563877013)) (lf 122609573945487) (lf 3522863) (lf 1144037459110920220)) (node (node (lf 1035923583082487942) (lf 90170691190816) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15101272279) (lf 3506535) (lf 1035923579323858990))) (node (node (node (lf 1171591) (lf 1144026463994839116) (lf 1171591) (lf 1171591)) (node (lf 1414163272302936090) (lf 127557845188696) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 909355) (lf 139646903238710)) (node (node (lf 5436219409) (lf 7969840193544191967244) (lf 5436219409) (lf 5436219409)) (lf 14027399367) (lf 210015244697710) (lf 927837185984806940)) (node (node (lf 18143888236557) (lf 84672461881366) (lf 18143888236557) (lf 18143888236557)) (lf 101553901350691461164236816) (lf 3506491) (lf 102258474123308)) (node (node (lf 15637749925) (lf 114359947362336) (lf 15637749925) (lf 15637749925)) (lf 140202699579599) (lf 3408249) (lf 123153624596532))) (node (node (node (lf 1646725) (lf 1144031961553010774) (lf 1646725) (lf 1646725)) (lf 68723570745373) (lf 8389500973) (lf 113258624057422)) (node (node (lf 10403111059) (lf 999883789201260558) (lf 10403111059) (lf 10403111059)) (lf 13893214411) (lf 3227913) (lf 123151745204252)) (node (node (lf 157232310468630) (lf 103364159832086) (lf 157232310468630) (lf 157232310468630)) (lf 1810649) (lf 3359055) (lf 123153356161068)) (node (node (lf 11142328842871013457958) (lf 8560081975002093977638) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 123709890961617) (lf 3441023) (lf 117655797940278)))) (node (node (node (node (lf 548883) (lf 927843785873408058) (lf 548883) (lf 548883)) (node (lf 11879702673) (lf 103366441533496) (lf 11879702673) (lf 11879702673)) (lf 131407277777095) (lf 837765197128482862)) (node (node (lf 42334217805837) (lf 675618016075104270) (lf 42334217805837) (lf 42334217805837)) (lf 13758963909) (lf 13577312605488510992464) (lf 139647037456484)) (node (node (lf 2214797333) (lf 127552879132686) (lf 2214797333) (lf 2214797333)) (lf 44535523106831) (lf 3490079) (lf 1144026463994478620)) (node (node (lf 92370051022980) (lf 7969840201240773361690) (lf 92370051022980) (lf 92370051022980)) (lf 122060287959190) (lf 3539291) (lf 7896044228741662457902))) (node (node (node (lf 106501) (lf 102262903865402) (lf 106501) (lf 106501)) (node (lf 31339772813353) (lf 8560262135479863541828) (lf 31339772813353) (lf 31339772813353)) (lf 66527500738601) (lf 139646903238708)) (node (node (lf 927837190414786694) (lf 6493974566855176880140) (lf 927837190414786694) (lf 927837190414786694)) (lf 1646665) (lf 7986798647) (lf 3490021404)) (node (node (lf 1269787) (lf 990882087907393556) (lf 1269787) (lf 1269787)) (lf 8781650092016033906830) (lf 3309873) (lf 139646433263644)) (node (node (lf 3825541159) (lf 96767761055776) (lf 3825541159) (lf 3825541159)) (lf 15101272265) (lf 3285391) (lf 95665834033198))) (node (node (node (lf 335879) (lf 1035941172315209806) (lf 335879) (lf 335879)) (lf 12550758555) (lf 13355938164704931299370) (lf 1008908577555300357)) (node (node (lf 14026940559) (lf 14765096972) (lf 14026940559) (lf 14026940559)) (lf 14564270277) (lf 210015244697710) (lf 95665565057052)) (node (node (lf 33537051025421) (lf 87970996813846) (lf 33537051025421) (lf 33537051025421)) (lf 123709085556937) (lf 3178821) (lf 8321925164)) (node (node (lf 3959791659) (lf 14765260832) (lf 3959791659) (lf 3959791659)) (lf 139652943757518) (lf 3187075) (lf 139646433460276))) (node (node (node (lf 1384601) (lf 123153624793184) (lf 1384601) (lf 1384601)) (lf 2089135) (lf 7584211023) (lf 1008923973201428566)) (node (node (lf 10182836931263069331460) (lf 87970459942926) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 12249124497688531386380) (lf 3195149) (lf 139646432886812)) (node (node (lf 2214830105) (lf 14765178902) (lf 2214830105) (lf 2214830105)) (lf 1777813) (lf 3211601) (lf 8053981228)) (node (node (lf 97318524510351) (lf 103365233573926) (lf 97318524510351) (lf 97318524510351)) (lf 1013431976714764496) (lf 9060057116) (lf 123153624596534)))) (node (node (node (node (lf 1335429) (lf 963872582892437562) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 14765457464) (lf 3959873587) (lf 3959873587)) (lf 130857454854310) (lf 95666438111278)) (node (node (lf 79174300680324) (lf 5682263784414951669772) (lf 79174300680324) (lf 79174300680324)) (lf 56630151012419) (lf 974931) (lf 126452763689062)) (node (node (lf 5972959257) (lf 82473304375316) (lf 5972959257) (lf 5972959257)) (lf 12322920480632667160590) (lf 3244321) (lf 1144027563506122780)) (node (node (lf 30239321546787) (lf 107762474844186) (lf 30239321546787) (lf 30239321546787)) (lf 1777753) (lf 3490145) (lf 837765196524503086))) (node (node (node (lf 1155205) (lf 963882477960216652) (lf 1155205) (lf 1155205)) (node (lf 66524279119913) (lf 127556637229126) (lf 66524279119913) (lf 66524279119913)) (lf 128108541313192) (lf 7516635141)) (node (node (lf 2214731791) (lf 999887087601975308) (lf 2214731791) (lf 2214731791)) (lf 7047028807) (lf 1693419988264484920) (lf 117653515894812)) (node (node (lf 221195) (lf 101165002326036) (lf 221195) (lf 221195)) (lf 44535523155985) (lf 3424567) (lf 1144040757645852700)) (node (node (lf 3825606697) (lf 999902482107170848) (lf 3825606697) (lf 3825606697)) (lf 23220338714) (lf 3457393) (lf 7516635188))) (node (node (node (lf 79791760605869320014184452) (lf 1144027563506499662) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 33539064504349) (lf 7584194661) (lf 102263507877946)) (node (node (lf 11879587985) (lf 5682263785514463297550) (lf 11879587985) (lf 11879587985)) (lf 15638143177) (lf 3227907) (lf 102258474123292)) (node (node (lf 33537050976269) (lf 999890386807996438) (lf 33537050976269) (lf 33537050976269)) (lf 1008921229322190992) (lf 3293509) (lf 126450682740780)) (node (node (lf 26941055082509) (lf 96768029491236) (lf 26941055082509) (lf 26941055082509)) (lf 193520556769312) (lf 3416479) (lf 112157702848566))) (node (node (node (lf 1138699) (lf 139646433362020) (lf 1138699) (lf 1138699)) (lf 1548449) (lf 7449927727) (lf 117656066375685)) (node (node (lf 3691175955) (lf 8560081961807954444302) (lf 3691175955) (lf 3691175955)) (lf 130306155323589) (lf 3162383) (lf 1008908577555300380)) (node (node (lf 10625756950164750401552) (lf 6789122479731647971354) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 1613973) (lf 3490135) (lf 837765192095268910)) (node (node (lf 16040468655) (lf 127554489745446) (lf 16040468655) (lf 16040468655)) (lf 1013430876934635680) (lf 8926396444) (lf 126451354222646)))) (node (node (node (node (lf 1335431) (lf 1008908579434659898) (lf 1335431) (lf 1335431)) (node (lf 33538661720085) (lf 108864268189756) (lf 33538661720085) (lf 33538661720085)) (lf 66527500755045) (lf 113258623778868)) (node (node (lf 3154255887) (lf 990873291277369356) (lf 3154255887) (lf 3154255887)) (lf 98531217821732469624815622) (lf 8523817079) (lf 139646433361925)) (node (node (lf 12416393367) (lf 999883789603913748) (lf 12416393367) (lf 12416393367)) (lf 122609573945543) (lf 3359023) (lf 1144031961552699420)) (node (node (lf 88858040197222780681601030) (lf 122060555894810) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12691792317210438467608) (lf 3359079) (lf 1008901981559586862))) (node (node (node (lf 122887) (lf 9371981929517390020684) (lf 122887) (lf 122887)) (node (lf 12416516248) (lf 14899871824) (lf 12416516248) (lf 12416516248)) (lf 893003) (lf 8053506053)) (node (node (lf 3288473613) (lf 90169349013516) (lf 3288473613) (lf 3288473613)) (lf 5973352521) (lf 25502392380) (lf 8321859612)) (node (node (lf 12483518602) (lf 14899380244) (lf 12483518602) (lf 12483518602)) (lf 62128917192781) (lf 3359035) (lf 8322482204)) (node (node (lf 11879653543) (lf 999906880153747488) (lf 11879653543) (lf 11879653543)) (lf 15034196172) (lf 3473779) (lf 112158508154932))) (node (node (node (lf 1646727) (lf 117655798153302) (lf 1646727) (lf 1646727)) (lf 68723570860061) (lf 8389501029) (lf 1144026463994478597)) (node (node (lf 1543675923) (lf 990874390923231246) (lf 1543675923) (lf 1543675923)) (lf 630859) (lf 3547567) (lf 139646432870428)) (node (node (lf 2214813711) (lf 96767089967126) (lf 2214813711) (lf 2214813711)) (lf 5839151171) (lf 3260743) (lf 1035930175722176556)) (node (node (lf 1433647) (lf 118758262374436) (lf 1433647) (lf 1433647)) (lf 123710025212065) (lf 3539325) (lf 113257751363638))) (node (node (node (lf 10403029131) (lf 126452159610982) (lf 10403029131) (lf 10403029131)) (lf 12416589985) (lf 17114718439) (lf 123154228707424)) (node (node (lf 963853893275631750) (lf 103363622961166) (lf 963853893275631750) (lf 963853893275631750)) (lf 130306155323533) (lf 3277077) (lf 102262634922012)) (node (node (lf 2617548835) (lf 999887088541499418) (lf 2617548835) (lf 2617548835)) (lf 12618104419557713788998) (lf 3277145) (lf 963865983540707374)) (node (node (lf 1450033) (lf 103365904662576) (lf 1450033) (lf 1450033)) (lf 57731139018789) (lf 8321728519) (lf 8322416694))))))
set_option maxRecDepth 524288 in
private def p16521 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21e0548085010e114a093c1ad0086041403484591126290450d89730916031c3aa83970256049c4e9894101be16943c181e302ba243c57e89a48b4b00c425084b50b9a171c2dc85d70b4a175420484bd0566054c10d805701d213ec27247558efa08040f187548efb291c4b9877f16060e640b0878102f22a023abc1a715f601d43ab8a0d084610b43f9475795f61fec3be84230f0608043ab477d820211643be87830fc6078c2518b03072e0ecc0bd84b50502171c12985d70baa12f23bec10108b212843be820103c61d541cb878b896a171c2eb85d509751d5658187548efb1284520848b0202224c3bf8b05072e0ecc25a85cd0b8a16e42f185a50bc22b2c3be8a4d151a0f143c54b058efe25cc5818a4702c20e64540817b0f012bee4c389ad020204842b5848d142612cc51d49ad935a27c64f489fb044a257a4d6c7fb091a284c112896a930f27dc50d822512e62ae4080811d020601a44aecb0f13a51db60d3843715f601a43b6887f0f5e1ffc584819d157204740818021015223de4c289a902be23d23b6c76d0f66200c441819d13d21fee4fb848d13e11db6034876d0ad604ac0908b0d0ff6108c4ae89ad02ba05844c388f715fb020c054476d960a1db4034842315fa2ae408e810315022c3e01080a91603243c0af89a495f7069c21b810116122c0457d8b0d0ff6108c5064b0d9616108c42e80f912bd2c2e4f389f9044a2572584c87f0f5e1ffc58388609603040458087b310ca200c4418b07833a03e44ad4b0182022c04582c78904021d6a581c973148e243c1be8a4d146e0cac1564b0195fa1db63d582010ed92bfe1cc896c95fb108c4fb819d0f3a03e44b94afb8f662194401888312a703e40ce895292b306744ac456b941a281c25989fa899f26e451083d3144510ce239840a863b11e418a84cf086615aa18cc0cf063a2be2143c319050e0aa257cc08701550776231818b03b92bde23b84a7099d2bd64c481471185252e49b8145131922ae0a28151115523ae4be894b02c623aa579c01b003a04ea578c3fb08ee12bc0ce840a95df117c25e444183a211024bcc92b1172052c4c048b186ba0eda2b4c5b90ad1229e2ce88b1029625e22cec14502a2229a29fc2430987130c29f4533844216742dc85328a4711dc257819d0a4607aa576c5b90b392bae239840895d3170c27380568d1f1a3c02b459b8b36172c2ec457d8b8615f41d245038b9e140a2ddc5d70b761272573c57b09f7174427d475d84b21d72572c057012213bc2724ae38afa170c570c51702ed2b7e09080fc8a6f172c29b45bd8b9616f424e44f78b9e13da56ecad10a8913be2e884ee89d3015c274857e8d1f139c2e185708a33170c28c413f8d1a1a3c03a413d827e008409e4adb82e60f622c9c217027229a41db85498a9215342c745858b26161256cc0f90b120e0c2bac5cb0ae92b5e2cc856a95ab10c45264ad38a9a1522568c5b90b492b3e53985d2959b04e41dc45678ba6178c2b34acb853210222cbc4e10b2d2b26041813a958f0b841ae83b4958b13a402b4ac3814a243229ec5910a792b061ae83808b5716ac22744d989b2175255fc33509252af62328a9a957713842cb8a9995321612552c5e30b09165e1dc83b7088a2a922c3c06d00e205f2270c5e10bca138426c85d30b0e2aea26ec4dd0b2d2aee1dc843f09752ae60738102956f11ec53a4ab5894e11cc264440d87f61032559c481054a10622c6c4dd0b192ac62328a6d8976174c27085850bc229b2557c35707692ab62eb858695570ee4263835786ae161a554c02902752a9e2d185e6954b125c2634aa38952131a2b2c5b90ac92a8622e833505ba023c1774a9f892216ce2ea85d70b6516c652985b0953b117454a84910a3f147c2f185b09537178454cc4e10ba612ea546c46d0991149e26084db8ba613842f084c686232a342f041ed87f615042a284d909b614842d085ab03da1034188844e89bf137c29345238816148c2d1c5cb0b452a5e0e881e6952b073410081e69527113c2c585b90b5505ae05280f902d52a460e882170495158e1da82ef0b0a178c2b14a8f8b0a2a362f185d28a4b16e4292423b8476015c29d84e98b5e13a2545c2850551064601d81bd03212a1e02581bf03e206820c6c413059606320c8c183032106360258a86801703940784001801600040da818c9513039409280f0950f069401582aa950b0b1c18f83589507013416580749503274c24689c694ff09e44d74097806e025a53ec1bd0096060c0d24a7b83e2012c0df81a68ab7173c2ad44c389c2174c2614a798a7e151c27084dd0ba616341dc843f098529de052816894eb12ac2674a738bc614fa2c9c5e30b250d5e26c85e486a30d44036835694e30ccc1ec4a6f8a82151c26c84dd0bca16342638445077129b623c82e1098e125c1da4a6b82622962534c13904952206440887c94cf294c2c94a6588ce098c25e4a638bca29862eb8540888308541214247848e110425e4a5f8ba613842f084ca94bb16142c384e109b2174c2f284bb0876131a528c46709752206440849f0996178427085d314a221fa52dc13903a2296c1db4a5194a21daa52dc49b0495296616f83b88b53113c2f285d70b51295e10b824894ab04e41234a538bc61782528c4670982099c3984a4f8956132a219c4dd0bd510c621880730865) (q (ReplayFast.packedGroup 6 0xf543bf802a8b0b0edc2c283d68eff09bc1e543d587aa1fdc1e385d486130c243ff477d8b7e0ee20d4c4d903510f5612383cc863b119425d424784de00ae01587850fee0f5412383490fae0c743b6c7fd0fee1fd4218841f14991d662328a990d210c761e2880115ee2af43ff424787aa00ac19887850fee1f74052831d10021d5448683c30fca0a441234755819e02ba1eac02b06621e143fb87eb0eb20f542e4875487ab0cc43c2832707a91dae06c817c87ab1fac1ea87548b2b057c1ec43d58fd61ff41e381010fca0ecc1cc835d120e25b41ea81630b2a2ab41db47598ffa1e143fb83590fba01ac06780a5034e10dc47e88f5121e24342598407120e240c3abc38507651d564008af70bd6137456d86e88d230d74321c2df07690c7625380a505c20c722e6c485078a134a015c02b0ffd11de3c284d3090a1f74052890d015e02c406580210106274407e833d934605744b8402b8ffa1fdc250833d00561e1423b83fb0fea10c422f841f149a0f1c3ee80a505c2243c25d80af0bb6033456885cd0b0507160e281928c7f0b841da45e38b1e14443748173026205a22f0c0e701f9175619c87fe867b0cf43ff45cd88160784506402b8056173c3fe81010fee1e1423b85d504761ff43f287f7149a25cc2e6829906fa1f7452383c5076517363fb87e5095a28dc204829115a20f142e687eb073212d22ebc1d1049517563fb87e502021e1423b880115ee17a42f38ad10ab208ec2e8c4ad081212d41be89728b9f072421b45cb82c227422e4c48509a5170e06680ae87ef0fdc55e83bd0fad17060e685828b5b027c2d645bf82621ba2015c63d005516e64f98407146516de50c84b3148916be16f85828b5b081426b41ed88fa07b2212c1cf0849021e02380868b57080454e452387f6148a2d2c4ad159510ce1fd84328b3b054c2ce459f87f62baa2ccc4711529164613d8a7e88030fe420040e9806203a2204c3fb08110a2601a8288851700d41454095805e0252048c02f0121024e017809281f7010407d40ed806203b2053c03f014d067e021819e81df00c407740eb806203aa14ec04505390a7e022829e8537011414d42a1808a0a82205c3fb0815157e2f1859e8a17178c28545558b5e1552279c5af09e514b62d7852c8aa716bc2af40118b8600422a6c5c30aa513f62e184fc8a3b153428e45118a9a14422bbc5990aed143e2cc850e8a13166428445838b7216aa2b0c5b90b6d15662e585c88a63172c298454b8a9615622a8c54b0b0515062a585608a5f1644297451b8b22146a276c5d10aa108162e78204893b170424e44eb8b7e1272227c5ad089d015e276805689cb13ac02b44e389ca015a26bc4e300ad004626b801088070fe42014287809a0a1a273c04715f113560248ade8917034c04b4455809a2a2a213c04915710c6601c8a88831b070c0c6400b8072002a156c07f012d068602581a08347012c0d141a580960692155c04d05550aa602682a8854f01341534291809a0ab20d3c04b034d03c601c80f0815b011c05640b1808e02c207fc04901fd040e02481028203012408040af808e02ba054c047015102ae02380aa813300dc04c409b806e026a07ec04901f9063e01d818e832700ec0c9403d807a0a42101c047063100ae3ff802b04061e143ac81cd084a09b43e8442584ba04e41a3ca7914a9080e3fb878510022bdc22a8a9a83ab07640ea88be80571ffc0158203067b1fdc19cc801156a0c262f085e30ba606a2101c7e50fee121415687dd0532134451a41a98eb229943db412784da04f2015c2030fee1f943c2863902021ff4093806b086212b423b83fb141a25cc043890f03c627dc20581a90b3e00ac2f182ab0b8a28dc1be84b4848f0a64481420589aa0042101c7f704761ff2093c4370eda049c0d3810100ea080c12382051419091e43e87fd0f5a254c42f42058202069c4f88246840704040d3820310fa1ff43d68b0710bd080e1018205048f1fdc11dc41f0fe908161018101034e081411d87a7083e1e9211dc043037202cc0ce81e30d22216c07c896312d6238c11a84b30582032402b896d1146139c1d9876b0e62170c1e8808f0ae20d1a102c95b13da08c407c87c2840704040d38437040621f43fe87ad10be03e44ac42038202069c21b82030fee1f943c284a112e627dc0f1890f1606032c1cb89d3096a05742e389a50bae0a0412685d50a82094c12387d08407069c21b8986824f069c093830900d2041419e87870ff218fc3218203141a109421381a713d228142038a030556009401480a9020623e405d833884071fec102820303c6122c24684250476284a245ca411436243c11d80a9056600941558a36867b01a42458ab9023a040c0148021055602a419e89af1312057c47c433d8ff62a04580848d1462241420381e30f510c2609381a7020201d4059848b0f0e1fe431f8643061228342128427067327ec19c895e8613040424586430c7e1fe405987fb0406078c184848d084a284c4b58339821608ea184c1010fce190c31f80b31482286c4b98b03121e042c1d980c904760cf419c87d90fbe0b9c1de83088917122c4d68b0a89171fec4d68a1b044a25ca093c1a70eae01a4093856b025604844d7895f02c2057447c8afd1311049e0348afb0ff6122c0938ab9023a2574081448b884612343c181e3120a) (ReplayFast.packedGroup 6 0x5ac0154245842e178a0b5c26d0f0e0ef4347858f0a222b4c3c3826f0ade0914406881502d61e4a106c43d0979059610683cd02ca03d444541978b1e163456985eb14d2111c53a40f5805612ac43586990d3a0c341df873b05d204c40b98887149e179c2f285eb0a6e2ab428784dd076e0ee40b4816707b20f5c24d836306c20b9405d80f5032d059610681650799110e25585890b1a16f42f5844314e91e0657b8aa715e1142e1fd84af0b7905961df809f85d200ac3c084a50a16027c138878703be1df439e882d04be059204fc26b013d142e436877f0e41027e186809f02621cf407bca4f0147179426c84bb08ce1aea04fc4a505d21df434f86a30e7a1ec40b9879f0bb2174c2ee85370a162a9426e816902ce0ee41db8adb07ae027c05180f501ee0b8c24d8197857e0d142b88ae9002208cc0cb82268f3f12ec23387728f0f04e409886fc8f0b04c42ea478191121ce4255877f82621df627084ca8b8311f42e045a18b4212ea3b6c41b082d1a3e1dc83b705be0d7441b463d842e04e4125844d1599091610b825f048918ee052847d03d1127609c8217093918de0ca84188bc7084c3dd449d8b260edc225849c8b8f03e42588ac08b7f0b84052847d06290836136813d041a094c015827704de16fc09885c702e626022eaca79048917460908100841b09b409e802b04de16fc098820d1329171e435879f0b6e206a106c20d10d6097c40d420d826205cc10687af105607442e2859310a20d741e38860841b05cc098825f0f2620a42e2880d078e20541ae83990419171617080a5077205a4288858e8b7f1b3437e856f02722a441e385470e2616341708acc8b6f29e4548456f8e321b3437e856d86ba06260e8859282cb05cc09884bf0bb2174c2ee85310a162a9428484dd076e0ee40ac815b15b60f5c24d836306c20b841728031057e03041ce83450ae215b42b784fd09ee13bc07680a7012a08c40b282210082062410245a780d601bc0be45a582fa01ac11f45a1951e0ee22cfc06906b51616126813c8b03047407e456b89f6138a297c68f06890eae22f84ba8103020404b4105854a0e9c1c6402b805604140d488010ffa0eac3ff44db87720dfe2c685eb099506a623f84d2820b04140d483c5078220043f284a70ffd06a63ff87eb005604143fe81a9075620020d4c481078e1f941ae84a3073206a42b985c706fd129e1ae84a914ba0ed421f844507ef136c25d43ab893e29742df859686ff12d41bf841b052610521c0c285054d0d3e0ae8380867312f45678244820b1f7417081050fca0d743ff87f508be12ec2e98aa507690c2605288fc85b311fc20c8415038610e2082c1050fba0f0c40084790ffa127c18484c6851f117c536424781fa0e42082c7dd020a0f3211dc1c30341041608287ea833f177425d410585c209bc13687850fa20294082402b80561db20bfc2890a96015a015c7ff005601c43fb817f048e1f94080823b0fba0f144008473156a17a42f38ad10ab2067a11dc7fd0fee0a6423a84ad07f608ec18b85a4848f05fc01587f707820f0c1d587dd1002129c55a8ab10bd21f5c568834f0fea0a3c3fe8431083e1e0416c417f82fe091a116c55f0b8905fe3fb817f078e0ce20bfc7dd079a1ff4015807300da1fdc218817f045a0fda24ec58d0939146e04180a8890f13642e34477864628d2200c0e707ab047c07e43b1871a00a4154402b87aa00ac1d888010b92121c3ee878508ee029403480af12190f56015822d0fee10043fe84a107aa1fdc11687fd0a361f9421483c50fba0a4414c823b146d146e25083c307ab200455a83d50bcd1006015840110020ec63fb8ab50bce1564253822d07621ff2219c41f096d100620082468853072c21b440180560f1c3ee822d0fee1ff41fbc2e10efa12842c483d58ab20ec611d84b6862f0b841ae85a10b4e2ab456b857707760c5c0b18382875b15d42c44209810602c2082c5e3159900ae104802b020a01a403787f70c6e18ec50c87fd086e29342db81bb085204ac09089d112e205740b089a3121a020c05481f503be282c061829789ca14bc10542958b6e2932104c209005601bc3fb82950ffa10dc3ff83c510022ad42f385590bd22b4423983c10fca2af43eb8349076208ec1fb811d0ba10a56104802b00d201bc3fb87dd0ffa10dc14a87e505220a645088a37096628cc0958121138225a40b0815d0f0d0a563fb87fd094204141d683c310022ad42f48aed15a21fd43bf841f0b3e0a5c14a87ff078620041bc83d11562117c1cf84010af613b414442098412091e3f2835d0fd61ff41cc86e9041b05cc098858484131fdc015806f00d21ff421b85d502ff05fc24385c90f0a02bc56187dc82ff0f1c13787dd0fee1e140d380af014a23d447e890f080e12cc4818385120d00ae3b687f7048e2004015817f0fc9067e3fe87f70fea10c420f85d082ff2ad42f28aad0b7e22c2015c7f7048e20041ea802b0ffa0f043ee8379156a179426c85e70ab217a456884a707a2077c31e86370c7618e410687ff074e08ec2cf8433096e12d414a81af02320e7c2c0857f0a7a146c2978ac50472067c0598a6502fe01d410489d7038e15aa3c3c90313321e0e04180aa841f12f454788b0841b083c106807487ab0f543b647818526167a243c48709a51dfe3fe87f70fea10c420f8a4687ab))) (q (q (ReplayFast.packedGroup 6 0x842190c40f06420aa2586c0d5161906f60c181bc85db0b74176489380da224a0b4cb1902d12c6e08e85e09633143c2f54b1586762c5258bc0d105592c5605289049003041c400457f871603fa1d1cac50afe0e8a589c079016a024a588c2c706460a9a587c32b0fe52b9e0758ae707412c3617c809894bb0f7c52e813c96170c9c06780aa94cf10140d2405380aa014c5334b0988260692583c14b15f52c1606880989607034404b4afd81820bac0494afb80f6024a0e5c1cb00e914f629e850695f30bac4c34af78a2a05da541c1c715052bae16983ed0765256608789588f4b0e1c3d24a8f80622a3a571c03102260afc54747a582421e92570c03701a201d256fc2b105060a6c1448ad789da15720fcc3c70b9107be0f781f908a52b2e0378071082610da561c3df02f92ae6090838701fd2a9e2728a9f8a7a08e254ec0eb15ce0e7a194c32909cd2a6e19582a68aa70cac3c140058aa62b14002829a952b0b14195838083e707cc0d180230159225e01a82bb158916762ce889702922272074c21b022203a2547cac509fe03aa29dc0c900fa02a211ecac5096614ec11e4a8b80f60242544c0cf00fa0bf404c4a7f89c613ec0774a7d80fa02b22dac5b50921114622b84508e53108c21687288d13046c344495d804202623fdc02101e11cae22683ba8be70c9c3f945f18be217cc03a462b8e561ce420e87328c4b0b841dc44e985aa10d606d835887ff11b41c4c49f0991070602081c111c50dde274839e86d7087407888dc83830114481804311ea0704209890f12ba064447e88f106ee241c1b5836f1202189446e41c1808a240c02188f5038206940138389120e29f4478895d11fa0ddc48782cb08690dde1ff84b3120218ac1bb821d11b90e2609087fa8383010c47a8a7d11e20114481807300de07044838389055600a407f41c1808623d40e088fd0386243c03784b30c56087446e868981c603c21ffc4b307fe1a22533c39f051615562aa857e8c4b08741ff862493fb038c08d80fe93b7106411d8414919323244ed81d713f9298e065851a94bf0e9c1fa49ad935a1b3252ec26d0795165619d82e108de116425d85db0ba617742b48aa509ba0c542ca83b8946b163422c819e89ab102425a8293072e0e321cac2a50d3a29341ca841909aa070c01381a0935b26b451a411f823e04022afc55f0ba529562ed8561091d2936152838c948f2ba457043f789560fda520c42d096928de10c8402935b26b423684c70bca13644cc86d0946b09b43694a33817e081c04884ef0a5116d62ac85b48b070f0c0d444eb8b0613aa518c3c50351064e0e3819293ef177426049f3827203e44a34243839e090a228c46d093e10b422884c893e3116426047e58fca179a4d6c4ab0d85266622c84ba8b63096425e44518b62123a185c07d0192025a183c0df01d90c161858451060d0bce18282f308a5074e0e98250930f0ac414180eb10fa0a224aec11f038208fa17bc2f700790506013802302812566070814501d5014602a805300a22b8c1cf495787a6291227ac2890a9613d24a9c06f0765224e03483b28b7316e45234837906e0d6a43ec54b0a01217e2468a4c90b7039c26a47eb88b21faa41bc2f105fe114a40dc1b5006601040858ac49003037c07541bd837a06823fdc38901fd1fe6070814b01d51fde18f838b054d1fd603f8098814f01e405347f380fa032405547eb953e12ea2a0cac500ae14142a080fb001e0a6a3f2c559096d1f8e25284a30fd107a60e881e88fbf15642f347dd895615ba1ecc4cd14ce0f623ecc11d02011f5e13d8a0e8f9b032c05747c380fe04ea3dbc0c901351ec627984fe8f4f2b143d347a9893e132a3d3c57f07411e9607380fe8f3f084c1144787893e15ba3c2ca4f00551a7624082a508291a6616b84388d1f062c20145e3842616f2220c2590881171625085bc8b430744534419783a2163c5698a6882cb04e412440f58316088204fc02b013e03d44158217027205944458197077211342228a6914c629d20cbc217032d137e16f8acc81eb00ac04f826d11161cec09880f5077a210416f83b90b1a17ac53a847b04d61eba07ac09f00561cec09884df01ea214226fc2e107060d5c1dc444f89be113a2b7ca5f0975028e12f8784813f00ac04f84ab0efa132c09880a282d703e40b5409f8056059404f882d042e04e42ea825f0e79027e0b2809f077a1cf4221c8430262119416f85a0813f0594436873d077e04c40b9826b013e1ec42e28852887b11241da416b833a255a0b2c16504da1e1c09e89a282cb00ac0b5843d02ca222c106c86106ba08342c685eb14ea111c23d85930f5e09ac415420d8ade22c20b2c16b087a0594015820d09561dfc38c86db06ba084c2218691077a1c22106c86306ba12c439e8131076e16242c685dd041910f60b283c102d600ac21e888b10a215d61c182e10bca2ab41dc856f82621cea21ec165078205ac015856f0e2610f409884e08adf05940b582e10ade0ee4098873d077a2ac4384456f805605940b5858d0bba17ac1c1873d077a14464218465097a099c3b9443d887a132c429443d89561294444420d8e7a1f341098265041a16f21c1c47914e905ae0b2802b07860f140b5886110a203e4258835d05c20ed42c485370aea0e0c149829910fe11fc20c826d032a20ac10b822a82d7) (ReplayFast.packedGroup 6 0x58c4a646f9913a24940a3891a8de7045449a46e188be119c301459b8c8a18b411886a68a0b087425b42c5858a2d0214bc48d05820a5a275c06b00de1fec04b44c98dc21b5c10986f90dfe1c04118859b0d65078638086f9146e1c0c13781c10b9a1bcc36b86fd05c21bfc22f83f908fa10b452083c30dea128c1ae86e1042608c4264850503c213aa51bc6ff0dae1be438086fd085a11b422f849f151a17a458f877d15da28da53bc12302f90a6e141829a94ab02f44ac87b114a9295e1598ac481df03bc27d8af6891703342454a55828e2bea527c14501c22a3a1f6c3ed110d1dae1f2876a9487041c56949f7856a2ba2444c3e1110f0364438c12b02f9205e068817c8ed7048c3b542998876205c14c880e90df035417e809a9053032c0be481d80f602fc048448b83ea146a03ec07d0915107620f841d088d175609c85d4890f121c25b47fd85662a3a3f6c033036a291a3d6c9cf14860f4c51e47a188ca108c52a831c871311e41c4476f88fe2aa23b3c4230e732c044e9466980762a0a333c029054d0eee334866700590b8e17183ba8b6f0bec2294447910e111c2db826d105116de39c825f0266111c13787fd0b6e1eb2223c8870e72111c133876e8b2f2a942cb444791121d9c18887a083d704c431241e583d6111c0f245bb88e6073c23485ba8bbf177c43847a18982119c3b74767949e1ff229fc2150a7d1c8e43787670f421c8a261c4c304911e863f687a1103a04cc233825d039e130c52b487184ba119c4fb47c588b216c20e3c1c7031d1e863e2886f0ece29942e98a5304da09ac3d088708edb259c0b088fe8b3311c422c84bb0bb6149410085990eda1faa52dc8fd12c605844d941658272059424d83b6948306a456a450d82720b8453b850d155a298443cc3bb0936175a2dac46f0b69135625084d4890f121c25e45b5885a16d2201c1b50805209e415863d0ffd209631e86ec8fbf127c1ff87df1481208e254871a8f431e8455b87ec899b11b4266481381b60d52405caa514e6296a1cac48107291e2e250845908461e2a2afc4590682157c25d47e582162a9a3bec49f0fc91d7e211841d10f11bee23284971532190a21dc6fb0262208c21d8827093e1df4412443b8df604c421d858d0bba1d7c412443b87720edc170835d1015067e2708597099a163421d819e841f04c410741cb85aa072a405c81303f2202a5a6c13d16992d3e09e8b3694a30b7c29c456388d2023c2b1475f94a21d7a5a6c13113452d2e091800a969313fc0764b4780422cd603480f08a670984299459b94ca098c0c58b350bb10eae201859b0755177e2c685de95a7037c547410587820412347c06b087114ce231868f031614ca2c7c10f151d112e2c4858f0b7a2b4c2258248968b01c45a246af84b21aba177c0c305dd2d160348354968711bc19d848e959f0eac2af8ace955f116c5574b41850a00f2395ca61155a1caa59fc46d091d29be15b8a4694d3073c534463d949e17945568a610c79092e10b813314de092a595cb2b098d092e1258447089a2aaa1f7c3a707820fba3a6cb3f0e9a095c35d4b3f84aa096c36d4b3d874e0fca228c1330d750cfe19f845096770a040358069047d2ce60a788b8950f2a1c140479f84621e7a2d5c423033a16aa59bc13113410c261188308966b14c41104b0580d20842578c12902f92b7609983b69523108c5488add15e10d4e16a835287ef11b41fb472b8e56092a21ec4bb0bb2174c2de8aa508790eb607c813115820eb41db4aa3884610221abc8b106ae2a8a03fc07f1609112609c84490b41131e23c84c690d310b443441f3837e07ca599c0cb01552cc65118a290966283a597c37f11612cb64e5896d02ba2672595c3570c7d22960ab88a4882b11fc20a45c587f617121d1c2c307452aa6025804d0831102e2358aa8868311ac21184a108150bbe1a080bd092611141774b298846128425b495d80d22572176c33505d92c9623785b5866a123a224cb250a860eec22485bc8993115c21685b509911db60ca876c964f11fc20b4b258b12163c2de8ad30896092a55fc0250052050a2f1c4a50bc52abe2378abe9553108c2484875910e21d420f887e910710b44414a93804a2aa223aca930775103601280aa862f11d414c8317081914e6551835d155d079e0e88217033a089c0f385250a71100e22f8402964704c42cb444f85c2113c31d47e58fca0ffa567c41f15e113262168b2082d311ec0528169099122f601180270275177e16f85408a3b023c13088bc83bb098c0e6820114ca077428e85de8b6316c456784408487085412a8242964308c425284b6906f035441b43f788b20fda002c2b500092b9e0898ae68ac70b7c2b14535856a14d258fc49f0a4d16ae23885aa83e703340f94307821a0c1a219c4a108652c26193875485ef0b5417b432185960c82575c12b15d52a76168803c8fef070c58446c5858e1fda053c0b5014d07064d686c4807f00fc0e04a7d819229f21c0c2c507010a1e163828688ab0b1422a45bb87f616a455a455582262a722a0c133077114d6086828306fa0a2c2aa83a08a0b16ec29a8226800b01141be8541000a000c28280fa8f07033c193878295d304645744009806a1534574800905112c7606982ac9633033428d47f581aa0bf43fa408b85b210c2044c08b0112114a207c0db0392)) (q (ReplayFast.packedGroup 6 0x255c51f4403829e23421fcc21714d10eee036807304210eb646481d514150eae09886b2871326244cd848d13490dfe570801b16050dee4bf894502c2239a101c3b505be0edc09886f083f707ec1018452805b04cc2a083b7089a00b20cfc139033d0d6e05880af004601ac0d0434f836e291a1a3c4a30b4615642e2840906f612d21a0c231094a12e219fc0710b3d03a606f80e8867300bc05f8ac4866f032c2a9433395fa0bac27a43238376100a14bc1b9052d0c462f58249899a1e12122c133048903c616a835a806b03c4013818e806700bc0198035006224bc44d83031259035606a8354805b126c1244001800200b203ac00100e9075e46581d713b90bbe22d82ee8517011414540ff825603fa184c04513ed096612c853e85db115c2da401589620052030c33500c10b8e08e817c85bb047456141cb81c2072a033c0cf00cd0a6e158829a854f0d841714093808225c200ac35d07590036254834e800b0434002400988b60bb2003c2eb001213c40498007001a0052147c0e515910a2e0628a56848f099c13186de848b097c1a3421f92de058c485420782be237a0f6c15d12dd079e02c801b012d028616e833701420c520eec90d0b9625c20e5c14d01d1068e1c385d08317033c1ac418983b2053c40e417f8002072a07fc587076503d614182b1051502b601780b509ad019e19180aa80cb02f406288cc80c701b4035843680c30b7423783128077108c1a08b29096a124459f8039835a0afc08c80c706ed0066109823101e9005e49c81511195005601a82eb057205fa009c3c5054d00060098061000203fc056806300ca019c11f8015002e19b4353859b014a087c21c88fa802f00540328063007208fc00c826d0026018400080ff015a00ec00b864b0612195200bc01708b200542d8803a802b01940318039047e00ec00c8213002a03f413680170026018400080ff015a185c30a860f08b208c412c833911fa058c4b14019807209b400b803b0002191430687c50c61005e31c80010c2600e40c4841b040e1a4c0ce84af0d361a1422f80170026005407f8019077600ec136865303a207b422041898d0a1a6c01d83ab0316181201cc039031103fe01c80ff03131a8401d860900721ab4000861903ba1a3207fc18903ce03fc01d82010346181a0f3c69b048a00ea07fc03b01fe079c122c26d0c72194c12282590ba9079e07f803b0312068e22c85b104da07e4318864d042612c41ae843c8313000413681f90c1a183c308814389620d7424e40ff8b361a6c031801503120f1c33c80ff002a004c13686450cae050c4f941898002185c238826d0c8a195c0c481a90d2d062625781e6807700ec31080010c1600e4317826d06ba186c0c4861c807700ec31186290002182c01c862f00c2004c03381f901520d6458a861e8077000430580390c5e0184009801700ca1734056861f0076068c31380a50c36067447a403b8002005c00c80670075090e4ff88c303b6275a103c001002e01940d08b26807711fc0d483c3054e276a01cc03904860004030803b00ca08444eb403980721a6c10382010c0d090e01c86070c5a062c34542078002185c01cc2470486174c5298039040e2a32123c2430ba6294c55b82430ba6294c01c83ff0c81090e4cc8038840f000424f86148073181423380010c7212ac309862908f600e20f0c21307f104fe546809586222662047c041148500e61318526806f051c0a288a08003025401c862d0d16062c00085fd011e018c01b803b00ca08fc2cd88ba807302540008039006e00ec1358269027e0784328851d0c3904fe04a800100c601840328067027e177c2f8413f84d602540008469027e174c5398242827f299425e825d0c3902563028603027e0004123842d07fe1df455e859a807300e4000c0010c6604fc31e826b0c9100e601c8247027e025410383970fbe19fa103c13f051e198c340831d094e174c3378a53040e2ad433e420780c60054103428f95621a0204ac2df048e04fc14780950cda11e419983890bd217942f58569155a137418a83b902be29c204ac26b06fe04fc01c8247067e0b7c24f84cb0bca2ab434884c500ca019c21c86530ce616ec04a437f827e091c24f837f14d617b220ec13107710a3e09f803908c21e1c123c13f000200e4353865908c21bec2b74207854a091a01cc13f0c6a18f41358650800304fc0008039040e087e345842d0d35081e09f80010072081c09f80150026005c00c821f085a117c53683ba843f04fc33286e114d9081e01c841b098a129c10386710d0a1a742118682840f106c216841f0ce6025634e88808073106c34386a70072107434a869d094e19d201cc6a70d0e0a3c335400180ca019c21c813f007200dc469894100021a1c22384570d4e17e40a58aba8003019403384390072250401b88d3027e000434d868508be12ec2fb85d30296165a000c03b13c600e44a0803711a600042cd8486800304fc236849f05d2077c22c821f13321fac2ec81d7017e06cc10385590a5614a425b851909de000404a448780c6019411f8a1a843f087c10e8486827f09bc323806500ce10e435086ab0d5a04fc01c803b1282278c4cc85d90ab21414317464784de1aac2528646827f018c030806500ce10b409f43f987f216f228ec18b0a3922761be8ade82cb2b3422681648ff7) (ReplayFast.packedGroup 6 0x28ca0c4c40913a1019e4d18a0b11a224fc5138a1903961ec40c4402580ce009458840f181b603c212ec25d0c8a098a323c1331321191612e826504ce1d2a131c6d904c61ae212ec7690e4a09843e3425584ba0954131875c84bb1f1c3dc825d0e9509563b48255103d190608a810912c118f631e86c28c730f2c52446358e021b7412a86be8c671bf439d825d0d7518c6512862f939e0554467462d939e054c49e46238e9a1d8413087ba8c3f097435b406d80da1a3a11ec1190479186e13387468c33097413186d68c271fbc11887c68c2325a44b9840712b502260a08abf01ce0222307c90902be267a305c60b126d139e27381ee82a305444e841f783ee07c420c449d893a25e20a8c93f02a22342196c45915750a96152832c893b12744d1429f85060ac414f460b82a223120d8c1b112650e2617588ac8297052c1c445f181ce1f0a003c0c1000d17b608785f0895b11645a14317895a0c5a2cdc1070b3511f60918816889f11f42274297818e0a5a2e5c46b0f4117164d4895b02c223d22cfc0d906b1165e25586d489e724fc50c821d13c112de06084f287c328fc42f8a0a867b0cf44e842d7867a273a146c9cf119e051c4d041fb85ae173a07fc0bb018e23e201ec5d1007a172407f81fb007a1884093830483f709f407fc03d035209bc07f81fb00c602bc136813d0c2d07ee07f803d04de09b40fd8755027a0c120fdc62904120a3207fc03d03522bac07f83e90862186a043c1fb010d0d6e05f80c11409005e00b89b8806f25e401b835b12410f2622c845b0e190dee0aa815311410c3e0878115126d0c16187837a85b31db44dc42cf8b2e274a146c60f0b2e17f424680f283630544461403d824e00f2079c5c5138d00f607981b1078a0f8c1f083db007a0db418287f313fa185a045c9b3129e08944d4403d83620f141f1803d0fe6174430b403d81e606c41f083db078a0f8c1828381059e0a3416c808b096e182c46989d3128200f44d2436f828a054c4ca41c98c1e0e2430981450c2106c61b78893079212140d882d30c3e03cc1e481b1064e0b4c1d9812101fe0ba42cf85cb0c32057452a88a2836303fc2f68893039217440d886288c3f020441b43af82960534465435b82a222b2108c109022a258a056c0d3015907b647f896702c62652079c62301e50726137821081e7072430f81ed078a0f8c1d7835b0ba209bc2e180f288531c3419a871486b70a04268826f023e18a430b842901620d6c0128a9b0831087e10f89a08c57273c5128149134118a6307838902ba168c2ef848d12e507261b781c88c4f230c469848d1199187630e893283930724311c3db077d18860fa85c2839309d40e4461f85a60f8419f83b28c3b2504246893a839307b41e883c507c60f841d7826f04e617440e4861d0fe6185a30ec5d1096e173430b80af0d1e0e24307815d02ee145427d8959122d07b607f81ec8c3728f4504848d1495185e2e586170c3323a40b089468c2f057c0ae88e283db17440f689ce8c2324cc24689408bbf177c4c441ed83da268228ec9c7127605144cd42078c2226ba079c51d01e6081c47544b7896e273a30ac93d139e05144d046138712183c0a2893a8c2324cc0a289888c1f2a044d742f381020bca306c46b08750b661c082d88a3b03cc4a144b7915624740a3889e846b08d425b851d114a24622f6c07312a507260e485ec8c171ca431546098fde0cec3f046078ebe220c4394605821e293a2e6c5cd0c0917b62f689130216248a0d8c2d70872022c03785ba834f06ac0d381b08b9b030c2e646058b9a031c05f88b28b770b243ab459d870a106227bc0410c09072608785ba815b07242ce408981120002053c0ad09ee029a302c045008625520dfc04b037e01d2301c8f91312058c4af45fd935e23e40b0895e8bbf26bc0ae895e8b3f177c2cf45f98222044c50a45f7806229fa11ec1bb047917c627a86f28b6316c439145b5818a16d2199c2b9066517b6088810f020e2522279c4ff09e62c1a243c047090d177e2ef815f02ba23522efc91302c623622e6c5cd017a031446045cd915e03044d545cb930223bc0b1894e8b8b24140b0896a8b77045408489148b6b02dc48245b1884621a2077c10f01dd168e4cd89c702ba25aa2cfc8d712320584488459d886e1dbc03a42f985f22a722cdc0df01f5165e4b98161121d15be0fe81bc847b0b0c11e45678716040a2a9c2b905060cca2a0c8b5029e25ea0d8c541036206e40d689ea836315044f281b113f115060d781bb036e279a29fc9ed035a27ea29ec87d01e914ae08a87ec8a530f7417d833e8a4f06fc0d042398a7a08e225cc0f90f3d08d625b81550b3908a611a8229021a12e228ec14d029e226225bc8a70df10c3e18784b702ba2382187c97f096e23b2121c8f9061e280a0ebc1b5036e275a003c2b9000d075612181d503ad1466593843a86270cec23782e10626159c4cc44d5884613520bfc12901b205fa282c0e50f8513d608981170232248a206c0cb15360cac206403d807a0ba452a44c5805608c422344b782be1fea25ac06f160912be2a488b081e703cc475815d02c2239224ec145127d12461e9899a890f033403a44818296023a234c9b3142a0f4c509432d85ce120419644618096070c03a4457927e05144e8444188da0d5a21ec4ab155510b6135813c8813)))) (q (q (ReplayFast.packedGroup 6 0x88c2af417189420a3201dc37908da127c1ff85e90bce179456885610ab22ab431283b9087e0b7c418865d0cb6293401d883c82df135421d4039933217642ac85db0ac20de422c86610cbe20cc526883f08d6108c3c5855f08162ca401c848e824f080c1fa83d1024e0f0c1e08379026205bc0f0813d133605c431283350b1a21242f583fe83c304c413581710c4a162c2c685690bd61334424835f0f6905c642b8831093e052a0b7c131111a211435486a510aa189422d83350b16271c51d856102de05c455783a3167d049e1fa81e1078a049c1b741e1879e04c41c481310fc60784433814b10710786098830d088221240f082fd13fa09420f0c1e10f9d0e26432844111190d7e19a85be853b20bc43288030ada1eca0f0c13110ce22c42c484a306ba20141c4842701f2005410985e303c20ad41af850b112203d456b829c8713219c402835d15b222c21b7c26f04a227f405786168407080c1a8c1310659080e1fa820307860f0418182df1332174c552841c860720cc0988a350c49080e22c83f506ea0c0c1e2826d027a051428e825313e2174c552820306ba0ff440383351011080e56e8202860704c44cc85d3154a22c4535883a85fb04c430b85a3132e1edc1c442e7826222c2169c2df146a0ee215eca6d03aa1c12156c70d14a21c72152c0cd09cd0a362358aa284cb188430b425d8fc21f04118885484af127c4114251806e1edc30b810112ba040a114c2d30c3507b608b864083ab2af437d8a8c8393129411441a78716040204dc0d305e6026a0c9c689006d052e16f84da81030c9c1a840338b460afc59640058016001418580330d1211f430b40338066002c01a8005028a03440408250828f191429f403383aa00140a5800b061609dc1398275024a051c00282fd00160c2c04f81c9032600ca0a5c3bf028f002c0a3800509ea11f43154147800a002c18582770c2a049634486168017001458b800a814f1414316400b806a00141268b1d16760ab2002c0a70016001453b80cb06ea1a2410f4005800a002c0364005814e00d4136800b051a027c0058689051a0da45968617006a094c135827304ea02bc0a38649061a0c9c19581b70b9a18a4092823b034e05cc4a789c101160012092c023004e2cd405440a7806a09b409281ed0b4e002c01a81d304d606842c3816d04fa0d1c04f800b0b8212f412e846d07b20cc419d814b014e10dc55983ca83db09dc09241d584da00d20d3c7230c2612fc2e98a530f521fc411887c8824b002c01b40a789860994263400b8016169c2c38257117a07b401a827b04fa09ac52e826d049e298c0d083cd156610dc0d385871566169c21b830d16960efc173803f013e049430e862702ae0d9c2fc88ff13fe27bc0ea81e3014d049609285b6801700d40f6826b054a002c1bd42a583da194c140426181b22a1212bc1ed0c9a18c40f6c24d006907561b88260829b10244ce4145828a05342f6892a81630bf41a840af81622d1c0574125864a167a01ac03504fa09d4092813d0c7d049601a827504fa04f4092806c829318242a08155029222a2092c689006a09f409e830b0c2d031e13e8275046900d6152803504e600d409285a5018e04f4036c651089900d60638257006a01b413b80c7006a07b2036c13d05020364036814b0c46170201ac26904ae031c14080d900d201ac01a806d042a27fc09e8a2903aa28844ca848d08a20eaa12bc257054b031c09e82690579095e53b8269050107b609e8036818f04f406380d105c60c2c134821503d9031e13484ea80670dbc0eb82070c2a0efc17e851d018e00cc1748303079a0c341e5803f0c2e0a941c3843104ae0724130852e89d70a0409e8215028a0494275823e8ca70c641bd46518ca22ce44c04651829205544564147936626340a388c48c170dbc58e860a8c9b2d2c1a3460b8c1626ca1b7c94b136505361b7814d1301192e58e837b86f6005a31fc21502890dee1bd88b902ae24aa0a9c93f02a6289a30dc2c70719002e25a800a8bdb052449044f5927a26840a68a2488c306244378a48857b08542e0426184c2186c51c82bd1455018e230841300c50b0616089c3057626ea160c2bf057226f2130c2bf0581095e2f684f50c7d085610a825704c118264da8609131d18fe4d88111022a249a160c2b9058228ba30dc2bb058628b21d1c1b9074518260a388c68c0f1a241b4838e86b30b1c1ac42f381a60bca2e0c995075e24e22dec6090ffd16ce21189990b6612b22d4c41b0526105421d44c784ce1d22130c25f0c35085612b82150f79095e130825704ca1d8a25ec5bd048e09943a84497895212f224ac1cd05c2125424b84990b52131a24ac2e10c7e2cac2c584950b8116f63e782610ee9130e3e082610ec904ce12b8132845b08b459444bd893e12ac3f34133894604ca226c9b91196051c4ca4347919e28940ab893c84b7181c43a421584ae096c3a7402d805a174a099c35d02660854563402d94e62a9401642239652088c1a3444b88462c821fec4bd0ba62a9409983b9076e113424d84c286bf0ff41af85bc842b08542254095812a0ffa0a2c939137205144ca464995ea26ba22bc457134518b63168a24837b27bc0de89dc829718740a586268ad700c42b581ca8c8b06bc0db89e888c30b2c5658460892301c40348358881312444c04263836e) (q (ReplayFast.packedGroup 6 0x9b400987d50fa21f4c3bd847103fe1fac211843b08fe16643a9409d89d21eb2045c03d014900ce0d4847f0b39004e04e826f04da07fc0098a7b087600cc04540a580120fca045c9f5033a1e543c9842308d61faa019c26d002610ec53d827d04de09e41dd84b50b9e00cc0fc85c300ca068c1c585e10295019613282cf14b6171455f8407044a0aa44b4403384da027413e826f04ea09e40098a7b0776029425a843b02020ecc04581ed018e034c245853b16120cac243806d0b462cb4019806509ee06ac1e9864f148d034e0a8843a818f170c0a840a58b9e10ec1e183c501e6170c14880a501a600f406340d381a610ea0a5c14b0b7105462e2819d0f2a1e4c0f0878e829723dc39c8407033a2844259879481e70f0c03584270c561322069c793101a060440a40a588761e5414c880f033a029447940c794b60b3c25985b8802709f4136826f04ea09e40d4847f0296004c20a8b27150e009c2b380c6802709f4136826f04ea09e423f81a902960eec25a840f01a611fc0d48419034e185c00985bb05b2296c2e2808b01e6095411283d312d9004e55f83c30025034e543802701fa031e0a08616815b09d413e862b0136031a04ec09d04da09bc34480d30e0202b406340d3896a1782056c0d310561e5c41783bb096a1d8c05681bf0b56146204ec26d105e09f4136826f013a10ec0d4847f02961e5c41581a903fe0eec3b1845d039a054401e881901f22bfc40f8a3110220294447844e82a320ac0fc83c31022207c21a833b01e5052e2e180cd01520cac01189da813b09bc1368797033a101453d826f04fa07fc128809d0916170c29185c908360cac4d4861102ba2612030c3df07b601820a1c00907e1049e3838835107205cc1df81310286201c09e812704ee25f20a1c26d077e18e2097c137025e1b4a09bc1370d96050c0fc86c70d9a16543684137826e050e36481c102861b0a09bc1c1027226b409e812f0da60f0c4d1412f8c7a0702093c25f0c8d041609b863481ab24a446d815f123d027e1ed800880d7027c00483db077a0da4135826d0ba201ac097820303ba1edc0a840a189160a0204fc00907b604f4035c5d10679014e029833c807312943cf4009813e0284030803900120f74137833d01aa1d540d483bd00d503560d4834b090a0d241a681f9023e0404081806f0052008421b82ab0152035416d832e81ab0a5439f84470e661bfc367871b029611c41fd813903a20d7423a40a1827a027e136803880d72d14182810101fa08a41d8406180120f7401c826d1699014e28d81dc807709341404039877a00e4029874300120f741e881c90e7e127c39d870d007604bc4e883ff067a05742f485e70d121bb42b285610a6e24fc177879f01dd014e1de8061007200241ee809f00a601aa04fc22300d704f438181391345018601c800907ba052c030822d0e1e1cf416989d104d6057c3aa890c80c30cc4030810503aa1c3c39e87410b961cda01cc3bd007200241ee80a1013e049c1028607071a0a8c1aa881301aa01ac034823f0502161424e4127892e049a04fc09f020a08161028131042621043ff82df0879084e10985e70bca156455683b905be20f43df87db0896211204fc131013e16242c685370bd6125c10987ff0f96218425c8446842711b41ff8a751005028601c81311092222c05088570c4a162c2b28aa10ee9028601c8009066222340508105100a1f3c1188213111a222c442842310f614cc3ba40a19092219c1ae85630ee900e61de80a100120a342e98aa507ba0f44221813114b200e2146c9990a21095e3608a650dbd09460ce85c4814302841a8844680130ef4004420588da11cc43f4053840a014c09c86f083ab014c38483f70dc5014e0ea8052844701840e4c70d0e3a1cfc1ae86430b1a17ac1ff873a80c3072412b822300c21794546422d94da0af438942238e76129c38c406189b20c74030420587a200ec19680530e1100ee39d803b0e7d080e0e48257135a072426584e108f60d5c38e41c98e3e1d0c3ac870e80130dc4004403982620cb44238303061a266401c85d310762a944584181833a0c5a0a5c46708ca1ad209bc6190d5e1aca09ac4790929049e0938831026218942c685eb07061f6a093c1310295028624f877e813f0ee445882df1071018638784a70e0d014e39e84a715622af438c8713156a0f0452687308013027c093820300120fd41e283c30e2a10a438e8ac70b1615a413785bf0da1002639f874308da0ab41ff85e908da0f2438682df0bca2ab41da84990b5e0ee41b0849b026e04d409785e70ab214dc2b085690aca14e424f85fb0bfe0f4437681c900120a34177815d02ee08ac2898181040900262fd85ff0e1a0f241e883c10e2a10a4176800900c2028459289c71476014c537420384060fd41e283c31332174c55282230e0a2b1c38342239332174c55285db0ad20b7c3ac83b904461c42101c3d1045a080c4cc85d314a609441ff870e84a309440ea86ee84a3080c1698137026a04bc4cc85d3154a1a4416f85d90a6e0fdc128828d85820ed44e489bf138a0d842aa8333125222dc34487b706090946252815d0f3e1b7a116c2031332176c2e98569154a294c1ff870f05be1d641dc871f07821c5c111c46f066a271c0af831484071c2c0ea874082e308b40b841e1933217642ac846b0846) (ReplayFast.packedGroup 6 0x3c272828900fe24044778b0d0b69023600f804b009200cc47a81af11c6042c54f408b803e012c024803311ea06bc471804d120600fc44a802f00ba1f942fa808d0c01017615882b512020db4483401f803e0174045818f11e1017e02488e3009a240c486837d120e0de402d805f07660f6c485408b80b600741b5407f824603440be83bd1215002e05089af0166257c056800b0c06262413d89fb0216282c06580410b0e09dc53b88710616038c4ff8933140e230c502835b043600c411e82bf141a15ac0a381d703fa060c11d400b9416282405089af0166257c03f8933020e22f405685a701d2280c00580d90fea22243c18af11186281c47c89fb016a0ad404e818f13ad002e05089af027a2814005826b14c5002e0748a03056602844d780b312be01fc4998107117a02b42d3804101fe09ec13b842d13f627fc0d0800b011627a203fc0e9140602844d780b312be1dac147837306d228145008a07048601fc44e40e9941202844d780b312be02b452e8585085a169c45e8379070a27fc13d8a07169627ec0d0810d126627a40a3821b044a08e42cd40e3864e062a059c0ad0166281406c82e2816709dc58d89890d1224cc08e816d015a27fc2c889fb0222072c27c855b01fa1f64013837914160e2c1c38a03140e011415a85a702fa161c05980cb01c615ac1508a67028d038e1868243141615fc1c5866681b7145c11b857c815b02b405089ae815b282c1ef8a0880ff0ba4175807f1185028e18f8380814305b405085df0bfa028c185828f0361028e504816d014217f407980a102da177c2fe828f1266036c0b680a10bfa177c4af8a0b0f06281404180ad0146037c40084fb0a2a05dc1e883d3140e04b42dd836514062be450040db814205b42fe80f901c627ec0b680a10bbe17f407c895f14161e0c50280db010602b402080a307a6281c50483690b0a24cc4ff80e909fe206c56289d70322051a07cc02f01e70c2c46140e38142257c505816d0bfa177c04180ad014627ec3c18a0501b6010429589d7148e15bc0a340db857e0acc15c8a0714062804055c32b070a0e02050ca0b02da02ac0508689040e1f0c0d840a1815605b4050898907aa161414040a181b6038c1c58a0306f202ac0af88f907aa03cc0508a07056a011407c81750c0903e650382b501c21552079c9fb0356051c0dd81d7030606940fe8a0d0822276a071c1030157036c503816d0042037407180e7040e26240af88f9015a02ac193832b140a280c1e9804501e6047c0808933140e01a405481fd028e2b8a079ca07057e038c49980dd01e502ae073898902be23e40b680e3040e24cc06e802101b6281c0558069019e28141e982bf020203ce1bc855481b7068c50540ad8166031405583271409028e084810f12be02863448932813b037c40d821d1691022e10d81af0bed0196255824a807b012430b40398912120c22a403391ea0894471401384de00e405180a1002609e413a826d04fa04e401e87b300662a1c0a0877904622632019c0a304fa09b413782790026028401c803d0f66022c3d181f90272170c01987ab00ca13440ee80f30f5e216c0fd876680cb09bc051827d04da09e400980a1007200f40fc81390f66022c01987ab0f46134c0568065013a036c24883590f5e0e4421185e1134901963d585c30752068c03240ad8f4613a40fd809d84fa0272019c7a303f211fc20b803309d2027609e814c807b07fc0fc821703a216842a285430a4a14dc31d803d0116213405680f9033a213c23f84170066027207cc21703fe16842a1853703a21514292863b015a21542528139045607940b0813d12e902b642a84a5032a0974113408b87860e9c052403d83a2085c2d085450a4a18ec01e884d074e002201ec1d1042e16842a285250c76151c287858d02722b342228a97027a1c540b98977044a059a01cc0ad0072028c00980a1042e09bc136827d03fe04e404580f90f3a216443285a10a8a1494082803d10c104162428a490f5a0c7c430847115222a5c31b885c81f304e410b84b106ba1cac2b985c7053a0d741cc84490f45022e050826f04fa0f140458a31014a1ebc430887f14f617440b540ad8072028c050827d015a022c004839710c2005439d40ad8146004c050821704de09b407c80ad053903e63d188590272065c45840ad8146004c050821704de07fc0568399073a0e6c3ce867b0cee07442d085930a8a151c1b083630a4a1634566844505ca2a5c0f48199033616b2056c039090a028c00980a1042e09d4137826d04fa03e43ce85a10a8e163426f812705e604f438e80ad06d2052207cc0a1094a004c10b80f902722b041ae872b0ae500e6136826f0146028400981ff02720a7401c879b0f3a04dc09987788073085c0e880390bad03ce1e8818909d20a5201cc5450a86149429b863b109621543e080f90071034e10a81048147004c050821704de028c09b80c7842e04e440585d70ba6151c25d858d087e2b32050c01304de0284212874503a2091435840a18056004c137827d03fe028404587890fc2074431d8521155a298409c82e110f1022e0fc83c5011502863f7802b04fa09bc13a82790026028422e875a814300ac0ff80c703f200f440187e90732272c09c899d0142109c483816115fd031e01587890fc216f40e884710c76147c249401384de))) (q (q (ReplayFast.packedGroup 6 0xdf450f8a2705b20574195899500520822012c0ad004a26e402283d1000e259c04f8939020e00c402082d902ba036c4ca848b0016030c52380251372001c4b3815d132a03445108a2705b20acc15c8a1f01562872061c1ad036627bc2b789dc804b0094056ca27018628840038967013e24e406f81070082031405680dd0256298c47f80bb144a2b0c45e85a701ae002c1b28a1d057206844f781ad01a9037605680c5018628840038967013e24e406f8107006226e416c8b190412036c005832b01d6287c27f828b035a06cc0de40ad800e259c4ca80ad132a03140618a21000e259c04f893901be041c020816311fe14ec3e6827d04f6232c1d7832b0016283c0608a1f036e1ff2062c00712ce0314095842d132a058c41488fe818b030c510800705b2001c4b3809f127226e406281df01be041c02080db01d613fc27d852d0a2a05dc0fa81fd001627bc0d6858f0686082a06dc09f002f0c2c00b40d5800a2a3a061c0c3110e26e2061c0c3132a001c0ae896681a3289c3c180cf800e0b62061ca270f06001c44482d8816728a40c689ee805318840fe80290015027e04f8b4b144e027c0598995013e001c4b3816314ee032c47f40b387be289204fc00712ce26e404f80a382ba265204fc007051e0b62044c0a31439011606280451441013e05e80d51195013620389ee808b02f405b8045119623fc1a487b6808b030c05e80b713fe232c47f87b714fa0bc417f81ee800f001c513403f875e2652014c1ad13dd00961f48a24800f068c0038029004a232c05f827d13fd00a601488cb004b001c0128a24805301345078a230232013c01f8995000e04740228a1f071603a42bf89fd0052037449c86c5144202841758a1d016601445474045809a283c5118119056a00bc0228089158a13fc02789950ff21a2449c4089809a0142027cb1b000d013613d8006807f001c3448939132a13d41d7802581a20b72004c5531439001e004811f0012109c4dc800707a2068c2678a25132a057c47f80810501001e004811f013e287c00489b901ea03cc50781150112288c074803f06562a5401287f313fa287451088cb009a013c003403f813e287c0448a2301d226e400480f501e600fc4fe804c8113027c50f87a5132a0b2400489b902be2ae404488fe813f068c00489fd14460ad44dc8045001203d4079811f009b24e40268a2280a3283c0da809e809b26e40188117148e283c4dc811702ee036c0774009937203d40798379070e0e2c5118a1f022e011415a8689127200c400480e1119601340288376813f033c4ee404d94460ad402289b9022e0f442678a25009a020407888ff05d20bd45898a1d09e2153404f404d9372288c2678a0f1272045c005804d036e0ce43c184ff0ff22652078ca0f127200c451180f114522cc40dd87a681c31a241c3838b143e26e407980e1099e17cc51288ff0fea057c4ca40e19272288c15a83790aaa037407087c3132900261c389b90012133c200899502be0f5447f8021161500260798387144a002404340f5818a02f405b8a21119617cc47f40f38d1205142f8837a81d30afc05886c51441013647f89b9141e057c16c8a27132a039c55c8a231372002c01781b7018617842b38a1f0612013427883d1099e2c4c174833e80af04341be8a1d14520adc017804101d227fc07c80f50a6a153c2a5855b053e0a6c202840708560c344f780f300ad03e60208a29143a0df408680e913fe0e5c15b802f01f2156c2bc83a1166210bc26b80bd04fe26e207cc0e913fe0adc017829f05361014203841f08420c344f787a701e707cc05a88fe81d30adc01780bf0372138c26b87a709da156c07a841f053d035606280b7144a288454488fe819f283c0d7819113dd02ce022803f152a287a058c2b50576287c1428a1c815b05744dc40a1896e1fe204fc28305620a2204dc2570e85013602282b50099022e142832105ee1fdc2098185050e114a040c08116120c9c17d82a4811300a454d40878d72021c37b81cf0db21c94390845904b1021e39087250dce09b41fb872680eb1c5434e873480b7026c19280b080b31c7437a861f0dea1c7437282170ba901261f58008808f289c49f815711a100560248791008e1e3c0978795073200543bd4049825e04f40988b4f00c2268a023c797008e1e443c984590f2a12ec2ed85d90ba62b442b0855914a60ffc3cc80590f1a0f1c02483950c19016618985b30b5212b2024c3c7072a05ba023c7950092127c3c98a8d0bca2ab402340498f320e9c1e1838d05261e543c9858308761dec0b882310eed011e591812e807b033c0434003800605fa00ec003011100060018000803701d4001caf300b60164001817d0079000e045800307be007400d8047009204ec10f40038036007409d800281330f8c1f48a48811b12a45974003808e0124001897102c6268a045caf3007b011c01e407f83260cf202fc69d1566070c34c405d87be027a026c11501860d3a025c0cb14ed00ce4b2815d136d007e182868901a9003e29e80ea8007079c00188fd04e6000c47e800f11de225447f815504f2002c0ec85ee801f000c13d88fc8007007c00188dd0092238c02f804b0066166c08588f5035e08e2001c08b00be012c024803311ea06bc471810b009a240c02c801b007e026402e82e9011a141c2ab80fb0006) (ReplayFast.packedGroup 6 0x484498807513be00c410d80e7047a27844f1856703ee173a03ac07511e101e625a807711e2033424580a9130600840ae80fd12a101de0b089510bc201d60af8982802709d40f88527004e004c0e9848b11e212d407e8074802707c4009406d816e01b403e88f080eb05844a8406d934e02f445f4013802609c2012c27504fa0094036807d024a0512012c27504fa009432540738d120772012c27d04ea141400183750c5d007613c827d003a182c3448074803b09e400e88c504fa26cc03e88fd02be263413c827d00ea00742f888c4803b09e413e89b3002601cc1e880751432068c2348a17004a23f40af898d079a0c6c192801d049e17842948452803b09f413c84691432004c1e889b3142e009447e815f131a0f341928075003a14a42f0407592c626cc52d815d09162632039c27904ea000c13e89b3017a01d40bb851509de01cc0ed81c513b101d61878689042101ce5458091131a01e424588fc80670c2c019823500130a3c185800880c70084054406184ee000c0028008800f0f0c1d380070149017e30789cc80bb0034524405b934625c40b1890c80b3076403d826280af20ac10b87fe806700cc4c94055817e2b92003c26d04ee001a028c061009e16140288b170c99014602885850005014612980a70c5d013e0308b36809b0ef41a483ee8093209c445403f9636216c052403d88c200da006c00d077d006600c86bf0d8209b401e4019807e1afa006c00d0092013401c86c1048e026c3a085d90a621cbc00c86ee809309b4024404d8092003413687428093013402c835d00921c0435f81cf0b261bb2026c049001a1d0c02681f90e29013602482e10d7e1c043768acd0a920fe2024c4c9001a109401e404194f2174c5528164807b1b04359826f025e031c358400d801a00f437580950dd100f6006803d007f1af404a86ba807b003423387dc801b00f4380826b0d7e04bc39f83bd010e003438e86ed0492179c2ac803f00822c8401c40418492179c2ac841b09661cb42318433026a01d201fc34100710036188857709ba0d740468399001a0f5a01ec19f104900e601c86df0b2e1b6c01c86df027e1b7201cc26f0dba04bc13686d7018e1b52014c269000d00961ee80808047188c319401b80be293200bc3e70091003e415850d10a1002620189a2800f034c001c003000e013c4dc40078006001c47f80bb016a02e451088cb13fe289c1f2805b1449001e1858003119603045108a27064e0f942c3818a8007000c51383d1000e259c04f893901be041c01480251446001c4b3800914420afc04f8939020e00c402084ff158a003c507809d035e06ec4ee89ef1452060c0e3400f800e259c020809f127200c408380251446002451082bf09fe2b14007837d143e0de400184cf04fe002c0dc81ad0165003e0128a23000600245108a27057e133c1e8800712ce027c49c80df020e010406a800f09f2140428185510b360e8411987d6801f001c4b3809f1272041c06f800307a200a45134009944e002400382d900060f440078261143d003e00d800900060f440128a23000e259c04f893901be041c02082b5144e035406780d9002e287400280251446001c4b3837d056a027c49c80df020e2b9c4c3800f05d210bc1a98a288037002400380251446259c00d8a1f06fa0c3404f893900460b6406c8a2700060f4406f81070082035400b8a1d0536157427d8029800a03aa011c02514460ad450f801b863e289a004c009144d005e166801a8013000c1e880251446002415782bf01c62882004c003004a00a450f80391442133c004842d14c5002606580251446001c4b3837d013e24e4083803100822654004830d0616232c00b803f00e60b4401e8a290152008c02884d70ab6068402682a080a302ac028403f813e24e4003896700361202004c0cb000e259c04f893916661f343f9807711960ebc004803d011e006e0d580510252006a01ec1df000e259c04f8939020e00c402082d114520a5c0fa89fe80730094511800712ce0f4419387f301c6232c16682d500ad00a60018025000e259c01489b9099e1e0c051402980060cac1e880cb161e0cdc599832911961f344ca808500520b1c07140299442289400b803908a60c041624017800e259c04f8939020e287417580a080070094511809f000e259c0018029144e0df450f803d002e027c49c8b0f066e00fa01ec00300520de40038a27019e23fc4b3809f02c6265452e803c808b017427a803d962e0d1a014c003000e00a401e827b05b100f604f80db0616289c065834707be2bc2014c00300520094511800712ce027c49c8107006201041bb8a0f004a288c0038967013e24e4083839f0af215ec28184fb0b3608bc1834029804a288c04f82bf05760b0c0588a21143a28a454e82f905ea0d1a001c029004a288c0038967013e24e406f81070aaa03ac15f82bb05860ad405884f9144228745148a1f05ee140c190859b011627bc1128a0f007a000c16c4029804a288c0038967013e24e406f810700820de4513837d143e03ac27f802915c6225c0448a208053001c4b3809f1272037c08380eb0a0215440128a2306fa287c513837900aa0e9401489b9008a283c59881af00c627ba022c045145202ae0dc827f13fd011600389670596103447f8163132a2974512402982da0094511800712ce)) (q (ReplayFast.packedGroup 5 0x1c0278004800f001c00b812f0016006200bc26b0051002e10080130015003e09e800e802304f4006c00f001a1a2413e827b04ee16040108b0300cd003600782770006016c007827b1432003c13e800b001a04640078093134606dc008802f00f6053c0ec805900aa077c15f82b50f9a11dc51f401186162342006c00f001a0264522400f801a0294007836700bd003e008800f001a005c59e4011801e297c006400f801a003c03582d6801f003c00685d10285003e014800f001a005c16b400f84d6003a006c0290046007c344800d0202040c0348021012e127402e400d84d6008c524800d00222924006801f06ce008c344801b061600da00dc01b000e00f421885b10e71008e00f86890b4e161c08e837f005209dc0e9818f04f601842798038803f00a419e80130b4e161c00f83ed000e10e41f0401f871e007c01183050066003416b4023803e004c13d805b0616012c033401f84ea09ac13b8273067a002c50c8103001e04040138021003e01bc03481a1031e025c47b807f007204bc10e81e311e10076009803a802b0c645a5803a802300540578010802b01cc008c9d108ae16140a94009861600241bd400f8202040c0348062800f005400e8023001e174c552873d05ce218c0f58853000e04c452c804d1085001e011801d002a003c2e98aa5000e1cf40f581310bba142426e85d90a62176c57686a30d3e21b40b98adb14b20a9c1dc83b702b2056c1eb82bf01820d1443b82e509360d8c08985710a5e13f4008832301da061c110401584da008c0038031005a00ac01280410ba62a9410781eb102a20341378014805b00c4011801d001e00b44164015878e006c00a404180461304003402b8272008c01580068063008c00386fd027200ae02084be804b001c22f882080471d34011802504da1bf200ac015087600ac0038447159e2082012c023003a1cf2011c023000e099c00e826d0ee5007600e802b01ee001a00ec02b09561dfc003400f800e2bbc43b40078e761ffc003886b026205cc007882b04d609b43d7888b095605a4428800511161ffc00e801b10fe096c3c0400f8e76001c43581730ffe00741208065111609bc3d781f9001d001e00e8447000e012401283c10062029413e817b02f21dc439d813104f60a5402184c50f95010e4c58b1b049a2c5c1c98669075900c61d3801c804b2144003888b0aea1ffa003c007003b1ffc106888b04da21844158057027212bc13785d70f5d004e0e2801d04fa004c4d382750006086401280388027009400e82750006004c10c80388027007413a800304fa004c4ea804300f207d403688f102c201dc4a880710236) (ReplayFast.packedGroup 2 0x3800300a200240028011001a2a4c45e80e50002020c00581dc80131a24002c0110006002c006826b007e09340ee805301920dea001c003001600d2001c005001e00341268003003a100400481dc8017004c13b800b001a2c5c0038015008d002e0058277000e2d2c02280048017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16521 : (runProg 6 (evenMask 217) (s16521,get4 s16521 0) p16521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s16521 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5505 u91 91) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1186,(R (R Z7666 u64 64) u128 128),Z1186,Z1186⟩,(R Z2581 u58 58),(R (R Z4132 u86 86) u91 91)⟩,⟨⟨(R u65 Z207 65),(R Z5865 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R u96 Z1658 96) u128 128),(R u117 Z2844 117),(R Z4666 u126 126)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z7015 u64 64) u128 128),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,Z1967,Z3420,(R (R Z4824 u78 78) u126 126)⟩,⟨⟨(R u1 Z823 1),(R (R Z7306 u64 64) u128 128),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2212 u47 47),Z3730,(R Z5215 u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5573 u114 114) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1310 u58 58),(R (R Z7758 u64 64) u128 128),(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2670,(R Z4278 u90 90)⟩,⟨⟨(R u15 Z290 15),(R (R Z6747 u64 64) u128 128),(R u15 Z290 15),(R u15 Z290 15)⟩,Z1790,(R u57 Z3001 57),(R Z4718 u120 120)⟩,⟨⟨(R u68 Z581 68),(R (R Z7067 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,Z2009,Z3538,(R (R Z4885 u78 78) u120 120)⟩,⟨⟨(R Z964 u91 91),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,(R Z2266 u42 42),Z3786,(R Z5295 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5703 u120 120) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1447,(R (R Z7842 u64 64) u128 128),Z1447,Z1447⟩,(R u53 Z2725 53),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u4 Z347 4),Z6823,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1837 4),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z4767 u78 78) u86 86)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z7172 u64 64) u128 128),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z2046,Z3591,(R (R Z4902 u78 78) u124 124)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7473 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2432,Z3840,(R (R Z5371 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5812 u120 120) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1517,(R u53 Z2759 53),Z4511⟩,⟨⟨(R u1 Z392 1),(R Z6914 u47 47),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u53 (R u45 Z1885 45) 53),Z3341,(R (R Z4799 u78 78) u91 91)⟩,⟨⟨(R u15 Z710 15),Z7243,(R u15 Z710 15),(R u15 Z710 15)⟩,(R u57 (R u45 Z2100 45) 57),Z3651,(R (R Z5111 u86 86) u120 120)⟩,⟨⟨Z1130,(R (R (R Z7565 u47 47) u64 64) u128 128),Z1130,Z1130⟩,Z2485,Z3880,(R (R Z5462 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5533,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1204 u32 32),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z1204 u32 32),(R Z1204 u32 32)⟩,Z2634,(R Z4186 u86 86)⟩,⟨⟨(R u65 Z218 65),(R (R Z5870 u120 120) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,(R Z1734 u42 42),(R u117 Z2848 117),(R (R Z4683 u114 114) u124 124)⟩,⟨⟨(R u4 Z551 4),(R (R Z7031 u46 46) u47 47),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1974,Z3456,(R (R Z4845 u78 78) u120 120)⟩,⟨⟨Z869,(R (R Z7342 u64 64) u128 128),Z869,Z869⟩,Z2224,Z3737,(R (R Z5220 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5581 u120 120) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1364 u31 31),(R (R Z7768 u64 64) u128 128),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2674,(R (R Z4298 u90 90) u120 120)⟩,⟨⟨(R Z328 u79 79),Z6774,(R Z328 u79 79),(R Z328 u79 79)⟩,Z1814,(R u57 Z3011 57),(R (R Z4723 u124 124) u126 126)⟩,⟨⟨(R u68 Z589 68),(R Z7079 u47 47),(R u68 Z589 68),(R u68 Z589 68)⟩,Z2018,Z3546,(R (R Z4889 u78 78) u114 114)⟩,⟨⟨(R Z969 u91 91),(R (R Z7422 u64 64) u128 128),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u106 Z2270 106),Z3803,(R Z5304 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5707 u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1472 u61 61),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u53 Z2731 53),Z4374⟩,⟨⟨(R u68 Z361 68),(R Z6845 u47 47),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u68 Z1853 68),(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z4775 u78 78)⟩,⟨⟨Z655,Z7191,Z655,Z655⟩,Z2058,Z3596,(R (R Z5077 u86 86) u90 90)⟩,⟨⟨(R u68 Z1015 68),(R Z7480 u47 47),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2449 u79 79) u109 109),Z3860,(R Z5402 u90 90)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5838 u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R u53 Z2763 53),(R Z4540 u120 120)⟩,⟨⟨Z461,(R (R Z6931 u64 64) u128 128),Z461,Z461⟩,Z1924,Z3355,(R (R (R Z4809 u78 78) u91 91) u120 120)⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z7277 u64 64) u128 128),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,(R u106 Z2175 106),Z3684,(R (R Z5176 u86 86) u126 126)⟩,⟨⟨(R Z1153 u31 31),(R (R Z7577 u64 64) u128 128),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2493,Z3884,(R (R Z5479 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5540 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z7717 u64 64) u128 128),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,Z2646,Z4218⟩,⟨⟨Z249,Z6201,Z249,Z249⟩,(R Z1761 u114 114),(R Z2881 u64 64),(R Z4693 u120 120)⟩,⟨⟨(R u4 Z560 4),Z7037,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1990,Z3467,(R Z4850 u78 78)⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z7358 u46 46),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,(R (R Z2239 u105 105) u123 123),Z3756,Z5228⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5661 u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1398,(R (R Z7822 u64 64) u128 128),Z1398,Z1398⟩,(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z4314 u91 91)⟩,⟨⟨(R Z333 u79 79),Z6783,(R Z333 u79 79),(R Z333 u79 79)⟩,(R u4 Z1822 4),(R u57 Z3015 57),(R (R (R Z4753 u78 78) u86 86) u91 91)⟩,⟨⟨(R u45 (R u15 Z603 15) 45),(R (R Z7094 u64 64) u128 128),(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,Z2030,Z3566,(R (R Z4894 u78 78) u120 120)⟩,⟨⟨(R u4 Z980 4),Z7439,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u106 Z2281 106),Z3826,(R Z5309 u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5748 u120 120) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,(R (R Z1498 u89 89) u125 125),(R u117 Z2740 117),(R Z4398 u114 114)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u68 Z1860 68),(R u95 Z3257 95),(R (R Z4782 u78 78) u126 126)⟩,⟨⟨Z663,(R (R Z7214 u64 64) u128 128),Z663,Z663⟩,(R Z2077 u120 120),Z3633,(R (R Z5087 u86 86) u90 90)⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2454,Z3868,(R (R Z5427 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5851 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u53 Z2810 53),(R Z4598 u114 114)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z6958 u64 64) u128 128),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,Z1954,Z3375,(R Z4814 u78 78)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u122 (R u106 Z2179 106) 122),Z3691,(R (R (R Z5188 u86 86) u120 120) u126 126)⟩,⟨⟨(R u95 Z1160 95),(R (R Z7622 u64 64) u128 128),(R u95 Z1160 95),(R u95 Z1160 95)⟩,Z2502,(R (R Z3986 u78 78) u90 90),(R Z5493 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5557 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1299,(R (R (R Z7731 u47 47) u64 64) u128 128),Z1299,Z1299⟩,(R (R Z2665 u113 113) u123 123),Z4250⟩,⟨⟨(R Z277 u86 86),Z6733,(R Z277 u86 86),(R Z277 u86 86)⟩,Z1782,(R u57 Z2926 57),(R (R Z4713 u120 120) u126 126)⟩,⟨⟨(R u4 Z566 4),Z7053,(R u4 Z566 4),(R u4 Z566 4)⟩,Z2004,Z3491,(R (R Z4872 u78 78) u120 120)⟩,⟨⟨Z922,(R (R Z7382 u64 64) u128 128),Z922,Z922⟩,Z2248,Z3763,Z5234⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5678 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1415 u32 32),Z7835,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u4 Z340 4),(R (R Z6792 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u4 Z1831 4),(R (R Z3075 u58 58) u64 64),(R (R Z4761 u78 78) u86 86)⟩,⟨⟨(R u45 (R u15 Z615 15) 45),(R (R Z7136 u64 64) u128 128),(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,Z2036,Z3577,(R (R (R Z4898 u78 78) u120 120) u124 124)⟩,⟨⟨(R u4 Z989 4),(R (R Z7452 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3830,(R Z5333 u90 90)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5800 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1507,(R u53 Z2755 53),(R Z4502 u124 124)⟩,⟨⟨(R u68 Z378 68),Z6886,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1865,Z3331,(R (R Z4792 u78 78) u90 90)⟩,⟨⟨(R Z675 u46 46),Z7225,(R Z675 u46 46),(R Z675 u46 46)⟩,(R Z2081 u120 120),Z3641,(R (R (R Z5098 u86 86) u91 91) u120 120)⟩,⟨⟨Z1090,(R (R Z7521 u64 64) u128 128),Z1090,Z1090⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3876,(R (R Z5451 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5860 u114 114) u124 124) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u96 (R u95 Z1637 95) 96),(R u53 Z2820 53),(R Z4614 u126 126)⟩,⟨⟨(R u15 Z512 15),(R (R Z6981 u64 64) u128 128),(R u15 Z512 15),(R u15 Z512 15)⟩,Z1963,Z3412,(R (R Z4820 u78 78) u114 114)⟩,⟨⟨(R u96 Z803 96),Z7297,(R u96 Z803 96),(R u96 Z803 96)⟩,Z2189,Z3725,(R (R Z5206 u90 90) u126 126)⟩,⟨⟨Z1165,Z7641,Z1165,Z1165⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4038 u78 78) u124 124),(R (R Z5500 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1189,(R (R Z7672 u64 64) u128 128),Z1189,Z1189⟩,(R Z2582 u58 58),(R (R Z4166 u86 86) u114 114)⟩,⟨⟨(R u65 Z212 65),(R (R Z5866 u124 124) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u1 Z1663 1),(R u117 Z2845 117),(R Z4674 u114 114)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z7021 u64 64) u128 128),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,Z1968,Z3422,(R Z4825 u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z7319 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2215 u47 47),Z3732,(R Z5217 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5578 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1343,(R (R Z7762 u64 64) u128 128),Z1343,Z1343⟩,Z2671,(R Z4286 u90 90)⟩,⟨⟨(R u15 Z295 15),(R (R Z6763 u64 64) u128 128),(R u15 Z295 15),(R u15 Z295 15)⟩,Z1799,(R u57 Z3002 57),(R Z4719 u120 120)⟩,⟨⟨(R u68 Z583 68),Z7071,(R u68 Z583 68),(R u68 Z583 68)⟩,Z2010,Z3539,(R (R Z4886 u78 78) u124 124)⟩,⟨⟨Z966,(R (R (R Z7396 u47 47) u64 64) u128 128),Z966,Z966⟩,Z2267,Z3787,(R Z5296 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5704 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u53 Z2726 53),(R (R Z4359 u91 91) u124 124)⟩,⟨⟨(R u4 Z351 4),(R (R Z6828 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u4 Z1838 4),(R (R (R Z3183 u46 46) u58 58) u61 61),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z7184 u46 46),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,Z2047,Z3593,(R (R Z4903 u78 78) u126 126)⟩,⟨⟨(R u68 Z1006 68),Z7474,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2433,Z3854,(R (R Z5386 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5813 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1518,(R u53 Z2760 53),Z4526⟩,⟨⟨(R u65 Z415 65),(R (R Z6916 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u53 (R u45 Z1888 45) 53),Z3351,(R (R Z4801 u78 78) u91 91)⟩,⟨⟨(R u15 Z716 15),(R (R Z7247 u64 64) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u57 (R u45 Z2102 45) 57),Z3671,(R (R Z5113 u86 86) u126 126)⟩,⟨⟨Z1135,(R (R Z7566 u64 64) u128 128),Z1135,Z1135⟩,Z2487,Z3881,(R Z5476 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5537,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1207 u32 32),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2635,(R Z4190 u90 90)⟩,⟨⟨(R u65 Z219 65),(R (R Z5871 u120 120) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,(R Z1736 u42 42),Z2869,(R (R Z4686 u114 114) u126 126)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1976,Z3460,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨Z882,(R Z7350 u47 47),Z882,Z882⟩,Z2233,Z3738,(R Z5221 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5582 u120 120) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1367 u31 31),Z7803,(R Z1367 u31 31),(R Z1367 u31 31)⟩,Z2675,(R (R Z4303 u90 90) u124 124)⟩,⟨⟨(R Z329 u79 79),(R Z6775 u46 46),(R Z329 u79 79),(R Z329 u79 79)⟩,Z1815,(R u57 Z3012 57),(R Z4726 u124 124)⟩,⟨⟨(R u68 Z590 68),(R (R Z7081 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,Z2021,Z3547,(R (R (R Z4891 u78 78) u114 114) u124 124)⟩,⟨⟨Z970,Z7428,Z970,Z970⟩,Z2273,Z3806,(R Z5305 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5723 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u53 Z2732 53),Z4378⟩,⟨⟨(R u68 Z365 68),(R (R Z6847 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u68 Z1854 68),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z4777 u78 78)⟩,⟨⟨Z657,(R Z7198 u46 46),Z657,Z657⟩,Z2061,Z3613,(R (R Z5081 u86 86) u90 90)⟩,⟨⟨(R u68 Z1016 68),(R (R Z7482 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R Z2450 u79 79) u109 109),Z3861,(R (R (R Z5413 u90 90) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5848 u120 120) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u96 (R u95 Z1581 95) 96),(R u53 Z2807 53),(R Z4542 u124 124)⟩,⟨⟨(R Z462 u42 42),(R Z6942 u46 46),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1937,Z3357,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R (R Z7282 u64 64) u128 128),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,(R u122 (R u106 Z2176 106) 122),Z3686,(R (R Z5183 u86 86) u120 120)⟩,⟨⟨(R Z1154 u31 31),Z7586,(R Z1154 u31 31),(R Z1154 u31 31)⟩,Z2495,Z3885,(R (R Z5490 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5554,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R (R Z7722 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2649,(R Z4238 u120 120)⟩,⟨⟨Z250,(R (R Z6709 u64 64) u128 128),Z250,Z250⟩,Z1765,(R Z2883 u64 64),(R Z4694 u120 120)⟩,⟨⟨(R u4 Z561 4),Z7038,(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z1998 u47 47),Z3469,(R (R Z4855 u78 78) u120 120)⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z7359 u47 47),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,(R Z2240 u123 123),Z3758,(R Z5231 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5662,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1403,(R (R Z7826 u64 64) u128 128),Z1403,Z1403⟩,(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z4322 u91 91)⟩,⟨⟨Z334,Z6787,Z334,Z334⟩,(R u4 Z1825 4),Z3072,(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R u45 Z609 45),(R (R Z7117 u64 64) u128 128),(R u45 Z609 45),(R u45 Z609 45)⟩,Z2032,Z3568,(R (R Z4895 u78 78) u124 124)⟩,⟨⟨(R u4 Z982 4),(R (R Z7443 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2293 u124 124),Z3827,(R (R Z5310 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5749 u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,Z1500,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4406 u120 120)⟩,⟨⟨(R u68 Z372 68),(R (R Z6883 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1862 68),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4783 u78 78)⟩,⟨⟨Z664,Z7215,Z664,Z664⟩,Z2078,Z3635,(R (R Z5088 u86 86) u91 91)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7488 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2472,Z3873,(R (R Z5428 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5855 u114 114) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u96 (R u95 Z1633 95) 96),(R u53 Z2817 53),(R Z4606 u120 120)⟩,⟨⟨Z493,Z6964,Z493,Z493⟩,Z1959,Z3376,(R Z4815 u78 78)⟩,⟨⟨(R u15 Z762 15),(R (R Z7292 u64 64) u128 128),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u106 Z2180 106),Z3718,(R (R Z5189 u86 86) u120 120)⟩,⟨⟨Z1161,(R (R Z7626 u64 64) u128 128),Z1161,Z1161⟩,(R Z2503 u128 128),(R (R Z3988 u78 78) u90 90),(R (R Z5494 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5568 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1300,(R (R Z7732 u64 64) u128 128),Z1300,Z1300⟩,Z2666,(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z6734,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,Z1787,(R u57 Z2928 57),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨(R u68 Z574 68),Z7058,(R u68 Z574 68),(R u68 Z574 68)⟩,Z2005,Z3505,(R (R Z4873 u78 78) u124 124)⟩,⟨⟨Z928,(R (R Z7387 u64 64) u128 128),Z928,Z928⟩,Z2259,Z3778,(R Z5266 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5679,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1419 u32 32),(R (R Z7836 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u53 Z2721 53),(R (R Z4355 u91 91) u120 120)⟩,⟨⟨(R u4 Z341 4),Z6795,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1833 4),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R (R Z4764 u78 78) u86 86) u120 120)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z7162 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,Z2038,Z3585,(R (R (R Z4899 u78 78) u120 120) u126 126)⟩,⟨⟨(R u4 Z990 4),Z7462,(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3835,(R (R Z5336 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5807 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1508,(R u53 Z2756 53),(R Z4505 u126 126)⟩,⟨⟨(R u68 Z379 68),(R Z6898 u47 47),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1871,Z3335,(R (R (R Z4795 u78 78) u90 90) u120 120)⟩,⟨⟨(R Z676 u46 46),(R (R Z7226 u64 64) u128 128),(R Z676 u46 46),(R Z676 u46 46)⟩,(R Z2082 u120 120),Z3642,(R (R (R Z5100 u86 86) u91 91) u126 126)⟩,⟨⟨Z1093,(R Z7528 u47 47),Z1093,Z1093⟩,Z2481,Z3877,(R (R Z5452 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5862 u114 114) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u96 (R u95 Z1638 95) 96),(R u53 Z2821 53),(R Z4615 u126 126)⟩,⟨⟨Z517,Z6990,Z517,Z517⟩,Z1964,Z3413,(R Z4821 u78 78)⟩,⟨⟨(R u96 Z804 96),Z7302,(R u96 Z804 96),(R u96 Z804 96)⟩,Z2191,Z3726,(R Z5208 u91 91)⟩,⟨⟨(R u95 Z1169 95),(R (R Z7642 u64 64) u128 128),(R u95 Z1169 95),(R u95 Z1169 95)⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4041 u78 78) u126 126),(R (R Z5501 u91 91) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5508 u91 91) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1192,(R (R Z7677 u64 64) u128 128),Z1192,Z1192⟩,Z2613,(R (R Z4174 u86 86) u120 120)⟩,⟨⟨(R u65 Z213 65),(R Z5868 u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u65 Z1689 65),(R u117 Z2846 117),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨Z546,(R (R Z7026 u64 64) u128 128),Z546,Z546⟩,Z1970,Z3427,(R Z4838 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z7331 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2220,Z3733,(R (R Z5218 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5579 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1349,(R (R (R Z7765 u46 46) u64 64) u128 128),Z1349,Z1349⟩,Z2672,(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u15 Z301 15),Z6764,(R u15 Z301 15),(R u15 Z301 15)⟩,Z1808,(R u57 Z3003 57),(R (R Z4721 u124 124) u126 126)⟩,⟨⟨(R u68 Z586 68),Z7072,(R u68 Z586 68),(R u68 Z586 68)⟩,Z2011,Z3540,(R (R Z4887 u78 78) u126 126)⟩,⟨⟨(R Z967 u91 91),(R (R Z7397 u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,(R Z2268 u42 42),Z3789,(R (R Z5299 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5705 u124 124) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u53 Z2728 53),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u4 Z352 4),(R (R Z6838 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u68 Z1848 68),Z3211,(R Z4770 u78 78)⟩,⟨⟨Z653,(R Z7185 u47 47),Z653,Z653⟩,Z2053,Z3594,(R (R Z5058 u86 86) u91 91)⟩,⟨⟨(R u68 Z1008 68),(R Z7476 u47 47),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2435,Z3858,(R (R Z5400 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5814 u124 124) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1519,(R u53 Z2761 53),(R Z4530 u114 114)⟩,⟨⟨(R u65 Z418 65),(R Z6928 u46 46),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u53 (R u45 Z1891 45) 53),Z3352,(R (R Z4804 u78 78) u91 91)⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R Z7254 u47 47),(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,(R u106 Z2173 106),Z3675,(R (R Z5146 u86 86) u126 126)⟩,⟨⟨(R Z1150 u31 31),Z7567,(R Z1150 u31 31),(R Z1150 u31 31)⟩,Z2489,Z3882,(R (R Z5477 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5538 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1213 96),(R (R Z7687 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2639,(R Z4194 u91 91)⟩,⟨⟨Z242,(R (R Z5872 u124 124) u126 126),Z242,Z242⟩,(R u106 Z1743 106),Z2878,(R Z4690 u114 114)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1977,Z3462,(R (R Z4847 u78 78) u126 126)⟩,⟨⟨Z885,(R (R Z7352 u64 64) u128 128),Z885,Z885⟩,(R (R Z2236 u105 105) u123 123),Z3739,Z5224⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5583 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1394,Z7806,Z1394,Z1394⟩,Z2677,(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z330,(R (R Z6778 u64 64) u128 128),Z330,Z330⟩,Z1816,(R u57 Z3013 57),(R Z4730 u126 126)⟩,⟨⟨(R u68 Z592 68),Z7087,(R u68 Z592 68),(R u68 Z592 68)⟩,Z2026,Z3548,(R (R (R Z4892 u78 78) u114 114) u126 126)⟩,⟨⟨(R u4 Z976 4),Z7432,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2275,Z3809,(R (R Z5307 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5736 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u95 Z1476 95),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u95 Z1476 95),(R u95 Z1476 95)⟩,(R u53 Z2735 53),Z4386⟩,⟨⟨(R u68 Z366 68),(R (R Z6873 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u68 Z1857 68),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z4780 u78 78) u120 120)⟩,⟨⟨Z658,(R Z7199 u47 47),Z658,Z658⟩,Z2065,Z3620,(R (R (R Z5084 u86 86) u90 90) u120 120)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7483 u46 46) u47 47),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2451 u79 79) u109 109),Z3862,(R (R Z5414 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5849 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u96 (R u95 Z1583 95) 96),(R u53 Z2808 53),(R Z4546 u126 126)⟩,⟨⟨(R Z464 u42 42),(R Z6943 u47 47),(R Z464 u42 42),(R Z464 u42 42)⟩,(R Z1945 u46 46),Z3359,(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨Z758,(R (R Z7286 u64 64) u128 128),Z758,Z758⟩,(R u106 Z2177 106),Z3689,(R (R Z5185 u86 86) u126 126)⟩,⟨⟨(R Z1155 u31 31),(R (R Z7587 u64 64) u128 128),(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2498,(R (R Z3978 u78 78) u86 86),(R (R Z5491 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5555 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R (R Z7726 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2660 u113 113) u123 123),(R Z4242 u124 124)⟩,⟨⟨Z251,(R (R Z6730 u64 64) u128 128),Z251,Z251⟩,Z1771,(R u57 Z2920 57),(R Z4698 u124 124)⟩,⟨⟨(R u4 Z563 4),Z7042,(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z2001 u47 47),Z3470,(R (R Z4857 u78 78) u126 126)⟩,⟨⟨Z917,(R (R Z7361 u64 64) u128 128),Z917,Z917⟩,(R (R Z2241 u105 105) u123 123),Z3759,(R Z5232 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5673,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1404,(R (R (R Z7831 u47 47) u64 64) u128 128),Z1404,Z1404⟩,(R (R Z2716 u114 114) u124 124),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R u4 Z335 4),Z6788,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u4 Z1827 4),(R (R Z3073 u58 58) u64 64),(R (R Z4756 u78 78) u86 86)⟩,⟨⟨(R u45 (R u15 Z612 15) 45),Z7123,(R u45 (R u15 Z612 15) 45),(R u45 (R u15 Z612 15) 45)⟩,Z2033,Z3574,(R (R Z4896 u78 78) u126 126)⟩,⟨⟨(R u4 Z984 4),Z7448,(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z3828,(R Z5312 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5750 u124 124) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1505,Z2753,(R Z4410 u124 124)⟩,⟨⟨(R u68 Z373 68),Z6884,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1863 68),Z3317,(R (R (R Z4784 u78 78) u90 90) u91 91)⟩,⟨⟨Z666,Z7220,Z666,Z666⟩,(R Z2079 u120 120),Z3637,(R (R Z5093 u86 86) u91 91)⟩,⟨⟨Z1087,(R (R Z7500 u64 64) u128 128),Z1087,Z1087⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3874,(R (R Z5429 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5858 u114 114) u120 120) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u96 (R u95 Z1634 95) 96),(R u53 Z2818 53),(R Z4610 u124 124)⟩,⟨⟨(R u15 Z499 15),(R (R Z6970 u64 64) u128 128),(R u15 Z499 15),(R u15 Z499 15)⟩,Z1961,Z3380,(R Z4817 u78 78)⟩,⟨⟨(R u15 Z767 15),Z7294,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u122 (R u106 Z2181 106) 122),Z3719,(R (R Z5192 u86 86) u126 126)⟩,⟨⟨(R u95 Z1163 95),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u95 Z1163 95),(R u95 Z1163 95)⟩,(R Z2505 u128 128),(R (R Z3992 u78 78) u91 91),(R (R (R Z5495 u91 91) u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5569 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1302,(R (R Z7747 u64 64) u128 128),Z1302,Z1302⟩,Z2667,(R Z4258 u90 90)⟩,⟨⟨Z281,Z6738,Z281,Z281⟩,Z1788,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z4715 u120 120) u126 126)⟩,⟨⟨(R u68 Z577 68),(R Z7064 u46 46),(R u68 Z577 68),(R u68 Z577 68)⟩,Z2007,Z3534,(R (R Z4874 u78 78) u126 126)⟩,⟨⟨Z935,(R (R Z7391 u64 64) u128 128),Z935,Z935⟩,Z2261,Z3780,(R Z5283 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5700 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u53 Z2722 53),(R (R Z4356 u91 91) u120 120)⟩,⟨⟨(R u4 Z345 4),Z6796,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u4 Z1834 4),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z4765 u78 78) u86 86) u124 124)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,Z2042,Z3586,(R (R Z4900 u78 78) u120 120)⟩,⟨⟨(R u68 Z999 68),Z7463,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u106 Z2385 106),Z3837,(R (R Z5338 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5809 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1509,(R u53 Z2757 53),(R Z4507 u126 126)⟩,⟨⟨Z387,(R (R Z6900 u64 64) u128 128),Z387,Z387⟩,(R u53 Z1874 53),Z3337,(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨⟨(R u15 Z706 15),Z7236,(R u15 Z706 15),(R u15 Z706 15)⟩,(R u57 (R u45 Z2095 45) 57),Z3644,(R Z5108 u86 86)⟩,⟨⟨Z1098,(R (R Z7530 u64 64) u128 128),Z1098,Z1098⟩,Z2482,Z3878,(R (R Z5460 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5863 u120 120) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u96 (R u95 Z1640 95) 96),(R u53 Z2822 53),Z4654⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z6991 u64 64) u128 128),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,Z1965,Z3415,(R (R Z4822 u78 78) u120 120)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z7303 u46 46),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z2198,Z3727,(R Z5211 u91 91)⟩,⟨⟨(R u95 Z1172 95),(R Z7649 u47 47),(R u95 Z1172 95),(R u95 Z1172 95)⟩,(R u57 (R u53 Z2524 53) 57),(R (R Z4042 u78 78) u126 126),(R (R (R Z5503 u91 91) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5523,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1203 u32 32),(R (R Z7681 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2623,(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u65 Z1698 65),(R u117 Z2847 117),(R (R Z4682 u114 114) u124 124)⟩,⟨⟨(R u4 Z548 4),(R (R Z7030 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1972,Z3428,(R Z4840 u78 78)⟩,⟨⟨Z866,Z7341,Z866,Z866⟩,Z2222,Z3735,(R (R Z5219 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5580,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1363 u31 31),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2673,(R Z4294 u90 90)⟩,⟨⟨Z304,Z6769,Z304,Z304⟩,Z1813,(R u57 Z3010 57),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u68 Z587 68),Z7077,(R u68 Z587 68),(R u68 Z587 68)⟩,Z2012,Z3543,(R Z4888 u78 78)⟩,⟨⟨(R Z968 u91 91),(R (R Z7410 u64 64) u128 128),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u106 Z2269 106),Z3791,(R Z5303 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5706 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z7848 u64 64) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u53 Z2729 53),(R Z4366 u91 91)⟩,⟨⟨(R u4 Z353 4),Z6843,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u68 Z1851 68),(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4773 u78 78)⟩,⟨⟨Z654,(R (R Z7187 u64 64) u128 128),Z654,Z654⟩,Z2056,Z3595,(R (R Z5074 u86 86) u90 90)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7478 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2444,Z3859,(R (R Z5401 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5816 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1520,(R u53 Z2762 53),(R Z4538 u120 120)⟩,⟨⟨(R u65 Z424 65),(R Z6929 u47 47),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u117 Z1900 117),Z3353,(R (R Z4806 u78 78) u91 91)⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z7256 u64 64) u128 128),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,(R u122 (R u106 Z2174 106) 122),Z3680,(R (R Z5175 u86 86) u124 124)⟩,⟨⟨(R Z1151 u31 31),Z7576,(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2491,Z3883,(R (R Z5478 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5539 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z1216 96),(R (R Z7696 u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2645,Z4198⟩,⟨⟨Z248,Z6033,Z248,Z248⟩,(R u106 Z1749 106),(R Z2880 u64 64),(R Z4692 u114 114)⟩,⟨⟨(R u4 Z557 4),(R (R Z7036 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1984,Z3465,(R Z4848 u78 78)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z7357,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,(R (R Z2238 u105 105) u123 123),Z3741,Z5226⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5584 u124 124) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1396,Z7810,Z1396,Z1396⟩,Z2681,(R Z4310 u90 90)⟩,⟨⟨(R Z332 u79 79),Z6781,(R Z332 u79 79),(R Z332 u79 79)⟩,Z1818,(R u57 Z3014 57),(R (R (R Z4752 u78 78) u86 86) u90 90)⟩,⟨⟨Z599,(R Z7091 u46 46),Z599,Z599⟩,Z2029,Z3550,(R (R Z4893 u78 78) u114 114)⟩,⟨⟨(R u4 Z978 4),(R (R Z7433 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u106 Z2279 106),Z3823,(R (R Z5308 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5745 u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,(R u95 Z1487 95),(R (R u53 Z2736 53) u61 61),Z4393⟩,⟨⟨(R u68 Z367 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u68 Z1859 68),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z4781 u78 78) u124 124)⟩,⟨⟨Z660,(R (R Z7201 u64 64) u128 128),Z660,Z660⟩,Z2067,Z3632,(R (R (R Z5086 u86 86) u90 90) u126 126)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2453 u79 79) u109 109),Z3866,(R (R Z5417 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5850 u124 124) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u96 (R u95 Z1588 95) 96),(R u53 Z2809 53),Z4594⟩,⟨⟨(R Z466 u42 42),(R (R Z6945 u64 64) u128 128),(R Z466 u42 42),(R Z466 u42 42)⟩,(R Z1948 u46 46),Z3373,(R (R Z4812 u78 78) u91 91)⟩,⟨⟨(R u15 Z759 15),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u122 (R u106 Z2178 106) 122),Z3690,(R (R (R Z5187 u86 86) u120 120) u124 124)⟩,⟨⟨Z1158,(R (R Z7596 u64 64) u128 128),Z1158,Z1158⟩,(R Z2501 u128 128),(R (R Z3980 u78 78) u86 86),(R (R Z5492 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5556 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2661 u113 113) u123 123),(R Z4246 u126 126)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z6732,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,Z1777,(R u57 Z2921 57),(R Z4702 u126 126)⟩,⟨⟨(R u4 Z564 4),(R (R Z7052 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z2003 u47 47),Z3471,(R Z4858 u78 78)⟩,⟨⟨Z919,(R (R Z7376 u64 64) u128 128),Z919,Z919⟩,Z2242,Z3762,(R Z5233 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5676 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1409,(R (R Z7832 u64 64) u128 128),Z1409,Z1409⟩,(R (R Z2717 u120 120) u124 124),(R (R Z4353 u91 91) u120 120)⟩,⟨⟨(R u4 Z339 4),(R Z6790 u47 47),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u4 Z1828 4),(R (R Z3074 u58 58) u64 64),(R (R Z4759 u78 78) u86 86)⟩,⟨⟨(R u45 (R u15 Z614 15) 45),(R (R Z7127 u64 64) u128 128),(R u45 (R u15 Z614 15) 45),(R u45 (R u15 Z614 15) 45)⟩,Z2034,Z3575,(R Z4897 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z7450 u47 47),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z3829,(R (R (R Z5323 u90 90) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5752 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1506,(R u53 Z2754 53),(R Z4414 u126 126)⟩,⟨⟨(R u68 Z377 68),Z6885,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u68 Z1864 68),Z3321,(R (R Z4785 u78 78) u90 90)⟩,⟨⟨Z669,(R Z7224 u47 47),Z669,Z669⟩,(R Z2080 u120 120),Z3639,(R (R Z5097 u86 86) u91 91)⟩,⟨⟨Z1088,(R (R Z7511 u64 64) u128 128),Z1088,Z1088⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3875,(R (R Z5450 u91 91) u120 120)⟩⟩,⟨⟨⟨Z175,(R (R Z5859 u114 114) u120 120),Z175,Z175⟩,(R u96 (R u95 Z1635 95) 96),(R u53 Z2819 53),(R Z4613 u126 126)⟩,⟨⟨(R u15 Z505 15),Z6980,(R u15 Z505 15),(R u15 Z505 15)⟩,Z1962,Z3382,(R Z4819 u78 78)⟩,⟨⟨(R Z784 u32 32),Z7296,(R Z784 u32 32),(R Z784 u32 32)⟩,(R u122 (R u106 Z2182 106) 122),Z3722,(R Z5194 u90 90)⟩,⟨⟨(R u95 Z1164 95),(R (R Z7632 u64 64) u128 128),(R u95 Z1164 95),(R u95 Z1164 95)⟩,(R Z2506 u128 128),(R (R Z4034 u78 78) u120 120),(R (R Z5499 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5570 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1305,(R (R Z7753 u64 64) u128 128),Z1305,Z1305⟩,Z2668,(R Z4270 u90 90)⟩,⟨⟨(R u15 Z289 15),(R Z6744 u46 46),(R u15 Z289 15),(R u15 Z289 15)⟩,Z1789,(R u57 Z3000 57),(R Z4717 u120 120)⟩,⟨⟨(R u68 Z580 68),(R Z7065 u47 47),(R u68 Z580 68),(R u68 Z580 68)⟩,Z2008,Z3536,(R Z4875 u78 78)⟩,⟨⟨Z938,(R (R Z7392 u46 46) u47 47),Z938,Z938⟩,(R Z2264 u42 42),Z3784,(R Z5294 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5701,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,(R u53 Z2724 53),(R (R Z4357 u91 91) u124 124)⟩,⟨⟨(R u4 Z346 4),(R (R Z6805 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1836 4),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R (R Z4766 u78 78) u86 86) u126 126)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z7171 u47 47) u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,Z2044,Z3589,(R (R (R Z4901 u78 78) u124 124) u126 126)⟩,⟨⟨(R u68 Z1002 68),(R Z7465 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R (R Z2398 u78 78) u109 109) u126 126),Z3839,(R (R Z5361 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5811 u120 120) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1510,(R u53 Z2758 53),Z4509⟩,⟨⟨(R u1 Z389 1),(R Z6913 u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u53 (R u45 Z1879 45) 53),Z3339,(R (R Z4798 u78 78) u90 90)⟩,⟨⟨(R u15 Z707 15),(R (R Z7237 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,(R u57 Z2097 57),Z3647,(R Z5110 u86 86)⟩,⟨⟨Z1129,(R (R Z7560 u64 64) u128 128),Z1129,Z1129⟩,Z2484,Z3879,(R (R Z5461 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5864 u120 120) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u96 Z1649 96),(R u117 Z2843 117),(R Z4658 u120 120)⟩,⟨⟨(R Z543 u91 91),(R (R Z7000 u64 64) u128 128),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1966,Z3417,(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z7304 u47 47),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2210 u47 47),Z3729,(R Z5213 u91 91)⟩,⟨⟨Z1182,(R (R Z7651 u64 64) u128 128),Z1182,Z1182⟩,Z2576,(R (R Z4043 u78 78) u126 126),(R (R (R Z5504 u91 91) u120 120) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16521 ok16521)
