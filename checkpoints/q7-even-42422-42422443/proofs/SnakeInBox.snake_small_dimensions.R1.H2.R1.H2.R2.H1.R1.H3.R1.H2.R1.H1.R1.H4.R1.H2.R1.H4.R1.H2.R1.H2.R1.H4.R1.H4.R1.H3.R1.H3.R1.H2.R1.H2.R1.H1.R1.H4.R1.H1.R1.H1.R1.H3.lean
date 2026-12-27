import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227925) (lf 1153009475469443092) (lf 90117)) (node (lf 10847144912192706764806) (lf 1080966174210916410) (lf 999906876395864132) (lf 10847144912192706764806)) (node (lf 1646665) (lf 981883680853688372) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 124804100063246) (lf 1892579) (lf 1892579))) (node (node (lf 1384601) (lf 3342673) (lf 972859989864153110) (lf 1384601)) (node (lf 16040468647) (lf 1035951068658057312) (lf 16040468647) (lf 16040468647)) (node (lf 8781587041621250719886) (lf 8412724203990356328502) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941613) (lf 124805576458276) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 3506559) (lf 990910676015448096) (lf 1812127763)) (node (lf 34638441930803) (lf 139650191573046) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610110882003) (lf 1035945568885194828) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 124809335406672) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 1035922481221517356) (lf 7674728336952530599984) (lf 12550627467)) (node (lf 1423205655862738988) (lf 138554572243056) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 69825498701915) (lf 9298167937122211463254) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224719069) (lf 5682272792713718054926) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1204359) (lf 3244321) (lf 972858890352525332) (lf 1204359)) (node (lf 3825606697) (lf 131950455947340) (lf 120960238551120) (lf 3825606697)) (node (lf 14564335817) (lf 8412679166894570913844) (lf 14564335817) (lf 14564335817)) (node (lf 57731273252903) (lf 140752723279892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3490139) (lf 990896381961420826) (lf 10403045515)) (node (lf 7583703081) (lf 1135033558256893959) (lf 7583703081) (lf 7583703081)) (node (lf 101553901283135817486237712) (lf 7896134307331279798330) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484269) (lf 1130507971886301232) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182981044251920580612) (lf 1089612) (lf 7010591500505180471332) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 15033172044) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1144039658134208588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 140752723886174) (lf 7852564533) (lf 7852564533))) (node (node (lf 990879889287708812) (lf 98961684070405) (lf 120958091067440) (lf 990879889287708812)) (node (lf 4228259873) (lf 927836086473424940) (lf 4228259873) (lf 4228259873)) (node (lf 140202699612375) (lf 9371981937213971415130) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887647) (lf 1153011674090078222) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1220741) (lf 3408183) (lf 1153009475603660822) (lf 1220741)) (node (lf 12550774955) (lf 1135020364855738446) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 9372080995515052818484) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 1022408385213284378) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3260777) (lf 7674593220167616217120) (lf 1171471)) (node (lf 3959873587) (lf 11543412780) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8486466146488078221370) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 1022439173552586808) (lf 17114718415) (lf 17114718415))) (node (node (lf 963870385950048390) (lf 15436128358) (lf 1153043561404153892) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 14630469716) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 9371954909019137376334) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 7010501415318493364236) (lf 2023655) (lf 2023655))) (node (node (lf 11476967587) (lf 1135006070465789957) (lf 120958627938360) (lf 11476967587)) (node (lf 46734412128323) (lf 8265105209906579554348) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401457250336) (lf 15234719848) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 17249050849) (lf 1153029266276384782) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 204817) (lf 3211591) (lf 990896381692985366) (lf 204817)) (node (lf 97318390292621) (lf 1026938371845161046) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 1144014369366573110) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 109412288176133264657432618) (lf 1022435873407041568) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436088337) (lf 3506547) (lf 1153022670414479392) (lf 5436088337)) (node (lf 31339638464533) (lf 125356405981236) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 9371981919621785370682) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153054011731837136) (lf 1022435875822960708) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10805780629) (lf 837764097616855084) (lf 990906278371524646) (lf 10805780629)) (node (lf 105015911211163) (lf 126458467762266) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1026943867054456916) (lf 122610245066907) (lf 122610245066907)) (node (lf 140753999134936) (lf 7231979437793722482700) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 125906229436579) (lf 1135007170581987382) (lf 1153043563148984382) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 819754093865517108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474209) (lf 1022439170599796748) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260681) (lf 6051207677487115059220) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3162391) (lf 6789194534027151147028) (lf 548871)) (node (lf 15503515811) (lf 1144016568389681159) (lf 1153035867104346182) (lf 15503515811)) (node (lf 7047028807) (lf 1135006070465986612) (lf 7047028807) (lf 7047028807)) (node (lf 57731139018789) (lf 1022407285298987028) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1138699) (lf 3490133) (lf 140752253534230) (lf 1138699)) (node (lf 12819194023) (lf 1144037459110920199) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 9298194941127789690934) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 1022418281623388198) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 98965106622469) (lf 999920074293493792) (lf 10403094675)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 1026940568519524428) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 140751447810128) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 1144008871808172037) (lf 990900781484392496) (lf 981886983751221386)) (node (lf 8523341879) (lf 810742496027377708) (lf 8523341879) (lf 8523341879)) (node (lf 52232909938767) (lf 9371972927815693402198) (lf 52232909938767) (lf 52232909938767)) (node (lf 1153060609606910172) (lf 7674521152677973508110) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1153043560330412052) (lf 1335435)) (node (lf 11879653543) (lf 139646903238732) (lf 140751447851088) (lf 11879653543)) (node (lf 6107537483) (lf 8412697181293080428596) (lf 6107537483) (lf 6107537483)) (node (lf 131407143297191) (lf 1022413882503069718) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 936833391868379162) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 1135039056553410672) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595529) (lf 8855364999165921312826) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523751535) (lf 1022435874480783408) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 688133) (lf 7674701308757696561188) (lf 12147957909)) (node (lf 100617327796375) (lf 16912449612) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1144052852273938508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007221) (lf 6493893502061884063756) (lf 2007221) (lf 2007221))) (node (node (lf 120957017686156) (lf 981883680853491717) (lf 7674701319752812838968) (lf 120957017686156)) (node (lf 3825606689) (lf 1035922479140929580) (lf 3825606689) (lf 3825606689)) (node (lf 1008928926708973774) (lf 8855464099248444571744) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 9445881521099734106334) (lf 7674638246268285353998) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 122887) (lf 3309881) (lf 7969732112650693017622) (lf 122887)) (node (lf 1400971) (lf 119855827861588) (lf 1400971) (lf 1400971)) (node (lf 12249124497688531386380) (lf 7896044233139708969014) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909421) (lf 1022431474957811738) (lf 909421) (lf 909421))) (node (node (lf 13892722831) (lf 3457387) (lf 7305703374689027883040) (lf 13892722831)) (node (lf 12148170915) (lf 125355869110316) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 8265123232001670463546) (lf 6107586627) (lf 6107586627)) (node (lf 62129856913489) (lf 1022425979815510078) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410071) (lf 16107233392) (lf 1153018272770555942) (lf 3825410071)) (node (lf 12416639145) (lf 16107044948) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844703002698) (lf 9298194954321929224270) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783959) (lf 1153011673955860492) (lf 17114783959) (lf 17114783959))) (node (node (lf 8338730055520019054755) (lf 1144013270325116980) (lf 1153029269497610302) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 9371927868729675431980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212065) (lf 1022401787203895308) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162371) (lf 8191291195521168441358) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 8191237156723686408214) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 1135024762902249558) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609573945543) (lf 963870381587464246) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941707) (lf 140752723378208) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 3219847) (lf 7305793446681575456800) (lf 11879456911)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 981897974504865868) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731607728) (lf 140752723673156) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14563942553) (lf 927836090164428844) (lf 972868785957175334) (lf 14563942553)) (node (lf 1126002723126591642) (lf 125359358771296) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 1080990361923141716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140753998905528) (lf 1153029266142167052) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 125906229502117) (lf 102259682131973) (lf 8191246189211708604484) (lf 125906229502117)) (node (lf 118211393167559) (lf 9371765743541136310324) (lf 118211393167559) (lf 118211393167559)) (node (lf 141302345375905) (lf 1022399588314824718) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195149) (lf 990874391325884436) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 990893083023835156) (lf 286739)) (node (lf 1384489) (lf 9060384844) (lf 140752253927494) (lf 1384489)) (node (lf 5973352521) (lf 9298086853637220974644) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076771388835266596) (lf 1022421578950361108) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3211609) (lf 7674566195271317061658) (lf 1812062219)) (node (lf 855780697633505422) (lf 1080989263955099748) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434513) (lf 927843783054819386) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389501005) (lf 1022431475763118118) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 12080021509) (lf 140748226625568) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 126456320278586) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631495) (lf 1026943867054456908) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 1022439175700070488) (lf 1859763) (lf 1859763))) (node (node (lf 10403094669) (lf 819754097153851444) (lf 8191291214212866113584) (lf 10403094669)) (node (lf 17114325179) (lf 9297969755648862617644) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357932668993614) (lf 8412724223781565628506) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 69826438225983) (lf 5903651735997144842254) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597603) (lf 3162407) (lf 6051252714582900473878) (lf 1597603)) (node (lf 12416589993) (lf 963883579015348302) (lf 1153043564893814872) (lf 12416589993)) (node (lf 13893198019) (lf 8855446060660679245876) (lf 13893198019) (lf 13893198019)) (node (lf 1108012517094375590) (lf 1022425977131155478) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9887797105876965343236) (lf 3375461) (lf 6493992592248802672672) (lf 9887797105876965343236)) (node (lf 132503030833321) (lf 1144052852743716988) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353737) (lf 1008908577555513402) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735119) (lf 140752723509296) (lf 8523735119) (lf 8523735119))) (node (node (lf 10256777027746147745798) (lf 14362402902) (lf 1153029267752779812) (lf 10256777027746147745798)) (node (lf 9076653869361651925158) (lf 119860592590926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103971162662587912732344344) (lf 8855401038958056620110) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471455625232) (lf 1026919680013271092) (lf 7674728341350577111096) (lf 1297089471455625232)) (node (lf 13356277955) (lf 8265069181109560524844) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915530088654) (lf 9372081019704308629600) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9408965512754617893054) (lf 7674674275065304383502) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1171591) (lf 3375425) (lf 8191102048734865047574) (lf 1171591)) (node (lf 26941055131661) (lf 125353386082388) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784583) (lf 9297996782744185028662) (lf 52232238784583) (lf 52232238784583)) (node (lf 909411) (lf 1022407286104293408) (lf 909411) (lf 909411))) (node (node (lf 1140973581) (lf 3441009) (lf 8191147090228696973344) (lf 1140973581)) (node (lf 12282388627) (lf 139649520484396) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 9371927876426256826426) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 138003474792510) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893717) (lf 16912539772) (lf 7231979452087373643814) (lf 5972893717)) (node (lf 833265998702641304) (lf 123159664394326) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825607806998102042) (lf 1008923970718318676) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577650871) (lf 7305703363693911605260) (lf 16577650871) (lf 16577650871))) (node (node (lf 88253503491431971867082756) (lf 837769595174993974) (lf 990906279982137406) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 9298185928430976794668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345490641) (lf 1022413881831981068) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293443) (lf 972855591817641998) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646727) (lf 3457357) (lf 8191246163922941165590) (lf 1646727)) (node (lf 8707655931444491223180) (lf 1026940570868416602) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439695047) (lf 8043744286519220420662) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958091) (lf 1022418281489170468) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 3441021) (lf 7674737335355692335136) (lf 14026940557)) (node (lf 134702591025301) (lf 12214501430) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641470535) (lf 1135020364117164108) (lf 52232641470535) (lf 52232641470535)) (node (lf 974947) (lf 124809335324742) (lf 974947) (lf 974947))) (node (node (lf 50031738707979) (lf 963864887183458348) (lf 7674674293757002055728) (lf 50031738707979)) (node (lf 1024059) (lf 139653010145376) (lf 1024059) (lf 1024059)) (node (lf 139103322218715) (lf 1144052852273938516) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007707) (lf 8191291194421656813580) (lf 1007707) (lf 1007707))) (node (node (lf 8412526040113556504708) (lf 963872580610506757) (lf 8191291225207982391364) (lf 8412526040113556504708)) (node (lf 127007486173379) (lf 8043618184630142189620) (lf 127007486173379) (lf 127007486173379)) (node (lf 9445746397716005126304) (lf 1022413881966198798) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326221) (lf 6051252713483388846100) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 8191237155624174780436) (lf 1204357)) (node (lf 7046766631) (lf 123154362794060) (lf 8191327260602071187536) (lf 7046766631)) (node (lf 14027399367) (lf 1026919677798547508) (lf 14027399367) (lf 14027399367)) (node (lf 1099004218327990436) (lf 1022435872601735188) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9597722763) (lf 3359067) (lf 7969732114849716273178) (lf 9597722763)) (node (lf 1071961176731336846) (lf 1144039658738401380) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843418129) (lf 1080966172667117626) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 124805710676006) (lf 16980517101) (lf 16980517101))) (node (node (lf 7748434236364146507923) (lf 12214902838) (lf 990888686051000356) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 13825065036) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 1144037459110920268) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 15235514472) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832378005) (lf 98961147199493) (lf 8191327243009885143088) (lf 14832378005)) (node (lf 516145) (lf 7896044227642150830124) (lf 516145) (lf 516145)) (node (lf 123710025162959) (lf 9371954915616207143002) (lf 123710025162959) (lf 123710025162959)) (node (lf 14093884496544365527102) (lf 7674566188674247294990) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 172037) (lf 3244331) (lf 7674566193072293806102) (lf 172037)) (node (lf 3959775267) (lf 1026933973798649934) (lf 140752387375198) (lf 3959775267)) (node (lf 14698504331) (lf 9298185932829023305780) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243913) (lf 1022439171270885398) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731940491) (lf 3506533) (lf 7674584212968361459744) (lf 9731940491)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360086160) (lf 1144016568389894202) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1974511) (lf 1022424879901212728) (lf 1974511) (lf 1974511))) (node (node (lf 819738705199775878) (lf 15033491552) (lf 8191327236412815376420) (lf 819738705199775878)) (node (lf 1515577) (lf 131955220676686) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 8855419053356566134862) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798679) (lf 7305631306099873546252) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 1035926879402246196) (lf 990906279579484216) (lf 2617548835)) (node (lf 14161600707) (lf 1008900880974118956) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 9372026978707803340900) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249067249) (lf 1153025967741452302) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 139271) (lf 3195205) (lf 7674674279463350894614) (lf 139271)) (node (lf 26941055082509) (lf 139646903238740) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435743043599) (lf 981884780365316150) (lf 43435743043599) (lf 43435743043599)) (node (lf 811083) (lf 1022421579755667488) (lf 811083) (lf 811083))) (node (node (lf 2214731789) (lf 3359091) (lf 7969822190140798730272) (lf 2214731789)) (node (lf 1482805) (lf 12080283700) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 9371954898024021098554) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347153) (lf 140752723623998) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893333) (lf 810742499852582956) (lf 990899681301659686) (lf 10268893333)) (node (lf 34638576115739) (lf 138552827412566) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733439179) (lf 1135024762163740756) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248985305) (lf 8191147079233580695564) (lf 17248985305) (lf 17248985305))) (node (node (lf 88255274414894044227608580) (lf 981884783385329718) (lf 8191327250706466537534) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 9372026947921477763116) (lf 1630279) (lf 1630279)) (node (lf 141302345474265) (lf 1022425976460066828) (lf 141302345474265) (lf 141302345474265)) (node (lf 3383707) (lf 999877189581914126) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646725) (lf 3178833) (lf 936831192845123606) (lf 1646725)) (node (lf 12819243179) (lf 1144034160575987717) (lf 12819243179) (lf 12819243179)) (node (lf 131405532684431) (lf 9298122883533751631926) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056395) (lf 1022431475628900388) (lf 2056395) (lf 2056395))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 990906277968871456) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 125356540198966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 123151745450060) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056437) (lf 140754334302278) (lf 2056437) (lf 2056437))) (node (node (lf 1270064576834265098) (lf 981879285827190828) (lf 1153022671488221232) (lf 1270064576834265098)) (node (lf 434221) (lf 139653278580836) (lf 434221) (lf 434221)) (node (lf 138553499295962) (lf 9298140915524447191126) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056411) (lf 140752253452300) (lf 2056411) (lf 2056411))) (node (node (lf 56628540137507) (lf 1026922978548154426) (lf 972885278631592004) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 9297996781644673400884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 827491) (lf 1022431474152505358) (lf 827491) (lf 827491)) (node (lf 3260687) (lf 7969714097152671875092) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 6493992585651732906004) (lf 90119)) (node (lf 10847144912192639614982) (lf 1135009369605242938) (lf 1153043563551637572) (lf 10847144912192639614982)) (node (lf 4899528773) (lf 1008905279020564532) (lf 4899528773) (lf 4899528773)) (node (lf 1859779) (lf 140752723230734) (lf 1859779) (lf 1859779))) (node (node (lf 1646745) (lf 3375445) (lf 1153040261929697302) (lf 1646745)) (node (lf 12819243151) (lf 1080987064931844192) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297806) (lf 9371954895824997842998) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194661) (lf 140752723410980) (lf 7584194661) (lf 7584194661))) (node (node (lf 3422773267) (lf 3539327) (lf 8191327234213792120864) (lf 3422773267)) (node (lf 31339772796967) (lf 12482871354) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 1135024762163740748) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 999913473130086480) (lf 2023651) (lf 2023651))) (node (node (lf 14698111115) (lf 1080958477495304236) (lf 990899681972748336) (lf 14698111115)) (node (lf 1564735) (lf 139654083887216) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 9371954913417183887446) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445872513900345131228) (lf 5903633721598635327502) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335431) (lf 3277089) (lf 1153040261795479572) (lf 1335431)) (node (lf 7046832169) (lf 138547391594572) (lf 140752254009424) (lf 7046832169)) (node (lf 972891882211819716) (lf 8855401024664405458996) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 108203214782563847118798918) (lf 1022405086409916438) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624270987) (lf 3162463) (lf 1153025968546758682) (lf 13624270987)) (node (lf 7583703057) (lf 1135033558995271782) (lf 7583703057) (lf 7583703057)) (node (lf 101553901350691461298454544) (lf 8043708259921224646714) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1135039063399366828) (lf 1022424879364341808) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 83418980840614172431630340) (lf 1105996) (lf 7674674287159932289060) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 15301640268) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 1144040757645852748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 17181728872) (lf 7852433461) (lf 7852433461))) (node (node (lf 120957017735316) (lf 98961684070407) (lf 140752253747248) (lf 120957017735316)) (node (lf 466993) (lf 94563637755948) (lf 466993) (lf 466993)) (node (lf 140202699612367) (lf 9298239996915272777818) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358887615) (lf 7305658328797149446158) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1351813) (lf 3424567) (lf 7010501420816051503126) (lf 1351813)) (node (lf 11611234443) (lf 1144027563976278094) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 837769591349788726) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 1022413882771505178) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1215980696489771014) (lf 3309929) (lf 7969741125347505913888) (lf 1215980696489771014)) (node (lf 3691405347) (lf 117659287601196) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 8855401027962940342330) (lf 5839167571) (lf 5839167571)) (node (lf 2089199) (lf 124806918635576) (lf 2089199) (lf 2089199))) (node (node (lf 1253401) (lf 15435874311) (lf 6789194543922755797030) (lf 1253401)) (node (lf 101717107974313) (lf 15033172052) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272217) (lf 8486529207877977800782) (lf 15101272217) (lf 15101272217)) (node (lf 2023639) (lf 7674584201973245181964) (lf 2023639) (lf 2023639))) (node (node (lf 12013838499) (lf 1135006071070359604) (lf 140752253812792) (lf 12013838499)) (node (lf 55531042021443) (lf 9371909854331165917228) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212121) (lf 1022395190134030348) (lf 123710025212121) (lf 123710025212121)) (node (lf 141304224686305) (lf 990900779202691086) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 335889) (lf 3227975) (lf 8191210135125922136086) (lf 335889)) (node (lf 95119232770189) (lf 1035945570965700694) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 927841584434233398) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958125) (lf 124809335013408) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3252619) (lf 7674701306558673305632) (lf 5436219409)) (node (lf 3557072917) (lf 126455917625396) (lf 3557072917) (lf 3557072917)) (node (lf 12544308436063486623764) (lf 9372026955618059157562) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153054011731837104) (lf 124809335308356) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416393365) (lf 837764097751072812) (lf 8191291208715307974694) (lf 12416393365)) (node (lf 1126004372998078634) (lf 131956025983066) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245001371) (lf 1080987063388209236) (lf 122610245001371) (lf 122610245001371)) (node (lf 140753999134904) (lf 990896381021896716) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 99517413531813) (lf 1135007170716205110) (lf 140750239891518) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 8264961099116549947444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345441489) (lf 124803965845516) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293449) (lf 6789077440436839301140) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3211543) (lf 990888684977258516) (lf 155659)) (node (lf 127005875298467) (lf 1144016568994218042) (lf 990910678565584966) (lf 127005875298467)) (node (lf 5436416069) (lf 1144013269854945332) (lf 5436416069) (lf 5436416069)) (node (lf 64328208785445) (lf 1022408384810631188) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1006739467) (lf 3408215) (lf 1153043560464629782) (lf 1006739467)) (node (lf 12819193999) (lf 1144037459715145824) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 9371981917422762115126) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501029) (lf 1022421580158320678) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 100064618266629) (lf 120957017325600) (lf 12013707411)) (node (lf 30239992635415) (lf 119859250413626) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 1035947767908483148) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 140752723771472) (lf 2056403) (lf 2056403))) (node (node (lf 10805797013) (lf 1144008872278605868) (lf 8191246178216592326704) (lf 10805797013)) (node (lf 69823216705591) (lf 8043591158634331406380) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 8855473100950141190230) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548161054703836) (lf 7969669057857863204878) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597579) (lf 3227941) (lf 6051225692985136201750) (lf 1597579)) (node (lf 12416524455) (lf 139646433067015) (lf 999920078051590232) (lf 12416524455)) (node (lf 6107553867) (lf 8855419039062914973748) (lf 6107553867) (lf 6107553867)) (node (lf 135805189808295) (lf 1022418280549646358) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3473761) (lf 1153035864151556122) (lf 1155085)) (node (lf 16174686381) (lf 1144046255673950320) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 9298086856935755857978) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211023) (lf 124809335144496) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 1089620) (lf 855774096133701668) (lf 810731505810817156)) (node (lf 105015642742935) (lf 17046683724) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1144027563506171982) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 7674485122781442850828) (lf 16980549861) (lf 16980549861))) (node (node (lf 1318945) (lf 981883683873701940) (lf 990896383974686776) (lf 1318945)) (node (lf 1441185969377509408) (lf 1080958476085723180) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1144037465621479638) (lf 9371972933313251541088) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099734106302) (lf 990888684574605326) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 188423) (lf 3391803) (lf 990882088041611286) (lf 188423)) (node (lf 12550758563) (lf 123154362794068) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 8043618185729653817398) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893027) (lf 1022435873004388378) (lf 893027) (lf 893027))) (node (node (lf 13892706443) (lf 3285391) (lf 7674638256163890004000) (lf 13892706443)) (node (lf 12148170899) (lf 126455380754476) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 8412697184591615311930) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 1022431477373730878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893719) (lf 16912449541) (lf 7674674288259443916838) (lf 5972893719)) (node (lf 12416639129) (lf 16912449620) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844703002650) (lf 9371981930616901648462) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114783927) (lf 6494001588452941152268) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 1144013269854748679) (lf 990900782423916606) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 1022405085738827788) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195139) (lf 936826794798612494) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187975) (lf 3375437) (lf 882787997316579350) (lf 1187975)) (node (lf 130303739076749) (lf 1144031962157006934) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967751) (lf 981884780365381686) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941675) (lf 140754333990944) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 3375485) (lf 7674728328156437577760) (lf 14026940559)) (node (lf 99517816152213) (lf 102266795671606) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317923927) (lf 1008919572671742028) (lf 65427317923927) (lf 65427317923927)) (node (lf 1153054011597390000) (lf 140754334285892) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14564139161) (lf 927836090298646572) (lf 999920074696146982) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 126458870415456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 1144040757645852756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140753864687800) (lf 7969885229540465754124) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 6641602578041397330052) (lf 102263507484730) (lf 891820485338775620) (lf 6641602578041397330052)) (node (lf 127007486189767) (lf 837768491838160948) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445746397716005191888) (lf 1022405085873045518) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244301) (lf 675621314945531924) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 990896381558767636) (lf 548883)) (node (lf 2751782949) (lf 117656804573260) (lf 999907975907491910) (lf 2751782949)) (node (lf 7047094345) (lf 9371873829932193398836) (lf 7047094345) (lf 7047094345)) (node (lf 1099008066820260036) (lf 1022424877485293588) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 2885804043) (lf 3227993) (lf 720660609754202138) (lf 2885804043)) (node (lf 1071961176731369638) (lf 1135032459349426276) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395977) (lf 981886979388571706) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389500973) (lf 1022435873809694758) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 12080685108) (lf 6789194542823244169252) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 131953878499386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 1035951066443415628) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 124809066119256) (lf 1728691) (lf 1728691))) (node (node (lf 14832328853) (lf 819754097288069172) (lf 936845486496284720) (lf 14832328853)) (node (lf 17114325175) (lf 9371756731943835041836) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195735) (lf 8486511200076538052698) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093884496544902529118) (lf 693632414920163342) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 6493974572352735019030) (lf 7158066364012550996100)) (node (lf 1400875) (lf 981897974504865797) (lf 122060555485278) (lf 1400875)) (node (lf 14698537163) (lf 9298167918430513791028) (lf 14698537163) (lf 14698537163)) (node (lf 9076870067985174806694) (lf 1022431474689376278) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 6789140497428692369440) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 1144052852273938439) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 1026922976333430842) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 140749300523056) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546404981246148614) (lf 14630821978) (lf 7969885242734605287460) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 123159127523406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 9371909873022863589454) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813465) (lf 1026919677798285319) (lf 990899682509619256) (lf 15100813465)) (node (lf 13624713411) (lf 8855364991469339918380) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 9298194966416557129828) (lf 1843297) (lf 1843297)) (node (lf 17249067261) (lf 990893082621181966) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1237127) (lf 3473729) (lf 990888685111476246) (lf 1237127)) (node (lf 24741897609229) (lf 126452897726548) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 9371783759039157452854) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007727) (lf 1022408385615937568) (lf 1007727) (lf 1007727))) (node (node (lf 2214731791) (lf 3457393) (lf 792721502327144480) (lf 2214731791)) (node (lf 12550824099) (lf 100067638165556) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 8412724206189379584058) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363537) (lf 1022439173955239998) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825475609) (lf 17046741118) (lf 7674701309857208188966) (lf 3825475609)) (node (lf 1531963) (lf 125358687682646) (lf 1531963) (lf 1531963)) (node (lf 122610379350227) (lf 1026938369496236116) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249001689) (lf 7674638245168773726220) (lf 17249001689) (lf 17249001689))) (node (node (lf 88255274378863047984037892) (lf 100064618446902) (lf 8191291221909447508030) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 9371972904725949218860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025113761) (lf 1022418279878557708) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 1153040261392826382) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 3490125) (lf 1153030366324899862) (lf 1187973)) (node (lf 1062946280693907596) (lf 1035947770123173978) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 113813078204559) (lf 8412679167994082541622) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958059) (lf 1022421580024102948) (lf 1958059) (lf 1958059))) (node (node (lf 11879587985) (lf 3473789) (lf 7969885240535582031904) (lf 11879587985)) (node (lf 828761849185206420) (lf 117659958689846) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641470487) (lf 1144027563506122828) (lf 52232641470487) (lf 52232641470487)) (node (lf 974931) (lf 1022439174492110918) (lf 974931) (lf 974931))) (node (node (lf 1270046982567772170) (lf 963864887317676076) (lf 990893084902883376) (lf 1270046982567772170)) (node (lf 3959857197) (lf 126459138850916) (lf 3959857197) (lf 3959857197)) (node (lf 15101305051) (lf 8265123247394833252438) (lf 15101305051) (lf 15101305051)) (node (lf 1007675) (lf 1153035863212032012) (lf 1007675) (lf 1007675))) (node (node (lf 8412526040113757855876) (lf 963872583764852794) (lf 936856481612562500) (lf 8412526040113757855876)) (node (lf 127008023044291) (lf 8264979113515059462196) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746397715736690848) (lf 1022418280012775438) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162383) (lf 6493974571253223391252) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 8191291198819703324692) (lf 1335429)) (node (lf 3288670245) (lf 125351037075461) (lf 972891875701358672) (lf 3288670245)) (node (lf 14564270279) (lf 1144013269855010868) (lf 14564270279) (lf 14564270279)) (node (lf 9003074083391570215076) (lf 124809334915092) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403029131) (lf 3391835) (lf 7231916395095520575514) (lf 10403029131)) (node (lf 1071961176328683662) (lf 1080990363332509798) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192777) (lf 1135009369000869946) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177901) (lf 140752723427366) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 12214919222) (lf 8191147092427720228900) (lf 1220629)) (node (lf 105015777091751) (lf 688204) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 1035953265466703948) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566549) (lf 17181728988) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832377997) (lf 98964972601396) (lf 972874283515314224) (lf 14832377997)) (node (lf 516129) (lf 8043618180232095678508) (lf 516129) (lf 516129)) (node (lf 140202833862871) (lf 8486529214475047567450) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457101795695841518534718) (lf 990879888481452046) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 303109) (lf 3309867) (lf 7969714098252183502870) (lf 303109)) (node (lf 10994520700901422022666) (lf 1035941172919189582) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 981897982089117834) (lf 9371972909123995729972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129454243881) (lf 124804636934166) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11610988683) (lf 3457383) (lf 7969732118148251156512) (lf 11610988683)) (node (lf 3959857203) (lf 102266124582956) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898670224) (lf 8043744288718243676218) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114718439) (lf 1022425979412856888) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 15301910628) (lf 999920074561929252) (lf 963853893275631750)) (node (lf 3825655861) (lf 138552290541646) (lf 3825655861) (lf 3825655861)) (node (lf 15101272279) (lf 9371927887421373104206) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 7674566187574735667212) (lf 7986798647) (lf 7986798647))) (node (node (lf 2886000675) (lf 1080962875541815348) (lf 8191291218610912624696) (lf 2886000675)) (node (lf 14161633475) (lf 1135001672419541036) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 9372081021903331885156) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067233) (lf 7305793436785970806798) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 204807) (lf 3260741) (lf 7969822184643240591382) (lf 204807)) (node (lf 3288702989) (lf 139647037456468) (lf 3288702989) (lf 3288702989)) (node (lf 52232104501263) (lf 1008906378532192310) (lf 52232104501263) (lf 52232104501263)) (node (lf 811051) (lf 1022424878290599968) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 3391859) (lf 990893083829141536) (lf 3288473613)) (node (lf 3557187605) (lf 117659824472116) (lf 3557187605) (lf 3557187605)) (node (lf 64327403610181) (lf 8855464078357723643962) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347121) (lf 140754334236734) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805780631) (lf 819749699107340332) (lf 8191237165519779430438) (lf 10805780631)) (node (lf 32439015923739) (lf 139652339056726) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 1144031961552699476) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248985273) (lf 1153018271025725452) (lf 17248985273) (lf 17248985273))) (node (node (lf 99517145063587) (lf 1008906381149601846) (lf 1153040264614051902) (lf 99517145063587)) (node (lf 56630151012419) (lf 9372080991117006307372) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709890961569) (lf 1022431474018287628) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 1153043559927758862) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253521) (lf 3211601) (lf 1153035863883120662) (lf 1253521)) (node (lf 11879669903) (lf 1144034161180262490) (lf 11879669903) (lf 11879669903)) (node (lf 131406606491791) (lf 8265123229802647207990) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056363) (lf 1022435873675477028) (lf 2056363) (lf 2056363))) (node (node (lf 1204243) (lf 3408255) (lf 8191291205416773091360) (lf 1204243)) (node (lf 1098977826827436180) (lf 126456051843126) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 131948912214092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 972891875365814352) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426299748362) (lf 1008900883457245228) (lf 7674701315354766327856) (lf 10404369013426299748362)) (node (lf 1024053) (lf 131956831289446) (lf 1024053) (lf 1024053)) (node (lf 1826911) (lf 9371927891819419615318) (lf 1826911) (lf 1826911)) (node (lf 2056379) (lf 1153043559793541132) (lf 2056379) (lf 2056379))) (node (node (lf 10846928731713944436742) (lf 1026922978682372154) (lf 1153040265016705092) (lf 10846928731713944436742)) (node (lf 8486466154191170060422) (lf 9371783757939645825076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 1022435872199081998) (lf 843875) (lf 843875)) (node (lf 3326223) (lf 990879888884105236) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 7231862348601457147924) (lf 155655)) (node (lf 15503532199) (lf 1135009369739460666) (lf 990906280519008326) (lf 15503532199)) (node (lf 5436416071) (lf 1026919677798481972) (lf 5436416071) (lf 5436416071)) (node (lf 1859747) (lf 140754333843470) (lf 1859747) (lf 1859747))) (node (node (lf 1646761) (lf 3424597) (lf 999920073622405142) (lf 1646761)) (node (lf 16040583345) (lf 1135030260460388448) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125265038) (lf 8486529194683838267446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389533805) (lf 140754334023716) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570256915) (lf 1105925) (lf 972865487422292000) (lf 5570256915)) (node (lf 34638441930791) (lf 113262180548666) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 1144031961552699468) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 1022439175163199568) (lf 2023635) (lf 2023635))) (node (node (lf 14698373275) (lf 1135001673023848492) (lf 1153029268558086192) (lf 14698373275)) (node (lf 4228341815) (lf 139654889193596) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701911) (lf 8486529212276024311894) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609606975724) (lf 6124994650483552600078) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597575) (lf 3326241) (lf 999920073488187412) (lf 1597575)) (node (lf 7046897705) (lf 138547525812300) (lf 999913473465630800) (lf 7046897705)) (node (lf 1663051) (lf 9371909858729212428340) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 1022407285433204758) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476885643) (lf 3318163) (lf 882790196339834906) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 1144040758250029158) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461164236816) (lf 8265069188806141919290) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 1022425978875985968) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720644) (lf 13825515598) (lf 990893084097576996) (lf 10182981059645284720644)) (node (lf 105015642841255) (lf 15435874380) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 1135039055815114828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072821) (lf 17181925480) (lf 2072821) (lf 2072821))) (node (node (lf 120957017735308) (lf 98965106884660) (lf 1153043562209460272) (lf 120957017735308)) (node (lf 466977) (lf 981879282807177260) (lf 466977) (lf 466977)) (node (lf 140202699579599) (lf 9372026973210245202010) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304358756543) (lf 8191102044336818536462) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1613957) (lf 3178809) (lf 7231862349700968775702) (lf 1613957)) (node (lf 1400995) (lf 1144027564110495822) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386436) (lf 7600896327959819272246) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13282160193960348811304) (lf 1022421579353014298) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9961593089371192508422) (lf 3359083) (lf 990883188224344096) (lf 9961593089371192508422)) (node (lf 12282405043) (lf 119858310889516) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 9298122885732774887482) (lf 6107603027) (lf 6107603027)) (node (lf 1958095) (lf 140752723574840) (lf 1958095) (lf 1958095))) (node (node (lf 1677910037) (lf 15436144742) (lf 990888686185218086) (lf 1677910037)) (node (lf 101717107974297) (lf 15301640276) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 9371972923417646891086) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023607) (lf 7969732107153134878732) (lf 2023607) (lf 2023607))) (node (node (lf 11476983971) (lf 1135006070465789959) (lf 1153043562746331192) (lf 11476983971)) (node (lf 46734412161093) (lf 8265123224305089069100) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212113) (lf 1022398488668962828) (lf 123710025212113) (lf 123710025212113)) (node (lf 17248952545) (lf 1153030365788028942) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 598033) (lf 3260743) (lf 1153025968278323222) (lf 598033)) (node (lf 97318390243469) (lf 1035945571099918422) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945547) (lf 8265069186607118663734) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941731) (lf 1022439171941974048) (lf 1941731) (lf 1941731))) (node (node (lf 9731956877) (lf 3449251) (lf 990896382364074016) (lf 9731956877)) (node (lf 7852171285) (lf 131953475846196) (lf 7852171285) (lf 7852171285)) (node (lf 12544308434414017740820) (lf 9372080998813587701818) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919390896) (lf 1022439174357893188) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563877013) (lf 94563100622853) (lf 1153035864956862502) (lf 14563877013)) (node (lf 1126004372998078618) (lf 138553095848026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 1144037459110920276) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153056760913395896) (lf 855760901994168332) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 125905692598437) (lf 1144014369836744758) (lf 7674737355146901635140) (lf 125905692598437)) (node (lf 118210990497987) (lf 8486322028001467220020) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709622460577) (lf 140752723214348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326217) (lf 7231799298206673846292) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3227927) (lf 1153018271562596372) (lf 286731)) (node (lf 15503646887) (lf 113258757996620) (lf 8191327255104513048646) (lf 15503646887)) (node (lf 5973286981) (lf 8265069185507607035956) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280644) (lf 1022413882368851988) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812045835) (lf 3424599) (lf 6051252716781923729434) (lf 1812045835)) (node (lf 12819161231) (lf 1035953267547095140) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434573) (lf 9372026953419035902006) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 1022424878693253158) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 8926167047) (lf 140752253616160) (lf 14161191059)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 1080983764853276748) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 120960775381080) (lf 2056371) (lf 2056371))) (node (node (lf 10805797005) (lf 1144008871808172039) (lf 1153030368069730352) (lf 10805797005)) (node (lf 12819325111) (lf 8264952087519248678956) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451407) (lf 9298194958719975735382) (lf 69825364451407) (lf 69825364451407)) (node (lf 2089087) (lf 8191029986742780477454) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3260709) (lf 7231817313704694988822) (lf 1335443)) (node (lf 11879653541) (lf 139647037456460) (lf 140752254074968) (lf 11879653541)) (node (lf 6107521091) (lf 9371927873127721943092) (lf 6107521091) (lf 6107521091)) (node (lf 1108016365720846534) (lf 1022421579084578838) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42334217707533) (lf 3490145) (lf 972862188887408666) (lf 42334217707533)) (node (lf 16174686377) (lf 1144046255204073479) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573265) (lf 9371873833230728282170) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735143) (lf 124806381764656) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 1106004) (lf 1153025969217847332) (lf 1237015)) (node (lf 135802505322647) (lf 13825114190) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 8043744299713359953998) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 1152999579327774732) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509830169) (lf 1008905281503756340) (lf 855785091249979448) (lf 6509830169)) (node (lf 4765294659) (lf 1135001672419475500) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 9371981940512506298464) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 9445881521099733975230) (lf 8191147080333092323342) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 319495) (lf 3309885) (lf 7305658333195195957270) (lf 319495)) (node (lf 12550758539) (lf 125351037140997) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531337228) (lf 8264979114614571089974) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893003) (lf 124809334964250) (lf 893003) (lf 893003))) (node (node (lf 927820697673220230) (lf 3375473) (lf 7969786161343779700768) (lf 927820697673220230)) (node (lf 12550856883) (lf 131952938975276) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 8855419042361449857082) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 1022435875420307518) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797333) (lf 16912523388) (lf 828753597881057318) (lf 2214797333)) (node (lf 12416622761) (lf 17046683732) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844702937114) (lf 9372026966613175435342) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577781975) (lf 6789194529629104635916) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894308389) (lf 1144013270459334708) (lf 1153030369009254462) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 9298167914032467279916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490649) (lf 1022407284762116108) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227907) (lf 1153035863346249742) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253511) (lf 3391821) (lf 7969885235038023893014) (lf 1253511)) (node (lf 792728653582860428) (lf 1008926172358901850) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858267791) (lf 1026920777310175286) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958115) (lf 1022408385884373028) (lf 1958115) (lf 1958115))) (node (node (lf 10805715085) (lf 3391869) (lf 990899680899006496) (lf 10805715085)) (node (lf 101716973625493) (lf 12214435894) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 1026933971449659468) (lf 52232775720983) (lf 52232775720983)) (node (lf 974965) (lf 1022431477910601798) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 94563637493765) (lf 140752253665318) (lf 1269787)) (node (lf 483381) (lf 131956428636256) (lf 483381) (lf 483381)) (node (lf 9224362949183415074970) (lf 1135039055815114836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1024123) (lf 1153030365653811212) (lf 1024123) (lf 1024123))) (node (node (lf 8412490009117514285188) (lf 102259682131975) (lf 7969930296323065118788) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 837768492375031860) (lf 127008023060679) (lf 127008023060679)) (node (lf 8302034753247350751392) (lf 1022407284896333838) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260685) (lf 6051225691885624573972) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 1153025968144105492) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 119852807847941) (lf 1153043563685855302) (lf 3288670247)) (node (lf 7047159881) (lf 963869282075836468) (lf 7047159881) (lf 7047159881)) (node (lf 1099008066820260004) (lf 1022425976996937748) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 2885902347) (lf 3277145) (lf 6493992588950267789338) (lf 2885902347)) (node (lf 1071953479747289230) (lf 1135032459483644004) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192781) (lf 1008908577555447866) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315497005) (lf 124809335062566) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 12080021511) (lf 7231916400593078714404) (lf 12013756563)) (node (lf 105015777091763) (lf 138550948364346) (lf 105015777091763) (lf 105015777091763)) (node (lf 118211661586583) (lf 1080987063388209228) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 140752723837016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832328845) (lf 837768490630152197) (lf 1153035865627951152) (lf 14832328845)) (node (lf 139650796044470) (lf 819749695282135084) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025195727) (lf 8855446081551400173658) (lf 123710025195727) (lf 123710025195727)) (node (lf 14093884496544902529086) (lf 1153006176531857422) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1089541) (lf 3227943) (lf 6789122477532624715798) (lf 1089541)) (node (lf 3020251171) (lf 981897977524863054) (lf 140752388325470) (lf 3020251171)) (node (lf 13893197963) (lf 9371954894725486215220) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243941) (lf 1022435872735952918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797121270128132100) (lf 3424613) (lf 7010501426313609642016) (lf 9887797121270128132100)) (node (lf 1080961228892078224) (lf 1144052852877934716) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080987069898670280) (lf 1080966172667183162) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114734831) (lf 140754334122032) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879251) (lf 14630838362) (lf 990906278237306916) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 125358150811726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438467608) (lf 8265123242996786741326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800663) (lf 5903633720499123699724) (lf 8523800663) (lf 8523800663))) (node (node (lf 15100813457) (lf 1026919680147488820) (lf 7674737348549831868472) (lf 15100813457)) (node (lf 14161584323) (lf 9371873825534146887724) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 9371981942711529554020) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304359002353) (lf 1153022669206519822) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1368199) (lf 3522881) (lf 8191147084731138834454) (lf 1368199)) (node (lf 3020251149) (lf 131950455947348) (lf 3020251149) (lf 3020251149)) (node (lf 61029271347279) (lf 927841584031563830) (lf 61029271347279) (lf 61029271347279)) (node (lf 909387) (lf 1022413883174158368) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 3482023) (lf 1153018272367902752) (lf 3288473615)) (node (lf 12550824083) (lf 102266661453876) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 8855446063959214129210) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303419363505) (lf 124807321288766) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972959257) (lf 17046683655) (lf 855775195645329446) (lf 5972959257)) (node (lf 4228341787) (lf 126458199326806) (lf 4228341787) (lf 4228341787)) (node (lf 122610379350219) (lf 1035945568885194836) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249001657) (lf 7969786150348663422988) (lf 17249001657) (lf 17249001657))) (node (node (lf 88255274414891845003001860) (lf 927841587856785462) (lf 1153035866567475262) (lf 88255274414891845003001860)) (node (lf 125357547602052) (lf 8855473077860397006892) (lf 125357547602052) (lf 125357547602052)) (node (lf 141302345490593) (lf 1022421578413490188) (lf 141302345490593) (lf 141302345490593)) (node (lf 3514795) (lf 999920073085534222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 3408207) (lf 990906277297782806) (lf 1253509)) (node (lf 1062944631225090188) (lf 1080983766396960858) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609439694991) (lf 8486466144289054965814) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859787) (lf 1022424878559035428) (lf 1859787) (lf 1859787))) (node (node (lf 14027071633) (lf 3506557) (lf 891800694129475616) (lf 14027071633)) (node (lf 1098979476296319140) (lf 119858981978166) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232641372183) (lf 117653516222540) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 124807858159686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270064574753816586) (lf 981879282806915077) (lf 8191183127821809025072) (lf 1270064574753816586)) (node (lf 8389091381) (lf 131956697071716) (lf 8389091381) (lf 8389091381)) (node (lf 16980353243) (lf 8412697199984778100822) (lf 16980353243) (lf 16980353243)) (node (lf 2072827) (lf 1153040261258608652) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 981886979388424197) (lf 1153035866970128452) (lf 1368103)) (node (lf 127008023109831) (lf 8412553066105004310580) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445746396616225063072) (lf 1022424877082640398) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211535) (lf 6789122476433113088020) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1153035863748902932) (lf 1597573)) (node (lf 3825541157) (lf 125353386082380) (lf 1153040265822011472) (lf 3825541157)) (node (lf 14027399365) (lf 8043744285419708792884) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 1022439171136667668) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3440987) (lf 792718203792261146) (lf 11476770955)) (node (lf 1450033) (lf 1080990363466727526) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 1144016568389828666) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484325) (lf 140754334040102) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801122323) (lf 12483338298) (lf 792723701350400036) (lf 46732801122323)) (node (lf 105015777091735) (lf 14362001484) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 1080989262411497548) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 17181925596) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832279693) (lf 98965106819124) (lf 1153040263674527792) (lf 14832279693)) (node (lf 4228325425) (lf 8412553061706957799468) (lf 4228325425) (lf 4228325425)) (node (lf 140202833862863) (lf 8855464095949909688410) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304358953183) (lf 720654012684435470) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 565253) (lf 3211569) (lf 990879889018322966) (lf 565253)) (node (lf 1417387) (lf 1035941173053407310) (lf 1417387) (lf 1417387)) (node (lf 44535388921925) (lf 9371981916323250487348) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454227529) (lf 1022405086678351898) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11611021453) (lf 3211625) (lf 990882088712699936) (lf 11611021453)) (node (lf 3557187619) (lf 11543347244) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609906933904) (lf 8265105217603160948794) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911055) (lf 1022431476971077688) (lf 16040911055) (lf 16040911055))) (node (node (lf 7896026202252887867526) (lf 15301927012) (lf 120957285761060) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 139651802185806) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384969) (lf 8412724217184495861838) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 7969714092754625363980) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422904355) (lf 1080962874132037639) (lf 990910677626060856) (lf 3422904355)) (node (lf 8338874188302428700867) (lf 1144008871808499756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 9372081023002843512934) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358904033) (lf 7674728318260832927758) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 335879) (lf 3342661) (lf 990893083158052886) (lf 335879)) (node (lf 3020201997) (lf 981902375571374166) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929465414) (lf 1026920777310109750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007659) (lf 1022425977802244128) (lf 1007659) (lf 1007659))) (node (node (lf 5435957261) (lf 3424627) (lf 8191183119025716002848) (lf 5435957261)) (node (lf 3825639461) (lf 119858847760436) (lf 3825639461) (lf 3825639461)) (node (lf 48933972254741) (lf 9298185936127558189114) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 1022425980218163268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393367) (lf 819749699241558060) (lf 8191246172719034187814) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 123159932829786) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733373595) (lf 1135026961187029076) (lf 121510733373595) (lf 121510733373595)) (node (lf 16443449529) (lf 7674674273965792755724) (lf 16443449529) (lf 16443449529))) (node (node (lf 99517413499043) (lf 1035927978913873974) (lf 999920076306759742) (lf 99517413499043)) (node (lf 56630687948871) (lf 819754093328646196) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345474257) (lf 1022435872064864268) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211529) (lf 140747018665998) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384593) (lf 3244369) (lf 990910675344359446) (lf 1384593)) (node (lf 12819243175) (lf 1026943867054456839) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125297862) (lf 8412697182392592056374) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1663147) (lf 124809335046180) (lf 1663147) (lf 1663147))) (node (node (lf 1543675923) (lf 3441023) (lf 936836690403262496) (lf 1543675923)) (node (lf 1098979476296204436) (lf 131953610063926) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151126) (lf 138546787287116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 1022435876628267088) (lf 2007251) (lf 2007251))) (node (node (lf 12550627475) (lf 1008900883591462956) (lf 990896383437815856) (lf 12550627475)) (node (lf 1024045) (lf 138553901154406) (lf 1024045) (lf 1024045)) (node (lf 53332690034775) (lf 8412724221582542372950) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072701) (lf 5534689832924518449166) (lf 2072701) (lf 2072701))) (node (node (lf 10847144904496058220550) (lf 1035930177937129530) (lf 999920076709412932) (lf 10847144904496058220550)) (node (lf 8486466157489772093574) (lf 927840484519936052) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811075) (lf 124809334865934) (lf 811075) (lf 811075)) (node (lf 3178773) (lf 8191075026037589147668) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286727) (lf 3326229) (lf 7674584206371291693076) (lf 286727)) (node (lf 12282290339) (lf 1144016568389681157) (lf 8191291226307494019142) (lf 12282290339)) (node (lf 5973286983) (lf 1080962874132234292) (lf 5973286983) (lf 5973286983)) (node (lf 1876069) (lf 1022405086275698708) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767374980) (lf 3473749) (lf 120956346236950) (lf 7379454317793767374980)) (node (lf 16040468623) (lf 1144037459580928096) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092016033906830) (lf 9371972910223507357750) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194637) (lf 1022413883576811558) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 94567060045829) (lf 1153040262600785952) (lf 10134659219)) (node (lf 34638441930775) (lf 12482936890) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 1008926169741606988) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 124808529248336) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 1135001673158066220) (lf 7969885249331675054128) (lf 120409073868947)) (node (lf 8523341883) (lf 6862999537914772619308) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701903) (lf 8855464093750886432854) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153060609606975708) (lf 7231799294908138962958) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1204363) (lf 3178789) (lf 140752253517844) (lf 1204363)) (node (lf 11342766245) (lf 139646433067013) (lf 1153043564356943952) (lf 11342766245)) (node (lf 5302231115) (lf 8265123228703135580212) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 1022408384944848918) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624369291) (lf 3375457) (lf 7969885237237047148570) (lf 13624369291)) (node (lf 11879686313) (lf 1135039056419192944) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573321) (lf 8412643141396086767674) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211047) (lf 1022431476434206768) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 13825531982) (lf 7231979450987862016036) (lf 12147925139)) (node (lf 105015642841239) (lf 16107044940) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 1144046255204073548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 5903597691702104670220) (lf 2007269) (lf 2007269))) (node (node (lf 120956615032972) (lf 963869285364187188) (lf 140749300367408) (lf 120956615032972)) (node (lf 401441) (lf 1008900880974053420) (lf 401441) (lf 401441)) (node (lf 9371954918371161194702) (lf 9372081016405773746266) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140203773386943) (lf 1153012773601722382) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3277113) (lf 7674584207470803320854) (lf 1105927)) (node (lf 1532075) (lf 117656804573268) (lf 1532075) (lf 1532075)) (node (lf 12248998395249496195084) (lf 837769591886659638) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13282160193960214593576) (lf 1022424877887946778) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1216014781417381894) (lf 3391851) (lf 6789194540624220913696) (lf 1216014781417381894)) (node (lf 12550840499) (lf 123156845821996) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 9371909862027747311674) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 1022424880303865918) (lf 1974385) (lf 1974385))) (node (node (lf 2214797335) (lf 16107217008) (lf 792724800862027814) (lf 2214797335)) (node (lf 12416639157) (lf 15435874388) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 8855473096552094679118) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 8191093036038052151308) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013854883) (lf 1135006071204577332) (lf 990899682912272446) (lf 12013854883)) (node (lf 55531042086981) (lf 8855419034664868462636) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490653) (lf 1022399588180606988) (lf 141302345490653) (lf 141302345490653)) (node (lf 1157564759124345056) (lf 990906276760911886) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 598041) (lf 3293511) (lf 990899680227917846) (lf 598041)) (node (lf 130304007577765) (lf 1080981567373705302) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 9298086854736732602422) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056429) (lf 124805308022816) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 3187075) (lf 1153025968949411872) (lf 10805715087)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 113255335444556) (lf 1761367) (lf 1761367)) (node (lf 9445818464107209818288) (lf 124807723941956) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12416458905) (lf 94566926090284) (lf 8191327237512327004198) (lf 12416458905)) (node (lf 1126004372998013082) (lf 139652607492186) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675210) (lf 1144039658134208596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 135256306548920) (lf 1153025967607234572) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 125906229469349) (lf 1144014369970962486) (lf 990900782826569796) (lf 125906229469349)) (node (lf 127007083520195) (lf 8855256909476329340980) (lf 127007083520195) (lf 127007083520195)) (node (lf 141302345441441) (lf 1022398488803180558) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178765) (lf 7969669061156398088212) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3277079) (lf 7674674278363839266836) (lf 548875)) (node (lf 8486322021408760414342) (lf 5637767173) (lf 999920076843630662) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 8855364995867386429492) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280612) (lf 1022418280415428628) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2885787659) (lf 3178841) (lf 7231844337501482516506) (lf 2885787659)) (node (lf 16040583335) (lf 1035953267681312868) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192783) (lf 9372080996614564446262) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693613) (lf 1022425978204897318) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 11543830572) (lf 1153043561135718432) (lf 10403111059)) (node (lf 65424633159703) (lf 125356808634426) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 1144034160575987788) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 124809335472216) (lf 1859795) (lf 1859795))) (node (node (lf 14832378011) (lf 1144008872412823596) (lf 990906279042613296) (lf 14832378011)) (node (lf 140200551866551) (lf 8855247897879028072492) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 9372081014206750490710) (lf 69825364418639) (lf 69825364418639)) (node (lf 69826975096895) (lf 1153003977508569102) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1597587) (lf 3309861) (lf 693636812966674454) (lf 1597587)) (node (lf 12416524453) (lf 113258758045774) (lf 999917871512141912) (lf 12416524453)) (node (lf 6107521035) (lf 8412724202890844700724) (lf 6107521035) (lf 6107521035)) (node (lf 1108016365720846502) (lf 1022424877619511318) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 140752253567002) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 1144046255808168048) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 963872580610719802) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927759) (lf 140749300326448) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256632912558071889926) (lf 14362386518) (lf 990899681167441956) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 117661569302606) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 8265105228598277226574) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 5903624713299868942348) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509830161) (lf 1008905281637974068) (lf 1153025970560024632) (lf 6509830161)) (node (lf 97322144410151951708749891) (lf 1144008871808434220) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144037465621446862) (lf 9372026976508780085344) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 9445881521099197104318) (lf 1153018271159943182) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 581639) (lf 3350935) (lf 7674593214670058078230) (lf 581639)) (node (lf 1417261) (lf 125351037140999) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 8412553067204515938358) (lf 1695823) (lf 1695823)) (node (lf 892971) (lf 124804905369626) (lf 892971) (lf 892971))) (node (node (lf 1187857) (lf 3408241) (lf 990888685782564896) (lf 1187857)) (node (lf 12282388643) (lf 138550008840236) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 9298140900131284402234) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 124809335259198) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410069) (lf 16912449543) (lf 1153022670817132582) (lf 3825410069)) (node (lf 12416622745) (lf 119861129461846) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388194831515674) (lf 9372081009808703979598) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577781943) (lf 7231916387398939181068) (lf 16577781943) (lf 16577781943))) (node (node (lf 55528894341157) (lf 837769590141796357) (lf 7969930293024530235454) (lf 55528894341157)) (node (lf 109964384813188) (lf 9371954890327439704108) (lf 109964384813188) (lf 109964384813188)) (node (lf 123710025179297) (lf 1022408384273760268) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260675) (lf 8191327224318187470862) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384583) (lf 3440973) (lf 990900779739562006) (lf 1384583)) (node (lf 1062946280693907620) (lf 1026940570734198874) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609573945487) (lf 1144014369366638646) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056431) (lf 1022413883442593828) (lf 2056431) (lf 2056431))) (node (node (lf 11879456909) (lf 3416479) (lf 882793494874718240) (lf 11879456909)) (node (lf 134702591025317) (lf 113261912113206) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1080977167783411788) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 1022435875957178438) (lf 958547) (lf 958547))) (node (node (lf 50031738707987) (lf 94567060373548) (lf 1153043561538371622) (lf 50031738707987)) (node (lf 483373) (lf 138553498501216) (lf 483373) (lf 483373)) (node (lf 9224371956382669815962) (lf 1144046255204073556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040507) (lf 990906276626694156) (lf 1040507) (lf 1040507))) (node (node (lf 8412526037914533249156) (lf 927843786880041018) (lf 990906280384790596) (lf 8412526037914533249156)) (node (lf 118211393151171) (lf 7896044232040197341236) (lf 118211393151171) (lf 118211393151171)) (node (lf 9445746397716005191840) (lf 1022408384407977998) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293453) (lf 693635713455046676) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 990899680093700116) (lf 1138821)) (node (lf 3825541159) (lf 119855827861580) (lf 990910679236673616) (lf 3825541159)) (node (lf 13490512069) (lf 1008905279020630068) (lf 13490512069) (lf 13490512069)) (node (lf 1062975421309026468) (lf 1022431474555158548) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5033385995) (lf 3342681) (lf 7010501423015074758682) (lf 5033385995)) (node (lf 1071961176731369614) (lf 1144039658604183652) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750395921) (lf 1026922976333365306) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177957) (lf 1022439172344627238) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 12080701492) (lf 7969786163542802956324) (lf 14161240211)) (node (lf 101717107957927) (lf 139650460008506) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 1135030259721961548) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 124809469722718) (lf 2007157) (lf 2007157))) (node (node (lf 10805747853) (lf 837768495797583924) (lf 990910677089189936) (lf 10805747853)) (node (lf 516153) (lf 837764094328520748) (lf 516153) (lf 516153)) (node (lf 140202833862875) (lf 9298167939321234718810) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093884496544902398014) (lf 6493974567954688507918) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 106501) (lf 3309863) (lf 7231844335302459260950) (lf 106501)) (node (lf 3959791659) (lf 1008919575289135182) (lf 17181671528) (lf 3959791659)) (node (lf 14698504387) (lf 8855464075059188760628) (lf 14698504387) (lf 14698504387)) (node (lf 57731273498697) (lf 124809334931478) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887797121270329483268) (lf 3457381) (lf 7305649331493499338784) (lf 9887797121270329483268)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1135009369000935482) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175194319) (lf 1022421581366280248) (lf 16175194319) (lf 16175194319))) (node (node (lf 118209782145171) (lf 15033475168) (lf 8191291207615796346916) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 126457662455886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 8412697195586731589710) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523800631) (lf 6493974566855176880140) (lf 8523800631) (lf 8523800631))) (node (node (lf 123156108083344) (lf 1035926877187244039) (lf 8191246182614638837816) (lf 123156108083344)) (node (lf 13624729795) (lf 963864884029325356) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 9298240002412830916708) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304359002337) (lf 990896381156114446) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1630343) (lf 3490115) (lf 1153018271696814102) (lf 1630343)) (node (lf 3288703013) (lf 138547525812308) (lf 3288703013) (lf 3288703013)) (node (lf 52232238784527) (lf 100061195894838) (lf 52232238784527) (lf 52232238784527)) (node (lf 909355) (lf 1022418281220735008) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 3506545) (lf 7674674284960909033504) (lf 5435957263)) (node (lf 6863008549520194945170) (lf 12080218164) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369477) (lf 9298167921729048674362) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507191877809) (lf 140750239850558) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5973155865) (lf 17046757502) (lf 1153025969352065062) (lf 5973155865)) (node (lf 3959840795) (lf 131955757547606) (lf 3959840795) (lf 3959840795)) (node (lf 122610379350171) (lf 1080981565829988436) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577667257) (lf 990888684440387596) (lf 16577667257) (lf 16577667257))) (node (node (lf 88255274414894044026257412) (lf 100064618512438) (lf 990910678028714046) (lf 88255274414894044026257412)) (node (lf 125357748953220) (lf 9371981911925203976236) (lf 125357748953220) (lf 125357748953220)) (node (lf 123709890961617) (lf 1022424876948422668) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 140752253468686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3457359) (lf 8191291199919214952470) (lf 1384581)) (node (lf 1062946280693858444) (lf 1135026961925505114) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609439662223) (lf 8855401025763917086774) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859755) (lf 1022425978070679588) (lf 1859755) (lf 1859755))) (node (node (lf 14027202705) (lf 3359103) (lf 1153030366995988512) (lf 14027202705)) (node (lf 1098979476296319124) (lf 123157516910646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65427317907479) (lf 119852807913548) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023669) (lf 140752723689542) (lf 2023669) (lf 2023669))) (node (node (lf 1270064576834265106) (lf 981879285692973100) (lf 828759095439196208) (lf 1270064576834265106)) (node (lf 8389091373) (lf 138553766936676) (lf 8389091373) (lf 8389091373)) (node (lf 16980386013) (lf 8855419057754612645974) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 999920072951316492) (lf 2089211) (lf 2089211))) (node (node (lf 56628540153895) (lf 981886982274367546) (lf 8191327254005001420868) (lf 56628540153895)) (node (lf 7896134315035445444742) (lf 8855274923874838855732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859683) (lf 1022425976594284558) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 7674566191972782178324) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3211553) (lf 8191327227616722354196) (lf 1138823)) (node (lf 7046766629) (lf 126452897726540) (lf 999920077514719312) (lf 7046766629)) (node (lf 14564270277) (lf 8265105214304626065460) (lf 14564270277) (lf 14564270277)) (node (lf 65427989127239) (lf 124804502716436) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 13624254603) (lf 3473755) (lf 1153018271965249562) (lf 13624254603)) (node (lf 7583703085) (lf 1135033558861054054) (lf 7583703085) (lf 7583703085)) (node (lf 101553310987325458780586000) (lf 927843783457488954) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676909) (lf 1022418282294476848) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 12483354682) (lf 1153018272636338212) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 14630469708) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 1135032458745249868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564565) (lf 124809468772446) (lf 7852564565) (lf 7852564565))) (node (node (lf 87971266199692) (lf 927840488345157684) (lf 999920075367235632) (lf 87971266199692)) (node (lf 4228325409) (lf 9371783753541599313964) (lf 4228325409) (lf 4228325409)) (node (lf 122610245099727) (lf 9371972930014716657754) (lf 122610245099727) (lf 122610245099727)) (node (lf 141304358953151) (lf 1153009475066789902) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1155205) (lf 3309873) (lf 720658410730946582) (lf 1155205)) (node (lf 11611234467) (lf 1080977169327194190) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 9372026952319524274228) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227497) (lf 1022407285701640218) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 774698310208405636) (lf 3228009) (lf 738678306798600224) (lf 774698310208405636)) (node (lf 3557187603) (lf 113261241024556) (lf 3557187603) (lf 3557187603)) (node (lf 1080987069898621072) (lf 8412679170193105797178) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958119) (lf 124809335210040) (lf 1958119) (lf 1958119))) (node (node (lf 963870386017198214) (lf 15435874309) (lf 140752253648932) (lf 963870386017198214)) (node (lf 3825655849) (lf 14362001492) (lf 3825655849) (lf 3825655849)) (node (lf 14564384921) (lf 9298167932724164952142) (lf 14564384921) (lf 14564384921)) (node (lf 2089207) (lf 990879888347234316) (lf 2089207) (lf 2089207))) (node (node (lf 11208532131) (lf 1080962875676033076) (lf 999920075904106552) (lf 11208532131)) (node (lf 1613893) (lf 8043744281021662281772) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 9372081028500401651824) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 17249050865) (lf 8191237152325639897102) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 598023) (lf 3162439) (lf 7674701301061115166742) (lf 598023)) (node (lf 97318390292645) (lf 1008923973335646294) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1035927976699068470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 614443) (lf 1022431475360464928) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3473779) (lf 828750299346173984) (lf 3288604689)) (node (lf 3825639445) (lf 123157382692916) (lf 3825639445) (lf 3825639445)) (node (lf 64327135043605) (lf 9371972912422530613306) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419117745) (lf 1022431477776384068) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14563877015) (lf 837764092583575557) (lf 1153030367398641702) (lf 14563877015)) (node (lf 105015911276699) (lf 125358956118106) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1144034160575987796) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248755897) (lf 990893082486964236) (lf 17248755897) (lf 17248755897))) (node (node (lf 125905692565667) (lf 1080963975187660854) (lf 140752253861950) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 7600878312461798129716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890896033) (lf 124809334849548) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 5903633724897170210836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646737) (lf 3260753) (lf 8191327228716233981974) (lf 1646737)) (node (lf 11879637135) (lf 1026943869403299936) (lf 11879637135) (lf 11879637135)) (node (lf 8191291231262545068174) (lf 8486484158687564480566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023323630321834) (lf 1022439172210409508) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812111379) (lf 3473791) (lf 1153035864554209312) (lf 1812111379)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 139646433132620) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 972891876976427088) (lf 2007219) (lf 2007219))) (node (node (lf 14698111123) (lf 1026915281966759980) (lf 1153025970023153712) (lf 14698111123)) (node (lf 8389042221) (lf 139653412798566) (lf 8389042221) (lf 8389042221)) (node (lf 53332690034767) (lf 8486511197877514797142) (lf 53332690034767) (lf 53332690034767)) (node (lf 1711436586065756268) (lf 1153002877996924942) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88859811120682653817520134) (lf 1080966174076698682) (lf 140752253911108) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 98961684267060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876195) (lf 1022439170734014478) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 720657311219318804) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p37728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x271c4fe80872526015c31789971545271e4e389fd808601147928e850c123baa4e3c0f70df21c043b1823126c6021c949866f0e121c0431780570ef6265c1b889fc932f3c9474e86211df119ee4fd87090e0219bc37c93630cf61b8c37086130ec6185411880f7008a021c4e3877b06fa0dec1b8896303d2265a4e3c77b140a0dbc1b6898703d2271a33dc9fb0cde4da433d82310dc527ee380866f0df21b8421087608cf74d8c33d866f0ef62e7437389fb19ba2a4c54a808701e209cc5e849fb8ef63ad41b883a713f627e4735936b81ea021a5ced3630ef64dac1be8371173a27ec4fc9350a6d74d8c3bd8cdd15262a5404382b317a30dbc5e853698e021be43b15367817a09ca9b2c37b06e22fd29b1c7010df21d849b0c16b0ec54d7e1ee8a38a6bb16046ba4a6f94e229bc043535b80d2074c9acc8290fb90f5e02283d68fc31f8409088cb10054d5e29b92b980d24ae444a5353a6a61f7a9aac41102aa16ec29b84a511264d4e471887ca6a30acc043534f80a20a6a415c8e310554d360758086a69705ac043534985564d1e35c8296a68b493438d864d0efd4d0e26583b907ed4d0619b8331021e057409d53338ef215ac2b4867126654cfe991856d0cfe134c2688243047e00ca97dc7770d864bea99ec773071622b293bc5c124ee226299dc0f3036d2236472888ca67305ac118933781ee021a45dc8d511754cd61fa862ca6671c143d85331898e15f42a4532f81ee12fc996c08505694cae388867ea65323bc45452c98bf64b22993c7330d5a1e4a992c0e901994c8e33a870f0ad94c861ee8622a63f1dec9228369248e0b4c16a92ea902b239c40a531da57201a2922c77b0cfa092c12692449093229442444fd898e13f23ecc6a90fb1232635487928cc32324330531b8d6a1ea298cc69b260710cc98153178e921ea2974c77b0e260b4c16a92e90add4c563bd8573030a15ac2b4867d0e260daa3e9c7d311d94c4e24686d0a5ab1dc4214869125a94b7e123867e8fb31dc444d87d925bd4c463bd824707221b0c1b187070f611f6644c87930fb21bb4475877ea61f23e444c52df8ee215342a5865525bd1e663b78798a61b0fd492052678d621e6247bc77b24cd22b639b879691371db447b88fb0fb21f4c475889b26191f563ea88aca61b15342a5864d0dde1dfa985c10f02814c2635487370f254c1e29684fca60b1a4497f45278ea20cda290c5270e0a1482981c6b70cfd4c0621a843100654bfe3b7877f257e1e563b787330d5a1e52313c5fb0c4d4bf630086bd07ea1d3431952fb87221eaa97cc3930f5523163ec88c50cc14bde34d82ab04dd22863ea88a0a5eb1dec3c552f38d224bc62c6876f25de1dfc47587d9113223dc92852ef8b1a10ac358876f0dda1bbc3c984bb0a914bb6477889aa5d710e4974c43700654b9e3c984bb8976226a972c0a70776045c01952e38d4209ba970c29f0d9d4b7e3798792a5bb180c3028032a5b71cd42c78792a5b323cc438c8d510e14b5e92488cca5ab23ec3e9889b11ee1f64475877f0dde1522969c6a925a31dbc3ca52cf853e1b42966c5ff0e561a7430a52cb8bfe1a7c94a52bfa57e23da463c8c70cc14b261ee8626a58f130c27d47938ede1e4a962c549089221ae4358898a58723dc435c8f910d54b0644c92bf91f223aa95ec6bf041d4aee083812aa573232c3f052b785a21c540898332a56b010c11381bf03dd4ace18e835085fb00f40a884dd02490bce17986ff05f94ac63ff92af91d2207a0bcc4cb0ad105de0bc800b02ed4ab6086810b0e294aae1638362a55304e43a8813aa54f0b1419952418e9e4902952c7070e26147a284c5010a121c52869d2a5218e089486952a58442088c86f52a38082058c04352a18c0218a433f529f837e07b294ec72905ed0f462ff860307a14a6694a867f0ef2062287ac229044e09ba877d29921de102c87e50e9a1d243d420190eea1d3102420790e8a53711c41db83f6a533104c20790eaa52f11c491f52958ef6090433f5111847a4442858c223043e42c2000c00d0002095c0e8529380aa08ac04345178d860e52288c5170a221c52888c6bf0529400688886cb21fd3ff680087a51ff94a4630087770e8e1c52947c351251b1ca417d528b83160bea944c19705f520a64748828a507089c9415287801a00040e8868f03a94a160b381b6a50701540df820e90bf239c42f52818eea1a743958784a4ff01ec2a2527d898614b427d527b8d8a121a93cd25f0b7949de47c88a689771f4c47d44b5896a01fc25d52758916109c2245243a48615ba92cc5f90e421a3c92c5273858e0bea938c899098a0f1c3ec888309c149be05581cb04e949b63ba86a10e4a1e12935c52d0b7949a62ff8612a4cf0d941b386ff0cd61e2a932c80d11c61fda931c7510e2949463b786b108561e4c379854890ab1de492847d78fae2152930c41f0ec1497e92488a6a4bb1de4265859f0866159a92dc7790996167c219856e909723bc4255259839e184292bc76f1132226c3ec87d311d623ec3bf86490f2549561208366a4a71fcc4738878a4a310cc265856ea49f198447d88c791de231a926c771098a1522925c3b1082e1c9c1e9485190a2492647c88f6a48f15b43898368a48b15b4921c4d109a600ca920c6010d7e0834319523f876e0ffa91ec74b0f6148ee03d80810569) (ReplayFast.packedGroup 6 0xf221e6c03d079902ce01b80b2816b00dc05a40af806e02ba058c037016102de01b80b68267012c0994131809604c2097c04b025d048e01c81228187012406140c5809203120fec04d03f907fe02681fe83f701340fd4203809a080a092c0390249076601d81d8840301341004121807204821f0c04f07c10f8e02783e287bf013c1ef47978ede1e5a436c8ef10d922ce47788b28fcb23e43f240159196005242dc8cb10b520b6465882c8fdb232c3f648af919623023fcc8cb0ff121fe465887e90cb232c43247cd91c61f32452c8e3117d20d64718834901b238c406480191c62002431c8e310c50ebe45783ae911322bc4444873915e21ca330c8d50cc1228e46a88d2910b2394442485d91ca22d2427c84f10b9225e42788969103213c4404869909e21a211dc8a50475216645288c2909b2294426483f914a20fa41bc8a5106d20be452882e8f9723a43e5485791d2216240bc8e9102d1f2647387c89077239c451483191ce20c237ac8e10de920e646f86f48fcb236437a43af90ae0eba11dc83b04751f8e41c823a80d31f9403447dd8fc601a23edc7dd00d11f3e3ed8068802b1f3c00a47d18fa200523e6c7cd00291f2e3e58014a7e70f1c346871f089602ac13a81cb0c21499e3b7926686bb1dcc1ae477f8eda1dfa3cdc76f0f3515363b8854c8aa31dc42a845498ee215222a5c7710a95153e3b8854e8c1f17e430746118bf218429dec69b27794da60299368a76f1ddc9db538d8eee4e32992c051264919be3ba866ea687015c9a152558ef649529a4c23d26914c6e3bb931aa62f1ddc98b52a980a64aa295ec05525794aee02092baa5c70904971530b80a64c2a96dc6b125b505e63bc8178a5571dec955529780ae4a5a94dc05725354a7e113929e841f015410743fb80ae0fea1ffc05707fd0fe602b83f887ef015c1fb43fd80ae0ff291fc057247d1eb63bb87ac8f571ddc3d547af8eee1eba3d4c7770f511ec63bb87b0a47b1ddc91e41ed808607b22b5c7790ad515a63bc856886d71dec1b5456f8ef215ba2b3c7790acd15b63bc856c8f0f1dd43c341c98c0a07221dec603077918ce30086328277014c09d413d80a604f20a0c053028104fe029813e819b014406640bf807e02fa095c041025504e602981388c2b17fc30a46198bfe1862318c6010c6118be300862e8c5b180431641eb808607aa0f9c04303e507be02181ee83e3010c0f843cf808a0f3a1eac04507a90f4e02283d286c71dec1b143658ef60d921b3c77b06cd0da63bd83688c2f17fc30b461b8bfe186a3c5c7750f151e263ba87888f0b1dd43c247838eea1e0a051c05101454f563b693d4a783010c9e053f18d2e4e129cec69b27394c8e3bc932287a301141e8524b808a492a7a4c25b04ae3d223e4c7c900294fbe071840527054fb6034811f0ffe1f729f5c3fb0c060ee438a53e98e2a04649f053e78cee0934125871527cb13342678032a7c319dc9f053e39d9a3b1c708937782a200f49bb53e18cea02a496e53df877610ec01384d48c4b06a40d1809b017d119e3568624814703ac23380a2a7bb1bec38187608147028c066538b8c0208349c553db9676163c5ac53d98e4e1d829ebcb6f0b022d929eac7710ede369a9e9c7430d6e4cd63009334a7a3015c29053cf884e122c22f53bd85664ef29e6c7330e6a36329e1c34b27854f2e919913b0c1247f2309c72724c2184a3b5d0ed0c1242f23b4c7690dee1daa9e4c5f526f715049bd53c782be05743b253c58ec21d8c0b58350a7870d2404353c180de008c0f753bf80a6015419b53bd8d6e12bc3735329a49222c2476d32911d94eee300938aa76f1cfc9c653b3a73a25349d993b6a7730e241c389d0a76f0df41b88960a7674eb49d98912a76b1cfc97d53b386f625329d8c42b24994ebe1ee8ef2a75b010402193ab8e5249ca9d4c81502e54e2e3a0938aa74f1acc37153a5898e162c2a5487791aa21da9d1c58b0f254e86020803f0032005c0d4819f0aae06229bbc4dd26ed140e2818714a73f0b5c38a53978e524e5a9cec03f00860aac11e8270a7370ae419d8310a73316642f953978082010c162834705f14e561098e98a6e74dcc034539384f60a0c1b5539180d24dcc05b538f8d6e12ac370538d8d6a1eaa9c5c6b30c5d226644c88f9114e16f29c4c86b08894e1e3a1853b0ec14e162ff87270c2522de46a88b6818f012406346238d5a188a3efc8e30fbe01a2412c8810362213c412538389464d4e9a98068a6b301a49ac81d0a70322d447288f0a6ff05740434b9d973a14d29bec88f1013239c404537b8a86021a33dc1670cf5236e47788db0de91f863f0806893fb06c44fe880ca6ef4ddc090937991221ffe47487fea6ef103429b537580d202bc9b9c9970fb94dc607e81309a674dc42be857f0b0234ca9b8d3711a8216246c153718b161634697536f9a6a163c6b9536d9af6160c69d4d2d8b0a161c696536982be04e2957cdb11b2e162c6c047e9a55e1fa29b1cb7d07ba2cea792c5431df312cc0434eeb80a2015414a4e9d862623f4421c8e510853a162bc81a89cd71ddc3bd839491bb239446e86f49127238c4494bd1903a1fce47387f2973b224c4fec8e3104127ee1ca8292938f0e1c1c48c50932f23a43f4470182d219ee07980868cdf19ec4fd87090e0219bc37c86e30dc21d8c9b1823101ee)) (q (ReplayFast.packedGroup 6 0x384412849eab1b0b241678350aaf70b4c12583688793100c1d681212af60f22ac5c62103f95626404812eab0f036401b804b01fa1f82ac2c2ed02551216434881288ff11fc242483f8fba20fc15255838b7648c231cc219009a00ec0dc863903fa20c441387cf0c7a074a427c3c9109e1fc2a1fc421010a020ca1f558181ee12faabfc08501021512abec12f002207eaabdc84f100d4d6e36592388c7300ec31c863526b555e604580b30fce1fcc061557788321482abac2c52a7955ce3a786bf041a18baab8c6690cfa09baab7c6a12adb1cb43c5556b804a0f3aab4c025010d54de0729536aacf045438a5565838607baab1c11f001602baab0c7270c29557e19183190e29557641787eeaab71fac057555981fe0482aabc7ff0241555607e955382421ff440488c2aaa320c4413554f905e2012aa6c309037207faaa5c9970fe9552634f867f04c61852a83c11f2a0e04c2aa3c10102ea04c44068818aa8b026407280ccaa871c443818334aa8308b40f7553f845e07b2a9ec745066154ee0799284aa73051ca9781010fee20340984b9197f20dbc5c85537813202fa6c6c4cb0a45330666083711b1954d62c2858b1b21192632492d0aa670404097553181aa034c865552f81220312a96c0e101ae3e5a802c039007a00ec802552b905e1f72a94c31d027d549e3ee88590c8d549626384c31abd548e86791970b76463aa90d3e50a454ace20b92b2aa3f06e40e8551d84ca07b2a8dc2e31cf239ec7288e752a3316ec9bb55179c3e54561718e80a6bb36249ae8d7caa271c6497f55118b7603f49bb4b8786fa0dc41bd8b86a4bf1e6492f85c0a6571dec12386c526560da2a87c77b059a498aa7ac2cd29e9543626184e2aa17056c09f5509823e541e3ff880aaa0b0a740558272aa071cb416387852a0319ac1b454ff8572527aa7ec247255553ee10f931ca9f31a34a5e54f78fda200aa7ac38d06c953ce1dc84d4a9e310a422554ef8e4a1d82a76d3e706c553363a294cca9d70b341c69104a9d31cd43cb54e7821e04eaa72c6f30caa1522a71c34729a5538648088f529bf1e643cb86490dda1dfa64ccca909163262a6ec74b071e1eaaa6dc6a10f0953661668714a9af14ac3b054cd8e52533299ac6bd0e9a4cd2a6ac1cf0e42183aa69c2c525395346396878491a71d2c36188d2a99f1c943b254cd868e1d92a65c2c5068e0bd2a64c23d04e5531e11e8296a98b08f433f54c381b202daa50c69129415306262854aa97f1b0c1c887b0a97b0f1c30854bb83d20beaa5cc2c728ed52de603848b181d52d616393e7255552ce980867ea8471cbca1154b18efe4afc3cb54afa7ce0da2a34c6bd28d152b63979268a95719642a454a9813200ca6c5c73b0e7a362aa53c159027152961638368a94707a430a54a18d262eaaa4fc5fb0e762372a4ec2c706c9226e44d8796a93710ac2148ceea9331f94475530789864c1aa4bc67d04e552560af813ea92713bc907549180f612faa47c2c705ed52360ad8138a9171ffc3ed548983d21a7c30d54878e36500c9609246a90b061498f54838d421e2aa40c6c50cfd51fe26184e0a8fb1cd4296879724be16faa3dc24106c551e61638714a8ef091c1b45353a6a61282a3ac8fb0fa61dfaa39c68b0e321dfaa38c241255551be0ee826ea8db1314a30546b8e82516aa34c3f508f9519e1da83cea8cb1d1c35d87a8a4af495c2a4864d0caa1dfc95f8792a8c71c8c46e54618e36239492b854911f619543c9545f87b218b2a2ec8a10a95516e35f862ca8b3222447a545787620fdaa2ad40309164fee9fd88f4a8a71a34296871f09860f1c270844528a321c4443544f8e8e1d84a26c6bb0e8e106c316544b836a17d2a24c5770f0543de87f90f708a63e7aa23c16306a1511626e9028a8874bb42a454418aee17aaa1fc761287b1ca41a8543b87d24d02a1cc69d0e561e0aa1bc8db11f550d645086f4a8331a74a0c5433878e5092a18c15d027150be1208368a85b08c41a8542b8fba20dc0fd542989f6223444e542784321f7a882c24706c5430e861862122094c863469320a84b4e4c923542383d20bd2a10c8fb25da491a472d2ed0fa62392a0fc3c7283b14b4261871f09c1506e3e587f4a8331cac93454178aee1e1aa0ac0a10199504e36194118e7e1ea2a07c429117d503636193168f5f1b0c3d7540b8c1a50262709407911222e2a02c5750f05500e348877ea7df10cc9f753f98d224fe4a00d2c10efd4ffe43b889ea7fb1b0498b53fb8faa16f29fcc4c727ef10a42a453f58d8216743d453ef8ae6159a9dfc7250ec54e962158548a72713849c8c88511394dc60178138a6ab043c09c5345885215329a0c5210a3e133c09c533f8b26132c2b353318d164bfa990c3c70c194be639f92c58d821ea223fc67108fd4ace1d883faa4a322842a4524788524932921c04f27dd3c9601b939091f31de499f48ef8ee24b12474c4b11e49239e9df934091cb1db49a248e38ef2490a309c5ff0c252386070935491bf1ce499048d98ef6491a46ac58d24a1119e2fd846691a71ddc97c48cb8ef64e4a461c04b26e1188e2fd86228cf708c433d48c18ede4e9245fc771266122d60ae92b2915b1dbc456400184360002306c5f90c19047e01c811e83af00ec0eb41d38076074a0eac03b03a9074601d81d0879700f41e543c9807a) (q (ReplayFast.packedGroup 6 0xb8ca8f567382aa053470c5671874e3832b37c6772cda1c3c38885ff0c02181437d805521ea083c95a92dd05ee0c8408c52b9a5722a2ab36c043007e09d2b35c0d92cd3023405755418bfe1814aa0566781c603546fc566585c63062b31c30917c1598616f82dd1c11597e2ee9608acbb087c10c8e6caa5754ac0ec565b807a00ec73a56598826103c76f535983724d62792c4431e49594eb2987daacaf03640708ddaacab1f7c3ed87eb2ac71ffcab156538ffe0492b28c039007a384ab22c0e1029a00e4401931d08265912b1fc66d0cea11f4b1f8e1cac9f00e49f6564d85da57cab16cf070b763c4ab02c0570cee180430185dd08320fecb04827504e6010c11780f72c0a58b4043564b809a01246f756498d9620fab23d6471d5a085474c5647844608647435645874e3ab2b0dc41b2c35590eb208e611cca16d472f5641ac823bf42db8f04ac8316ec2dc8f10a487203c0984d4788a200e43008d471ca63a1c0a69242ac7f180470f8e171c1a382c3658e151a8f11443108d46ac7b03fc9bb563b9e021b2c75556399c221374763537d82624df429847e981b2023405787e9036158de20287daabe717fc30295f2ac6b3af475c84431ba558ce3048e5aac63051c098562f809e012c718562d82ba58ae381870f0c02180c292852308d20fe2b14ce632c4f3c042dd8f0eac4b197c2a7540b8d1a0f1ca055623892a0f1c76f56219cb61374730561f88de5512b0ec8590fb9586e30086030a0e0feab0ccf151e1616ec7345617883a0f4ab0ac2b10dc54ebe02093aeac273a0470f82e11d85584620e9608ac1f17fc3008d671ade18d46b5560d9d860ea4756560b9ce2182475c560981e212fab02c16b010e08c4b025607a56a0a4ab02c22f04e1580e07884b6ac03032c96e55fb8b1e2cca95cc7030cda19d4387860100a6014402b8a810a52121c52f92b9146d57ce11781eeab0f0864ac3536f8f1a34cc9b754a39cae39441708e069c733bcc78884ef1c714ebe084809b25b94ae62c793ae93671ed498d49a38e561e2a486c18302fe00ca42dc72f294521562c58581197918a665d85851991017e025805f1f1d0cbe95c85308653198c335829682471a7c934405f86521ca40268fa700be0c847da8329009e3f1495d8f7f24961c9c7e092b5065e3f7202fc329009e3f1402f924b1f81017eaf98f7f1366013c7e286290a1e3f4c28c8fdb09ce0ca40268fa709ba243402f89a30246216c30392b51f4218247ee412380a616dc2da8f9f1f9a056c07a80872526089c7da82e11f41017e26e8fdb09ce001402d805f05b21cb40918807112e14c42d985b70b6a3f5c7cf8fcd0af203d425b818f10a957ce1948e058e524aea527c3b107a526ce0278fc50c52143c7e985191fb6139c194804d1f4e0fb420c841725063f747e68fc11f4216d4304885b09ba3dfc7eb92bb03321cbc2f98a7c90b7002402d805f0a620f34315c85b112918a6194804d1f4e3f743158fd31366020c042813d005a041c314820e936718ac7e98fdd136657fc09e49b38652013c7e2802f020e0fec314cf7f009e3f140268fa70c521bdc394924b0e4e57cc7e08fa109ba1824527462b809e3f140268fa71fba0ca40af813d020e1ca4925875d0e4e3dfc7e08fb5256a0cbe7d082e10c1226ca194c04d1f4e013c7e28e051c060ca40af850f08360cbc09e802f2b2a18ac1fd432f865e0c843b152b78866120a194d5fb1f3e01347d3804f1f8a0ca4afb804d1f4e013c7e28e051c065234017802d0222083c28e808507f50ca6afd8f9f02b601347d3804f1f8a3814701832b065e0ca419092b70a3a04eaafdc04f1f8a381470196010a3a57ec0278fc5009a57dc7d3451d8a2a147438a5601809a3e9cb00804f1f8a0ca40e395f7041d5806114822b1f5e0ea47da55fd903e1ffc08f55fb809a3e9cafe95fb2bff05743b455fd865e0c843b255fb827a00b43b495f98456083aafbc62b0ec14aee0ac92baabeb06fc0f555f3a56a18baaf8c2d304960d8a36ec7550eb61c5236bc6dd0dae19fa974c71325d1093633e824b049a238a306c3c70c195186262858d28c157be39b92d0abdb08bc0f955eb805a07baaf4c69929a1579e3a283328dd71cd426392568dd31bac33186e891bf17ec46f55e582b604eaaf1c77f25824e92af0c8992749577e2d087b0abbb432c871839d21ad576e0ae813ea5d315bc21c92e8abb3132c28f55d787ea1d3428f53a38e6a4e8aaeac561263d53663a294d8a88b1a7c1395203a406511491854d98ef653620bcc59302f1574e219847caba31ed43c255cf87124b4241ec6350d4e4b82152c22301b602bc15289971079573616592ad05f5572e3a6862cab930b341b152e18d124b8232dc65b06b6236aae3c44509121b82ae2c6b30dc1570e35a9316ab831d0c3b055bf916e227a306c60d088a56f643988b8a4c349841eb55bb8b2e1ea2adcc5a3096956de1628714ab6b1aa434384950d9956ce0f4869f04dd22ce45988ceab6305a4ad7c0f5036d56b692492d0ab570b2c09382f6ab5309dc13981dd048600caad3c7050ecd56963a28347254d568e96b8792ab43188491b559f82ca1512a51c69f294552d63bd94b4ab3b4b5c366559b8e361dfaaccc2e103a1565e09e95958226044438a55938026002c22980c507be1fee43487faab23137407e8122ab1f) (ReplayFast.packedGroup 6 0x5b3e20d8086ad1b0244b4656cd811a00dc070814700961f3c3ed8815132e05cc1b7966aad971d5c3ae92acad93106423683f6ad8f4c7444a8534ad8b4c74b61c823036109de0758276ad83107c1e7427788da0332136c26d0cd609dab5fc1332d7b12141f15265a4ca04baaabc5332aae2242afed5fd03615aee0ce8272824707ac09181eead73022c06156b787625ad620b83cead67107c2a256b181ba110c05856af811a02c24fec14713fa04c2b56c16901ce06da115c22b06a15aae04580d101895aa634b86e2865b565409d4327864e0cb438a53b78f724edab53c10702755a9618f83150e295a8e4ab8953010d5a8639482c70a115a7e00c8021010d5a7600b801f010d0bbe17782e70e29558e4cb9562ad375654b375699884203d425b42f185ce07ba174c12b05d20bc438a5697895a4deab4ac3b125660fdc35e862eaab30534aac409d813a027c33f56938a165a22b48c42102be142c2a2568f88ae0312afac2272be95a3622980c48fc300e43f0568b875a18841f040b38116110c059568982be539ab43c4210bc612fab42c6c10f615a0e2d294bea7fb16949fe5681876a0f52b3bc697271d11e6940857888e711cc23c867e84f709ec143867eaabb13bc09840b5816a5574a8f567181fe0b8408f566f82be142c09d5661809a102431087dd03ff20dc0ff565f806207bab2ec147020227f4097537982424de429856538a26044c09d5645821e4da2b20c47707ed49fe03f927e83ab084c0dc81d4aaab0514aaa563f83624ac40905601882e11dca2b55e18122030a87ad0f504fa0ccc107558b9bb616ec6ee5587874a0e9c74f553d874a0e6c75b4e3f81424b726a3c0d32a7126fe33b9600935f0d1caf949a580a626ba17ec2fd0d421bec3c287b30f7e1f0433b966d0f161c442ff86030aea0f546a389a504ea550471f819305da049ca1789bf1c824f8495cc05300aa550a720c28304fe54f24dfc9bf072a390495c551b8bfe180c1ea807100d6296c5168aaf15322a2c25f9622a7c71314af049bf872a26fc95cc3a51d6d38fe0d587110c021bec0cf82f729c61d7c1a7928326aa26bc95c92dd030238fa95cc17d1c7f0e5471f8ec1937e390658b8385160126fe1c389be9c7f59cc7088ed51baa3b1c7668e8b1c5a103c26e9586937f0e2457549af8e0619b433a870f00e2014402b806b097e120429285a72c824ae24d2c5ff0c060f546a386772cda1c3c38886fb049e065405d819d04ca50bc17d8e3f134a4b7407d81191c8208c43af88b502ba0d4409b85ab135e26fc75dcad5070e2ba24dfced30b6e3b324d7cbf3186a0e1c9f149a58bfe180c1ea8071134a26d44df89af133a597cb114e41acee05342ff860307aa014c96e80fb023e200c41683a51ce23b0cb05821f03b138fe13286772cda1c3c38886010c0a383c1188e3f00aa083c190965c9c1f598473882e31c1d38fe74382652cc2594433b966d049e4e5471f8e1f1c26382c7078e090c1201340dc875f03a659cc413882910621f6cac580e11c2a581470b4e3f8df61c4417d87030e1e3904b2f80710106021421092dd0ece04641a881370b560b8c73a8e3f1cf639fc2db963c9c8359840d582e31c7e39c407f875f2a35351e33b966d0e0619b433a870f0e2217fc30286fb04e609bc0ca80bb033a59bcb288e412be607bc9e087672c8e3a1c042808125ba597c2a280fb0232143c285963f08fa5514b25964505be19b433a847d2c8e06ac74f8ec31d7a3aec76086cb0b72351ab22c14d023e200cb22931d2c9f034c6fc4e418e221bec16c82f70ebe591cb398e872ce239047518e471d1a037c07f804d2c9d3a1e200965f2cb13906b3996512ce23a1c7258e411c86137402680df2ca53a1e07f83a71d0e3aa4026963d035e593a17ec6a10df61e2c33b82fd033609cc17e80f30d421bec3c587850f825a043888199250a0bdab40c6770336580613a954104e5212670381511cc10bf635086fb0f0a1ecc3df87c10cee59b43c585ff0c06093c3be83d51cb600f442487ef132e213417e8193033a38f413a82731b96550416c82ed024e0e0472b83551cb209f4729804d042e399c20796010fb60524711805305064f82b00c0d1050637aa874c7030df61d9a17ec8490fd620042ff860307aa19dc38886fb1c0e0bf40ca827504e6550416c82f70ebe3984b108151024921262ff860307aa396c33b87110c021bec12796011c0e0bf40ca827504e6372caa080b705b2538c17b8e5f25061d7cb0284b51ca6399c730962121d239742278151024a0eb431087fd10be0f8217ece070bfe180c1ea8e5b0e221bec71e819f01fe02ec17e8e5105f60b8c4248e570ebe399cb10968090930b8c33b86010c0a093c0a7821d023e200c402882d109259d41a08e5305fe43d410742fd84ca59bc72a8e53009a085417e95f30746395a17ece071c7a03fc2ff860307aa396c38886fb05b20bdc3af8e671cc25884207815105fa4ddcb07964f100e038c06a88971cbe37ac29984b508de161473256018cee59b41278193033a38f413a82731b96550404680b7024e02bc72f80d12b0212d46f580712c0102de22180dd016d5a063048c18acff0b7c0a7811eacfb051407e812eacf70a0c6fa56799146227ab3bc3a51c1d597608c92dca5ef19dc97b5659acb23b9c2058f06a72b59749ca8e80aceb)))) (q (q (ReplayFast.packedGroup 6 0x6c2c03c039007a1392c02c2b706d5600e2fd87390fc9600635586ce905f17ec417576b859e5daabffc4330b2a15aabfec249048a00cabfdc48d2e01501ea038610af5b1c7c34397ad26415fe627294f102365fde055819eafeb0f1c38f85f908521a1c45b88710cc24c843648444afe710e421b97150066077417a54cb8e52532abf8c75505d15fbea2884e4afdb0e7c86757eb89ba4402bf4c015101d20eeade94f08b2320ec2c846f589c2222437a57e78bf61abc33057e589961c52bf1c2d100655f863a78630afbb1aacbee57dfa80e1392beec48d0d995f6e45986cc905f1ce446e47d1905e1f42bafc2c92ebd5f6635d87470c5d5f5e084812aafab0544b63575f847e5d7abe9c0a72ace19fc1248188af0b5e140c457d1808600fc136523d8d860e4c91e443f887e1b42be7c6870d06347abe6c02f03115f2e58a836f159d52ee39794baaf930e9c1cc90e4af8f0e9c86d57c5874e45cabe1c42708955f0607780beaf7f064413a57bd83ba09d2bddc19105da09b2bdcc10f2dbd4c4e3559312a5d30e44b7b424d849a4ba41b457b78ad215ac389867d06d15ed6382856ea2b31c7c1e391592f5f1314bd757b38e86148abd8c8b710e24fcabd7c4290a9d5eb645986cea86b1f944585159ab7e1842187c4c50e3e17e41e3830ea0cf0ecc1ea430f8852419c8ac854f061e0c2ca1a56f3ade60da2bd5c7410c5d5ea60d480ef0c495e9e44f9246af4b078401957a397065e8614f8ad0af3f0ecc1e7579d8aee1e2abcdc7c12ef95e660b2812aaf2f015c1f98032af2b4a7c149829b2f2708b4bc057918c6a36f2a6ac6830c6a20f445994d4af1f0a4c14886c528294cb603f932caf1b0ad414b578b81ee0ad2bc4c3bb09a95e1e149932505354da695293690a514d3e02a934eaf0b00ac26a57838ee2131446d578181d20ad2bbfc24d25d20daabbec7bb17095dee8cb900b09ba460abbcc3892bdd510e9d184c70b16510c47d57778d361b9aa37c23f28dd5dd60ae813aaee75dcc1c3838518dd5dce65c8389188d5dc635f862ea81b166ca06576f8d720aacbb6c69b0dc55dae122820703915da634587190c1d4bae38982cb25d615babb3c5732ecb5d8448685690ad6134cbb1c43900655d8626884370acd5d7e0ee81c8aebb0b1ca17575b886e10e448680332eb3049c0d15757aeae1c4c2b357578ad6159c37e84d105ea077448657558d365d4e120826e871f5374339838eaea31eecba7c73f0f555d3612095c8ae9708f434d867eae4315cca425605830a0b341b44ef989623be2a76c6652c0952be3bd94aea49f1deca7646798ede493a053c679014d51d63429474aad30114ab4555782a2555a05ac2130169598610c966085d3058c174563f829a58faaa4c5ff2a9151f62c2947ca7cf1dec9f353eb80ae4faa477c42911dd18ae203862aad9b101cb90547f8e3651fab50c77b2d4154e6080953893fb04044fe559382025b3242ac147036118a642a86288cbb035cac9465b8cba196aaeac5532ba950962629424a8671c7ca1955ef8d5257ba9b5c05326d559c60a79670ad1b035cb46568f81ae5a3ab45c40f2d155a5620b9694aabb052caae40b381ae02cab3ac2132ce958560a387e8ab331a6cb0a5591829656422fec21d2b310ebe2fe83aeae7703bcb9d42f1845e0bc2b53c1592d4d5a462e59690ad331794b4c56838e925a0aa8fc2132a3d26fe33289beab0b058cac25575868e55d246fc6af11bd5d2634b95c4aa3b08b4a8e553181ae54c2a96c0e32a5954a60ae9528a9431a14a5044678e66119a461c1451185188e399862280bf012402f4a4f882e293aba3c41f07a152263979488a8af105ca2b466f8cce19ba94fc043253d493e2fd924f0f29029eab380a703110e3e1c795c8a8eb51d4af7571585965c529bcc15126f15d1615594c8ae131cfcb8457438b1a1532ba0c4bb0f355cfe3a78632a69708c49a5573d87a600ac05f573b845a099415a462b82960eb427783cd0c5614ca420c8db10820c42b9cc41908d20ff2b9bc6c52a895cd63a68630ae67012c0a587dea95b07aca5681ec83a7086430481b903a55cc63a0862cae5f0f7cb96c00f01895cae075846f28295ca63348482ae4f14ec29057258d8a1202ab4c4b32ad20f3ab91c69b0dc95c8627485b50a69127e068808b08ae16e4b479253093d5c7e331867304dd5c763a18528ae3703c405f5719814e029433f571781ea12fab8ac2c900655c4e07881a8ae23141c2d4570f88de5c3607584b6830f061c019570b8d2210a4222536b82b64daab84c7b9263551e63bd9478ae0f0b241659300ae0b50bc94a9703830205f496e5701884e1112b7fc6fd0e0a1d92b7ec41907f149965ad8b3d0b122d9a14cd52f02024992148c2990ce60a42b7dc5fb0d4e2312b7cc7250f0d5bde123836693471a744d156f5a5561cb4b79c66b0f155bc62b5856d099616bab77c1df03915bb696e924b07621c541698032add723cc45b8610add3594ca73856cadcf090c0544fcf9f9e4864229920cadcb05d4b71c8150ff95b8628c813aadbf057418e8138adbb0f3cb5b83b308f95b6e40388970a6d559e08b95668163022c05856d9810201f40db40b181a202c2131c2630cfd5b5e0dc81faadab00f4205931caa73024406981472a72551c2bf89fcada7113ca9756d1804200640b28421010d) (ReplayFast.packedGroup 6 0x1dd4c565421a8421e6ac30d8bb0b1a6182c64d5372f8210d424158c78d425342c62c23d0d720aac14958c38d720a52c60c67d052962fe2c093f6b17b161c24785bcb1771ac42c6879ab17301d409497a8b16f08f414a57718cd219c437142678e9a5dc212fc25f04ce19fac5ac2ed035118b6084979887db1d3435983ed0c591bd62fc83c70de962ce35486b1167162c61209444af4b056409e472f8e5e5e92324c4c50c9162b636294c4ab971afcae557b58e9a516aad6c02131594b162d184332f6a4b12325c48d24451926324864b0ca256b43bf58af833a09b2c56c06d025562ae11892a2a93317e4a4c9472b1530fbc1de545ba4d25adca2d5599845e5c7cacc58a7898a130c6b9545f884e517c22e58a5ab2a0502a3ac6a928e9604e219974aac4b1684c09435dac4a0d7299ed33d295623f432888dc8c931db446d88dd11f623c432458a38e5a52d2a55c7710f2623f4a5588fab1434a7c19a539191ba22742a444e389c64e442a4589f8cfa0a5ac4ec0c10535626e3a598998f561eb436085a8b12f19cc13946498c921dfabb1d7612ec6159ac4ac183087215bac49c69b04e562463568626b11f162c5a8588da5825302c45c6830cc162261ea8422b10f068c0d4809b0311621607380ccb1071bec2ff929f05e930366068c02b103070c38a57e3859e5f8ac3fc67d086e10e4b368032b0fb15d4ab74c0d9862123460658798d321ed43c157a5b07a5e92bdbc41d08f923de0c2857511ee5edc3d287870dfa1bfcc3c587b899616842b75879830a15d41b4867d0ad961de0c2925ab0eb010c02082fab0e715d492e58718b465a12aefc7492bbd19e63568678b0df50843cb586d8e9a52ba973d2e7248d5f7e1e38c2eab8f1a34bef94bc93671a341e384290d6a1a644d9857b248e227c43895c6b0d722849234c3398662fcc1bd8cd6b0d3409c91684dd23fd619e2c693b0a957237497694aab0cb1a2496758638b1651b2bfed3232ffa15b2afdd5fb16a156b6ad688eab0bb6174586586189764e92c2fd78311f530ce1b8836d18652e365c68c3306f22f325c6c37b06fa2e32c2ec38716e1616e5b88b5d0b1a2cca96fc6b925bd5d2e35c974ab0b31bf429458578a46148426683f8b0ab1ddc36192deb0a70614a4e52c58b464b12c28c5670e0a1ec2c27c18524894c5e2d09316affb134426997fd0cfd613620e83d6b0971a44688580b81fa0514c05584982d206dac23c391220961161628129068a0bdac21c6bb0c59531635082fd2989610620f83d68c371cac34e861ab07f122c2bf8899248d60f602280430c3560e62ff9838af4b5e9430a583b872253f2c1cd479058e52bc30a818103c24f92c1bc57f276160d646886d0a8671314a195833874a439211dc7c5047560c60358032b05f06fc138582d82c604aac15c185297160a60c281a4b04f04dc2678118b04b1d449f352eba5d6608e33a871484771eec11d8b82b0431d0c39482c727ce5292975c2c925d55e6eb8a8714905f1c6c3b684c3105d08eebcd83710475607e29d87431b1908ee11d87bb162d60761049770b01b1d1439483470ecd5e8ebf69172982700fc02081a0847708ec2e3979b0f765e8c60981853019569e37e95a6b01b0df4a4f980d275a263c9224c13af46304c11d857b2f361a143dd871b1a1e1dfc475930f298205b4123980da94a527abd1cc13047617542e387bb2f4609040c288d92af60694a178439086e00fc16a8a2d00655e8e609823b0af61eec687979b0e361a143bf88eb261e53040b6975d06f6302a609c23b0af65e6c34287bb0e361dfc47988eb11464c3c9238c1316ce1654bd193131679304e11d857b2f361c6c342877f11d64c3c92385d50b8e5e6c3dd8c13030a5d74a1781a305aa0104095806d2e41304e38d86850efe23cc45b8c1284771eec11d8b16ac730f1cb8053f386fa2f2211dd80d27e608ec3dd8d0ea7e708ec9f9979b0f76527c12382c706d206145b3549f86f60df45c953f384765e6c38d86850efe23cc45b87bb301a304e6098ce186f630b2609c2410e520b1c955885b2eba367c9908635297a36840e587410d7e18bc17a927304fa5eea11dc7bb162e53ac11d4be9ac723b32452c2cd071a51ea3f7c40d2d8d0a865e9863517ad08ee11d87bb165508eebcd871b0d0a1dfc475930f2f5e05b447988b70f760dec1be823b0fde123415098208fdf228c43886850da25c2c35583c7303d0a86bcd87bb06fa0dec214871b0d0a1dfc4798871116e122424682a1195a2e7cc0e86c5047a4fcc31a83c70cd23384a78861109061d0431780ab039609fc13642a18e361a143bf88eb261e5ebc0b6824706d20b1c574423b86fa0dec38d86850efe23ac98797af02da10a426288f3114621c445b876d05420a8cc11970b08920f1c1e29669011a60743f587ef114a08ec32186cd0d56304a11dc8eb11e25bec119823b06d206f4163949f17d1608e365848d30434c84c0fcc13303b2fec5cf885b19bd304eabd9477058e0b544e48b93139a304c61d93010d8a4b2abfcc3c72ff1606e37f87070ecd18ce02a80570c6560662148448b02f0614bae57edafda45f2c0ac1bf0669604e3a495d8b0231b0c3d846178d3e185ac07c573030a05e2c06c573030a5eda5e8cbd103610e761ce83a921c9602ea84812eb01303fc08f55fd81fe0534afe52b1a562)) (q (ReplayFast.packedGroup 6 0x3640a69372b35f0dbc1b88bd905fa36fa71fc10f1c7d66b6287847cb3571f1ccd4c23b2c1d669e11d87c6b34b108425e59a38a7653bacd0c66b0ce61b8aa5ac72930ea52d29a6c4212699667e34292f0b33b1ccccb3599ba21a48b42dd92229ad7306c6b58bbd1ade53546b359998eba1422b94c6632e51665e34f9560a4c75f8c93155bb8e7e1eecadd5995a43e3f54229920eb3273f3422d9208b323489c90a84531fb55c7602b805309965c72cc7c74909966572cbec43332f966369938b10b3174bb43e993f70dde500a3a3c07100da151235dc6bb0e8e18cac3dc6b70cd2119437056858836108423e43f7805e0fda9cdc73707124e6a98acb13262a5a14c07987ab2bb014c02b8528b0f72e0c5b6858730ee2ce2b42d31517065a145ab858516d95a1698a8b13030a2e0cb428b570b1e2ce29b4c70726d14c56589839126295a162b997fea62b2c4c98a818530f54c56b42995d0af64c545b6595d8b062d5ab42cb390af65a14219870532b9662627484ef2115529e08394a6ad9f015cb675987830a495237ac71f0de961eec3d86712bbd66162459222b13b07d4c4e598382ba539ab96c0690fbe21a43fb972d07c16346c688068b3030ae4391833b108165fe25385ecb2fb1b04243588b88320fea964c73925915e6e39487790cea10e4bcd58238ef2608c2b752eb8e521de426585a10e924bacc3d57d58e661e6ab9fc7050ac21ea2105c20b2e7d1cbe26884d30cd21cbaa31c4c528c519362fc988a889b0374bea4447889a1934223597b8d2260629c0d81f270253e2af7c38b2bdd4b2635792c8b2f3131c2c5873524ad5d0e2159742b2ef026c01955138d16544abf2c7792fc9624645d9890b2eb1ca4021804105f149ce39495ab024e54fc939536d9a664db2397c4390e5d473e2dc91cea6371ef498d405b90021f3402d811ea6b301349ac538d8f7a4e32b12c4332c495d1634d9744b2e71a2caf1596bb2d64c82cb8c8f1303d65be1b88cb8a67f15cc99f596d8ae647faa3fc59b04761ea2a2cc3c7303e5164a3f4ca38b0e328acb5d381303d2cfe5a0858b167d65a635b847cb2cf60dcba0c4bb2e8165963cb9963870653f2cb0c16d2971657e1f7847caaa30804aa8951e98f355cc63c550d871222b232fc52d2a19094e32f8252a49b493445094e0b2bb06142b7595ba8e623c444288f310e213141e394872e1616d427059478f7a651ab12c3ef077a6104b1259578986655acacc4c5078e1392a84c0fd028a5422cabc52d09c1655621484c50d1a0f1c3b785f93282491ca19889f113a22dc4388661110a4c8422584450d5a139410f841301ba0544322483b878e20eca7c52d98d060f1c96c981ea7131a0c1e38429248e12549c4533d8e6e4cf2c31c73530c5654e3548798abc71314af15951891e566c476926aa5b34b64bfd588db11a566a366c6350d99653e262857f2bc55fe626297f8b29b05b4960594b8d0a566a960d7af2582607aca4c04f009a62429d4d3a90ff9651e35a95baa7df16549f757418d6216343c948c18b165d04460592b885664aaca2c2c111b55876393961c84a7094c22559438916109ca29561d8d6a1cfc9ec4645ac3a1912ca0d2472b7e53e2c9fc6c108f964f623e993b88360feac9cc4330b46159aa00c7430ecd1bb634886f30dda50049fb5937a5aa53843cb88a10de662fac9ac8a9114e4bb492498bf0de61e5a9ecc6972d524f6430986e126734ce43b153678d364d9ac99c0f3056964c6087992f81420622c96c45320f564ae3589442b2531aa4a2154058d321efc3929404b24f0a7c98959258916160c93558f78916160c22785b30a5a48ac90f927f31ed648e2c299218e6a2322216c42d085e640ac8fc48f0d0a16f4476877eb0231cfcc08591d8b124fe2c8dc58b27f164663e293d8b22f0ae439188dab22b1cdcc89c58125cd573e39b95ceb22316ac23e590f8e7e1ec29acc21326b155f640688352af9643609f81390e865652c85d19d201a13748c259098a1a11fac83c0ef0569641699083c71075613ec758575309d640e00a881b02e564062f981990bd53e6e06b8f9aa903091ca4053a5898e16249d258ff881a1044b855373a6e659aac7ec0fd0fc156ce11e82ab2b6563ee2148660ab330ac4acc58838e22620a96fc77b25bd52f638f94bc8dd71604375465d880a1972bf4c6972fd153e638f94f8b1231cccc48581f8e36500abe7c593303d53163ba94c4a6431c7c99042f18d0a5f3a0e1c1c305e163ae2ba818506d21bfcc7588d8addb015cb7658f98d1a5c02c7bc421096d63d63318784b0871a843c447ad8e8e610a28bc7a90a2e1eb2c74c08331d163ce2bb872ca8a3514422558f1898a130c6bd583d8d3a60f2b80c3c72e0163be47988712e0163b603d84b6ae03122cb8058eb8cd21e2ac74c07b09711b3635386ccaa8f0244aa358e78eee1d2438a8529254a057caca8138b1cb0efca0c55c38f7a570ac71c1452a0d570e2cd95c2aa0f03f4a8353138d0e4c4ac70c2ab0529637e2bb8788b1bb0aacb9158db8d6e1202c6cc48f0da1635e24a86870da1635635486ccb1a715ec2e057e98d661b920fcc1f92fd152ce35b94b2a6fb052c9be47d180761f440ea58d190d20f82396c72d0f0d4cf616087730b02131499e58cf8d1e30dac66c48f092a33b2c65c49517f962ee2c39266b15b) (q (ReplayFast.packedGroup 6 0x545c70f84dd18355886118978a99c758847034aab955e2aacaa199af19c5678e7918ee90c123a0a762c5ff1e463ba47628e82ac2758cc7334a0b8cee19941be83712c26282cce699d704e9584e33b87110cca0da40c89612b3a7674c75459bb9b7266ec61f55438cee1c44aa1432b82ba5a7cb6f427184e20cac37d87bf0cca1e12cf0cbaf06de3272cefcbd333bb0dbc66f59cf8bfe1814ce0562384ba375aa61ce791b9a110c73a4a438cda19943728a431d594ebe12b8e54948717fc302807d01e207b4b114645932e530a138d9cf14860d1c62089af0c8a545cce78a43068e310455a8271275e19dc388836906da3392cedc37b06e22feacecc19d1e31675e01f86770e224ebc1b499cd0176049c96e59d58cda199437259d1a4ea34aace7c271007e290c1bd837106fa0d1cb82c66d0cea1c443328bfb139a5c145c959cd86e20df45cf53519bc63a0412e8bdb06e22e7a138d4eb14860d1c9a8832b148653ac4d786770cca09c45218347170e2f6a9a8c24f06fa4d42ce1c0f50dcd60c66e58e5504b23942b30c6050c0601ccc18561384ea263c4c59702ac1b02ec13a535197b64d4462055b1970e561e5ed836f19c9290e52186fb0e220bd43229612a93f05a43b2535186e63392792c66d0cca1b8c2f486e49487290c02192b906561c0c33686650df61d8c37287c5339a5502521d0e914862a1e2f295b094870cac3228e670e061bec3b186df2c19191619587030df6527c3b387630f8a191436f8a432b62670a521c7030df60cac3b186df2b0d28a602186770cca09cc0f180f1010d1916792832b0e061beca4f87630f8a1d9c95c866d0cca1b94199815f2cc2143c51497470c8928a62ff8605008608b49a881ec8c8b19b4332832b0dca4ae436386750e22191411482ab055e671c043972532ea2724543898b1486073c514848b1cf11916b05965905fe4cec322450f8c02180c28783faacc31c0ca4f86fb0ece19b4332832b0dca0ccc0af8f250ec61f145c286c705fe01fc200853d083e106cce7827d036e5984322960aacc30ccc38886fb2a825a9c17b4645844a596cb1981531cda0134b308e791cee03843108644acc318240dc8edf1dba0384b304e6d9cda182474659cfa8e623cc45d866d0cca0cac37287030cea1c44300833103ea0aacce3972506fa2f5c5da92c91785527ea4f8347135e2e1433b866506fa0dec1378b92952f17fc54c8a970cda19d4388866506e25c1466f549f868e0cac5c282ab293d550eb81836886671c0c388833304fa550ab19d6331ca16736c0683470df61c442ff860505ea673411682ab03d9673638886fb05ee6714b5695ab032e062c9f04271855609c2bc8d7911b75588e74082591bc530f62ff86011879584e7618e8105ba2ba2991c6050c064c8a61ecc3b0c6a30f26a5c6a70d56352aa24c6650df651226b5cbbd078e2eba195c32b068e35ac38186fb2c26588c3b087c104765e866b8837b1835588e3af99cd1e45584e1a487030cda19d438887090bfe180437d8a97153236d46b3823b27ba150429d937b27d6362477b83dd1a8a12b406484809b5b0aec3f24d6b8656673c1a387c705fa2e0c2ff86011ad636ac6d68c3529aa2f3a6b5c32b339e26bc1a38b832c2601fc3e382fd1ad603dc07899d115a135ae17e85ff0c02180c1e98d6b2c465e845d756238bfe588c5bc57a18bfe18046918d2129aa302ab09cb830656673c3e382fd06920ad4bd096131d59674e70684dd1d45674614f8e6f04ba3742ce7c32b170617fc791834727ba673461d99cf06f20a82ce7c5ff339a0d1c61d82fd06f636eace6c9af1d061824ba38ee8b39712545e7432b8e061bec3b18b83337a1c0c37d87670f82584c1955323921a4c8ab09c5ff0c022de431a8b7e9e4b17fc5bc42a18bfe18041504ec58c122de21e8c18f06d10cae7628ec31d02672cb098e6702d24cec7008ead01aa012410e866d0cee0a5c14a832b036e38ec03f80f501da05241e88f071bc63b9cb2c82591e49584e7618ec51d02087417f87030e22054cb06839f1daa09f419a8e99037207ec418884506820b6495d9612b397671cb56960d1ccd67262be8d9eb37f1b2c75859bd8e0619b433a870f0e221c2430086fb0ec61d9ccde87c70a8217642f185cd27d6159c23e99bf33523c7acdfc23b337d5eb631a97acb37f356c69585891abd3b1638187110bfe181476281ef256a07c4042833505fa672408781370e061c4437d87090c024fac33686750e1e1d8c3b387c70bb2178c2e6856d337d672630285ff1d8a07c417e87030e224ad419a81ef010204eccdec7030df666e63b187670a761f1a762c04325721c442ff86050df60bdc762822d2a3a07b417e99b902b2041cce393e10552021c38186fb03165a9ccde87c70a721d9acdcc7030cee1c4433286010c0a66e2ce3c7030e220a0c13f83309d8b1c4437d82f70cee17fc33286051d8a07b4139819733893b1638886fb05ee56acc2280430e060214037807d044e0cd476299c5ab0e670e72b83a31ca93b1696e86010c06062c0cb93e1036e04ec06583f91d8a1c0c38785d50bce147a762cec507463ac2ce0c22d03d958eeb1d8f18b37f11f49328f16b37b3b141d28e68b377073c5ec59b9a1ea550acdbc7030df61d8acdac23b1add66ce73e86091dc566c62ff860307a94dce72d8dd71c8e) (ReplayFast.packedGroup 6 0x7ec71782ff060a323c0ad8ec7020e043c99d8e131c8e16cc09f84e72ce2201c44b85351dc20a0c2f28df501ae3b7a413c827187a39d46378df501ae3b7c6438c8a991f0bfc184948d1c5d322e6298e5b019e3ba42f486df247606da643c24f05ba547a637c283072e3b1a629c39f01a659ec7634c3d987a0e8c7514c3d86721c442ff86050df65474aa08dd705ee0e9406e8e5b1dd23b7c0b085e926752f560a6811e93cf28a476c8eb913cb0ea475149c9842e0c240fd498b8cca1becbce495381a6037c6f848cb8cee1994b0642a18d521ab45ea42719c52041c706408193ca0a8413886010c0a232c1078ed900fa020461e8e2d0f8a06dcce248cb93160e0c33686770536314c46589c905421c444f3895315d20dac19d8e3f1c560c347444c538cda19dc9a748cb93ca262c1c182710cda19dc30088cb25060a4cce782ab1c59232e15087110df60be44e4898b070609c433686771196015476c829715620dac4f348cb85421c4437d82f91392262c1c1866d0cee0a4c14d80511562232c4f3c385162d279617e89e51392262c1c182a10cee1c442ff860506c6337c5cf89e703e239c45fd49e78cda19dc38886fb31060bd4ce7829293cb262c1c289c984e22c024c5c2711392262c37d85ff190e0a8438187652e8e3ba463083c718dd262e13886011392322c2ff8c87131618d464687bf04e227244f289e72a8609c44e48c8f06e2314a4c5c27113923bdc64782fd05423b0c13889c913ce1c4437d898b0746382417a4ef784e227244f289e706e2550c6294ed98c021814114820e9c5b0a84cde46478546191a61ec2a1336d2ac602086050c0602840848032939b06749f049c9854217fc71689c9004201b49e089cd0256383a4e4ce2d13172ac417e898b13922e4c1b7954317f5262e1bc836d1316550c5cf4ab1987a2ac4620836d2a86339261ec37b18793b167138e3b0c4238c2716c2710c021bec150871105ea4a0c33686770bfe1814716806f00a207b414a82fd055666f2716c2a10e221bec17b99750cee199476283691c5a1df41b899cd33ae5d1413995ab27c232e414199a71db138b638886771d8a0da413886010df60a8417a92830cda38b467282fd339e27ea716cec505421c4437d82f705ea19941b78e2d05fa1e2cce78199338938b6150871132ea1becad592dd04e2180417a928305ee19dc3328bdb01764f841398283294e3adc74583091c593b16150871132ea1bec17b810925ba09c430082f525060284138866d0cee5c0c74dc395053539c619d81cf1ce13826ce78eac9ad7020c042835099ff397472986211ccd290e5218f22854366c41504bd38d161c64b759472952f103c20a8ee094b339d40ea8e8c9453180430295f894170fe476e46e39dba182473b42a18e061bec3718761152e593467f8a9705421efc52c86e3145219dc3328bd31ad61b7c1378a0b1d36382412d825d1cdd3a6e33b87110bfe06441b4819d3366677a6b5c5ff1ad638240ce81973366398cb138daa9c1319dc2ff866504ea3734505860906fa36ea6b5c6770cca02ac13a8a0b04ba530c1be8d2899ff2a5c15087bf0cee199473a8bd319fe09d46eb825d141533fe0ce8ee297a7058c02082710cee19940958351004208c4aa1826f2b612a5e15087bf0dc628a438885ff0df62a5c17d97a117a62aac73a8e1305c6310461ec9c906fa0dc4b824aab8c122aaa5e9cdbb06f630ea555ce7b09ba382254bc2a10bfe181411781ed05562a5a552cdd71bba13746e24a978cda199415086e50c0a17fc11781ed0cee09cc07880ab0f7e2a5caf9834f008629645528aab1ac92a9630285ff045e07b433b866d0cca0a84372827301e21b8c52c8aa4955735c452d8cff0d1651cc04388f3095221c4ce84aa5b3a60e9c9428ce2952f17fc54b8dba94b30a843e293dd0dc71d7c0b58a29054209c4381866d0cca180430286030df61b843718785287e08c407b820f2d3e5a749d980332d9e2a94521ce9b0c423bda514cf230ebe290c1388a2901060d4403c807115563c4c77382a114b24bdc1768bd294b309c45218a2901060d4455587110bfe18140f68e81251e282c12e99d91bc5282e5058bda94870a8403e82311d5a0e9c7338f25250928a67738f1305422aac521860104e218141078a590cee1994b368a2902c62f4e70f84dd1ae2550ccb74a2994520d4252cc66d0cee0144c704a298cca19dcb36866d010e0accb918a2904dd290e55582711486058c1a880410c0a17fc0f68a59010e282c55a4a59808201acaa181272cc202e49a84a438c0a17fc0f68e811e263b9c1508e1f09ba359c52d8a59177a073c60d834f010e0abc5214aab9e461efc150c6050bfe0a8411781ed05fa57cc16c82ed15563b9c70f8f230f8e1d7c2d98f13081a054426e96db02492aae30285ff054208bc0f682fd008618045558bd306e22a5c31a8aa52a862c425e9c5ff0c025e42555c2a10c0a17fc11781ed05fa2aacb078db9078e349a555d9ab1dd10a8633286fb1d8a2aac5e9960f33521f1c17e878b0542546c61e819d1ad6588c73a4c3d8e221bec17d8379187935ae2ff80412a8667841e399de97a73b142ff86650df63a0477399e505fa1e2c3af8f13335e06746f1825d1ad62f4acf2cee71d8a19dc38886650ebe3c6478999af033a064c13a836926a166be38886fb05f6))))) (q (q (q (ReplayFast.packedGroup 6 0x37d29a8c39f1d8f0a0c7634e0980ce396c7048e4701fe031c75c814f1ce2047c3fe87f30657034caf04067818e3ae407a935100ce3a3476c833302b60cac0db53519d46031c1d18eb8a5ef023406d80ae9ce3031c16f8eb89c13382497b8e5a9c13031c645ceb9073e0ea47638ea304fa019c7464637844a3b9a063c0c70c6e396c1d38ea2904f022c0574637a5ee209a195c5e91dd1031e413832b0ffe17fc30280c71bae00fc04d951d1cea0b8c0c68e5b029a047c07d80fd25ba014c71740c7818e0cac4cb936b0c6e37d40458e09015d18de9b59351018e3b9c413832b0ffe014473880a11cea087c9d98e5b029a047c07d80fd25ba38bc03a8c8b027209fc17f86371d194ece38186fb02ce4cec2f293738bd21d829b5d351018e03dc413832b0ffe1c0c387806101b2034408f8e5b1bea03ec07e81672e560284717933b019a04ec2f2846d0a3d3826127936a904f4d449b98e5b0656265c72388271bae3824751816701fe031c3ff811f02a23b842f2933a9c13036c7049668a6e7391c4138dd7018e0cac4cb966b049e3824751936b846203dc15a86df1dd1209e72393b3104e3a8c9b580ff06561ffc9b9536b82ce031c078803f065620a40a881451dc238bc210929326d63a341178e7504ae59d2413c0c7007e03fc19587ff0462209c08f8151028a3b84717842126d5209e30285ff2a3a209a9d9ce4701fe0cac3ff8e5b029a4dce08f935185b257cc413c2e31ce9031e4138ea3018e0e9c72d40c7904e3a8c1958829018e3a34647899726a2375c0cd8ee2a6a33824b348e4725ef063c7714e098bfe181412782592a7e39d2413c32b1052031c7468c8f132e209c6fa92f71bae022c057824f339e382473a52f78c0a17fca8e8e75104e08c40638e8d065620a43ff811b0cda19dc38886fb05f60b8cb3a824f2f82026c72380ff023e051471788b505352f5607f8bd4904f0cac41480c71d1a323c73888269e4b0b8c08f4e7180a208c419589970bfe181402195f303da547416c824f1bae558cb3481451c8e38fc7174827865620a40638e8d1cea209c6eb8e0984ba59d2413c8272a6d323e76f85ff0c0a038c06b80dd1d4637d46eb951d2a6e39d4413c24f2ce9031eb2c8edf018e038c06b8ea304fe37d2063c82714520c847178145018e0bfc01c931d101e59f2413c5ff0c0a209c40787f9191e3a8c13f8df52d72375ca8e8e75043e3b9a647ca2906360e64763432b90160cac413c82714510cae405811b00723a340268e09065638bc0a28e71191e1f6c7928edf01ba4d446eb4f25865638bc07e8f251016108420c92f71dc14d4638885ff0c0a038c0708ea31cb608c4a8e8167251d3c961958e2f101603f438187110e12180437d8f251dc258ac9f592f7aaba3b72792c32b1c5e202c0b588c309ce2a5c7728f138b961512647ce2f0c02180c2008ee708123b741fd883389ce230a195cf251d8e323c751832b1bae4bdcb3d432b8fea3c947638c8f1d460cac200823102ba38241a88e8d009a20cc01c85ff0c0a547473a81b9042607f477386211dba106c20c8ee11dbe054478987daa5ef1fd4505c0d12d710cae50582310655282e300860300fe03a407b80ef1bea3b7c6eb96ab089e114c5054c8f82ba3824746804d007219b433b86010c060a7410a8295027e04e401392f7191e01fc06480e701d60fe472d8edf1dba0534b1b4c8f9c12057433b866d053a0a5409f8139004e4bdc7468215009a00e49a88e5b029a323c3ed535182ba382433b866d053a0a5409c8027019a04fc97b8e8d042a013401c8703036e16649a88ee12682054423687db08223b7a9a8c5990cda19d42f299aca5ef1c0c06780e301be033476f8e5b08de11b40db85e526813c961c1866d0cee0a4c1c1815d1c123a3402680390e0619b433b82311e4a02043d587b1191e3b9c1a8875f04321ee4ba88ee102a21f6c0678f13056a3b7c127829b2e56587c99d93729e4b3ba4118838302ba3824746804d106600e43008c8f1dce0d443af82191dc205443ed80cf1e263b7c36f96211e4a51c476e862104020e2c5884f2588325a7c09c4f138e2217fc30286fb01c2037472d8dd72a3a4a22704ce091d193bde06e87da9c133824738c2191dcd382617f8833135e5b5c73a4a9789ce180430184ed09ea3b84c9d8edc904f0c8417f967d1c5d050e02682190fb5031e026804b1d1a0c8471740679dd2019c0a1815302ae396c77085e72675019e41380c700ce085c02685ff0c0a18dcce7951d049e375c01b87db0f9e265c41881fb108b00340574637809a39d4b2d81b92855031e31b82ff0612529c7174067842e3ba46478e2f0612323c717806700ca10047739659152e102407b86df0bc63b7425e844f08da37d4063957d0fed18de31b8e5b0672321c42283091c5e384c73a81b90df6053cb288217009a1c0c4138c8f0f9e20c40fe8ee70c423b747048e2d88361d9a704c6010c060fec28784e70a323b8477285b72d8d323e7738c8b88022a5c2048a598a1e3b7231bc339190e21147098e7505c206e40a79651042e07d40268c8f01f6047c3fe8803106220b40fe8a59104e4c7431b8ee6990f1c4437d82f72a812116709814f042e39d40dc82e103f620c4422834098a703f49f64c3d9006596498e4827842e01940308c3d1cea06e41d18ea318a6209c72d88311392) (ReplayFast.packedGroup 6 0x5de2ee93dc813311b404b405980b2065402889e7007e026496e80fb02ee3b8471b41fd85c6541a0bbc27101324c9209ac067077e1b8c3108e6c80b3026413880592649025e30086032df901660fe8051007e026496e80fb04e209fc30285ff2a3a0164030806500c6019c01e87030cda17dc227846f08da39fc09a8ef51c763a647278e811b820eb44f282830372387c3d88ed501021e3c3c88201023e1ff4401885f102a1f2441683df012e025494381d509e2162c330860b02ee0d6441c42019c3e18142ff951d2a2904d630282710bfe547404c8051007e4b740fe844f08de11b473f87110df61c0c387982304fe018c03383bf0cda19dc3008e8b05061ec41b58081026a39b430486e32d1639cc3108867162220dc1c58200826b11b42378051007e026496e87030e1e17fc5af858b16a6147c09a934d054e54da745c70f0e2204640ce8e369cff09c413f80670bfe180474b8e7f1de63c7c304862116e5254e4a9813090230eb41ef41fd84e20264028803f25ba1c3c388812d02320a0c0fe80fb04e209fc0288061019e58c409784e7139a204418683091d923adcaae823102c64d34766481181f63a2c74783072aba3a2474982312da107f6138828300a209fc30285ff2a3a018c40888371de207f41cd8e8a83fb18142ff951d007e018c067830d061239cc75b81b90462058c0fe80871daa10643108ec89de320dc1cd8e732dae3a2a770c12d00c20194033844f08de11b46eb8ef102620eb44a9c80f10ca0f7a138c0df01c21c3c38889531dc23a9c0288099007e4b74138812d1d5606540ce811884e34dac1388eab1d6217745a142719c52279c38886fb0e061c3cb0f982300a200fc04c92dd04e2046c03383bf33a63aac2eb9350a6d738a4b0f89e70e221bec381870f304616cc7559351aa6e0bf42bc4f25880a4c72776c40926393ba61d28ebc9dcf17fc30296472a3a4e5276ecedd145258ba772c0ff0fc13b8e36382b49aaf1c0c2ff86010df635546a98d510c6a1d843e28d5693cb014c4f24ee181be03646e84edf82aa051c71a432f89de0cba76ec04f009a3a3a763c0e12c9d3ae618682831cb13a8e72c8e5104fe394c07d8e071c460c34ac487fd1e493a362e798489ceb113c2c3985a9ce319dc14b4e5b828a63f2723c15b036d28a61908a289c73130c2724067b362019a718cf23337e3c2a709c5d51e15375e78b8ef109ea38da696cd2d26dd18de31b8f0508a63bca647ce39191e13a42768e30991f3bbc27a8e349917056ca7349e780a6043c704463788ae116c77641d1aa9602ba063c1311026225c29a40679dc6031c0338e130332396c0e881551dc2176477441d180ce384c0cc8e5b033a375c0c98e4703a259ac4cb881f01b2031c2d981b0818f019c70980c71916323c77089e702b2041c28c8edd009e101c7718193033206747238e5b1bae055401b80d903a259ac09c87eb0fbe18dc75c964d06424e52717c0d913f938b6381870f1beb014c02b8524991f322c063850b13cd322e0338e132d4e279e7178ee300ce384c0c981991c8e279c72d4c6f80a252a24f3c1470202019c709819d1bae02340e8966b0fd61f9c406882b102a04bc0b982ff06da0e944f38eb91d1a5934a8f8e74987b10842a24ab187fe108a54bc6df2b01279608392dc85ef041cb3740c79dc6019c70980c70332396c774875f1915031e0638ee500ce384c77085b713c9031e0338e13018e3b840c98199033a391c72d8dd702aa0bda52cc0511561273630086033115031e06380671c261c0c387842102ca1514cae89e500ce384c0ce8dd702ca10842a284e70326391c02087110df603644fe8e2f020e4aec9f0934d069a3ae417a8153045a1fa412d8ea2818f3b9476f8a59187a396c07080c71c8e27347178a9713f9273661e8e5b139a0e9c1cd8ec71d4527360338e13020e010402980c7139930f603381991c25296676f8ee500ce384c2dc89e58332396a2fec9972cd10bde3f481d1849e097412d8e75339e3a8a063c0670326384a033c067018e3ae408d8221043a3a8c6438e7480cf019c76f80c71d72053c0e88e2f01fa39c408f880305ee20b40718c8f1d463a341998ed885ef012c0638eb9029e00e461e41d180ce3b7c0638eb9029e00e402989e50bfa200c52c8c6f1bea01243ed882905ee39d41709671023e391c07d801103a2588c704c6050c0600fccbb42f780ce3b7c52c89e5018e31bc6fa811b0e221bec17b80c70236321c75180491d72053c01c85ff0c0a07c4773824f2c9131be2fe880300a6031c75c814f18de39d40218e3f1c8e03fc16f811e98df17f44018c6f1d46019c76f8a5913ca014c0638eb9029e00e41709671023e391c00280111c7e1f6c01f88291bae09640e84c6f80a6031c75c814f0236321c73a82e12ce2047c72380fb1c7e01d4ce3813894b3031c75c80e301ae3a8c6378df48bfb019c76f882d0bfa038c06b8c8f1d4637d413f8e8c8bfb019c76f89e5018e3ae40a780390e061bec98e804f1dba38b401c80671dbe27940638eb9029e4c740248df5009e3b740038003105a1fb443f811b0c02180c1fc850f089e11dc7708ee50b6a128c7718a590bfa02bc73a8dd7190e066cce24a59809237d40268e8d053e09fc75149e5880210442028a591dc1019e0638eb900ce396c4f280671cb6031c75c93511c12)) (q (ReplayFast.packedGroup 6 0x18143018c6e812f019403384dd2aad004602c806100ce0efc33b866503a6036c100827106b227340088ea51caa38a475484ef1d56066470699d304e603f41e480ad176d004604b81d301a20164067850f00220bfc76c92851c4637ac75c8e528023143c04b81d301a20164067801104fe4a146f540118a1e09c41008359139a025c02c806100ca018c06780670a624a147308e5319fe39741d684ef07c65afc433801103fd14c6287809700b2033c9428e228a1f080487443598e061c3c1ac852489e33a641848ec284e3080404b81d301b6034406e8059019e019c38886fb1cbe38cc6fc8ea71dfa09fc74892851d7a0ccc18481b702c2385c64382f909ba39e41708be0840308040e980dd00b2397c0b4809704e10806067809730920802242c067077e1824736960b06123892100c421012e074c06d80d100b2033c6f58e55040211bc25e86df1cd1080604c805904fe33fc7338e5d00a2388c21080cf00ce0efc381870f0bfe1804732852909ea36145319633269608b464381652699025e0e98059012e08042f285d71cc5080606e80591cbe179c785409783a6037402c87030e1e080429285230b32025c7098e5e8403074c02c8201090a143c2788e230bbe38da287ce610bbe3c3a278c5b301b6034402c806100ca019c2ff860109e237ac72a8e5d04fe0eb42778cff07c634046c2885f078e223c29844f18bd2177c78d4485840216cc0e980d101ba016433686751cbe38cc6fc8efd1e021724782847d00ca033c27894151c9108062d981d301a2037403280670c02180c4e683ff1c6637e477e8f0708ee3c1427684f11c92296470b84dd1aad074e02c8dcb040237640e9850f1bb6035c2428dc28a1f17941ef448583a612142d980591b96019428785e71bc9143e03383bf1bc2371c381870f1bba148c2768de309e2372452c8aa51aad13c627680670bfe04049be8b53078e2c72242c0590bee372a1efc9cd06b31064b1541d380b2372c0e982011bb2180430183591bc20f7c4e6848507fd0f7e03383bf040237641ac8de12c362a946e283df1b8d121623b8ddb01ae370a1efc4e701fa0184aa94359840237646e380591b96019406787030e1e15ec1ac98490a450d666e280fd00ce0efc38187110e12180437d93eb08362a946ee84ed2aad08066e380670e061c3c1ec83ad0402371407e83df0af613d4294848509e2143c6e1845b06b1143e27a8067075a033ca0a844f06b113c627a857b00ce0eb4381870f0e221becc11835916a215fc5a7448589ea371407e8067075a01646e583bf06b211446ed85e5154a55521efc20100b2372c6f083df1b8612146ed80e31ba209fc6e7850f09e217de2e48dde8a1f37146e38067077e1c4437d816702d2321c6e98333154a373417c82e12cc513c602c82711b9512166f080591b960f7c6e1820100ca11bc6e38dc501fa019c1df9699154a3774277955687bf378402c8dcb019e035c6ed85d3036e1c0c37d8167079b05a43b34271819e06da100c0591b96074e0cc8dde80b3019403380d901a609c402c96571b8609fc6f18dcf013237641d686210402371c1ef8dc90202074c1e683e3090a58c21e6c0991bb2139c27a84ef1bc237742e584212b3d074e02c80d90402371c032965701a6370c138827f1b9e378c04c8dd90c42074c03383ad00a2033c38886010df637141e684ef1bba10849a58c871ba60be41998dcd05c20c245f243df80ce02646ec83ad14b25cac6e28de109ea0f36b5e88c28403036402c82712cae378c0698dc304fe373c04c8dd90c42074c0288e3f0401074e03385ff0c02010c0e98a8c8403016406c827101a6370c13f8dcf2cae378c04c8dd90c4219dc38886011b920da45888355050637520e9c6091b990166070805904e23b1c141839b1d95016630282710bfe547406980670e061bec02c8e011bda182410083cd03a60f7c514876687bf37ec6fb87030e1e17fc1ef8de883a7034c02c83cd040237dc03382711c0218142ff951d1bda182403280630e061bec6f7862121d2190c3b088bd0dbe20a4b10824f03a50f360698059040237dc03382711c0218142ff951d1bda182401f80cf0c0210841e68de906d637bc3108a8f26960ccc6f9830919090f3621083cd00ce034c02c82011bee0eb41388e010c0a17fca8e8ded0c1200fc03280cf0e061804029815f010e08a46f786211a8613c4b0184b92d224c6c4338dff0102163c1f144f180ca018c42c8642879b034c02c820104e218142ff951d1bda00fc3368675090e0f34b48803f00b2181413885ff2a3a034c6f68201079a279c2278df700ce380430486770e2218048748a291bde0da4b45862110c22c4441481d506e6074a1e6c44f01a637dc0338e010c121c0c38785ff1bd20f342108dfb07bf14942778b52879b034c6f48067075a09c4700860900ca033c2ff860109e237ecb1584ef07be361453088610c42215c6f783cd1db208a426e8333010e058c6f344f181a637a4033860904e2018c06785ff0c020dac6f7968b0c42219c5478837269655346f9436b80aa3b649a5833286b301840328952840309c406980590e061c3c4e68419012e11a46fe82010a46175cb0486df1c050806069827100b2019c70086050bfe54746f686090832025c2348dfd1bfe143c6fd85b71bf6019c10084dd033a379a100c5ff1ac2) (q (ReplayFast.packedGroup 6 0x27ca03bc07300ee26141b893ad12c101de00b8073272e256c39b892b0ede1df42fb93ad12fe25842fc871f058201dc60989830d065de447f88fd11f621c446e9783098625dc4b8925d12ce25a41e397fa80ef01cc9d68961272e256c03c892b0bee25fc38f8017267a15dc4bd40739256005c3b787b10bf21c7c4d6893700e601dc4ac89851072256c39b8389057215d44bb84c52f06660447d81f52ef21e544a34839935a01dc4ac94eb06da258203cc57512ed01de039850f129901ce4d687b1002e51cc4759249130201cc4dd9779123101ce4759249002e01dc03a807300f204ec993883893034e744cd4937935a24ac3d8801700ea01cc020804500ee01e449b8991273a2a7c4ac83c72702607c80b88eb05c249248d9835102764e2c993898093370dec4ac4991926e266c49b877d0f6224ac00b878d008a0f1c8ff87c7132226ee1bd89ba932324ac49b981f11d6492402080450f620f1c80b9381135a31bc00b807500ee18d496c977914760d444c882e1236528ee03a8073008a01dc03c813b2ae6298c8fe8599147531be495996b13370dec4cd4a9fa73a259a4e1c6a90d9d24de4d689c3129a1c9454f8741135a304c3d8892b00ea01cc022807700f255cc1a893c50ece1f042a29335097a143c49b895b12ce25ec19d83c7092a46c254fc9ad18de26042878a9e98df26b463789c392b2143c4e14c6f935a31bc1b689610a1e280a637c9ad18261ec403a807729d60d44642850f126e31bc4ad4c85954e2784637c63506764702609d39d130a07fe34c81fe935b0de412787b100e601dc1be89c318260ad44dd829f133626ec4958073008a01e41e391850f8226b425f84952301304e1be89c313631c943e4c7bf0d321e123d8c043008a1f243d889b08f930de43e4897f06f6143c5494be58f82505a5dbc6a925c12a6e38f995494c701dc03a807300f204ec00b88eb24924c9cab980171302298c9ce992115352d4e0258e5a954b4b5cbbc4a8d8e821d824a9c7192805251e4c193bb130125061c49474926f143c4c1493384fa0cd248ec4292885244e7b086091ec9239ea7a82cd261a08343a788e68f231bcc464478f84b6446a00ed277281d006e17190b2802f244c00b892a803342e487e860921d5005e00b801900364ed448e401b8e7e1ee400d94bf1239006e36187910f4a24740398077048e661cbc6401980320dc43d9894c80330d4c03a80730d86005cadd801a802f005c9da807500e600642d9801b836e4e84a094019802e00649da878e80334ed4469873f0eee006400d801d126e2534a068725289263cc26a939e802f1ee44a387b300ea01cc3dd81b70e7e006400b89330af652fc0c48940926724cc4a6807500e606dc342988d02da25062bc8c1292771c6c34295e2925f14b444c48678d0a219a492d0ed2fd63fea490c24731d5244e03a807300ee01e4b51476b8ed6442a45ec7491b19219e2c1995090c30f74963485993f217dc501479180e6005c321c5a3019915c621298ac83a3022c06881d12d71080638f940a83ff1efc3c4413b8402021c2bd923d2d3e07fcb5185710d8a10cc4958791027624bc2c2893712421f2449d83c72ae624ec497801d008a15ec1fd894108fa12ac3218946907355cc4a047c9808601143d8c7270c311e46c39894d29d61e3e1b8891c8ae324942c7892f0996161c49b857b0f2225342b885670cd21e3a3c8c587126e163c497980f0b0e24dc2c7892f123a4cfc33a86e306ea244a3c7c7c10f111b8e3a88729058a5f92321c63523d613d4835460d878e49621f1c68525fd07fe2bd923d0402021c49981ff2d4616344928201010e53ac499857b261a48f4b51892b128224741f185fb0e664e5c48982bb2f0623ec305c3870f2917de395983c8a631f04cd1450f847a1a84b3643e38e464e5c48942018af648f410096a287bf015402987130e0a0cda1b5c05500a219f4338829a840308041b583c99262163c493436b80ae014c2bd87510a52132c138c9270b1a24d2100c05700a2014c2bd927b0866080449a85812e4e24e2100c9310b1624d20ffd6a31266162c49741fd809a41440248f8d051a418c13f839920a9075695e94c681331d2c9fa40978d1a1832030c06123e2114c8f4406188b6115c8f2401180b200440308e23033638da030c01100b201840cb819d1cc50186008805900c206340ca8e6280c3025c008803f00b201840678067077e1c3c38885ff0c0a04640e980991c0e37ac07e80d701aa397c72a84212a3a0dac72896131ca60b8c08f954f03a9026638787110232025c00880610bfe18140b4819b0132035c06a8f010bca10842a284e71d56547470d81fd1cf902660cd81d31bf9025e008809903fe08040cd8dfd0e22004404c81ff0402066c37d86050bfe547494480d71e023c3c30280110bfe54741ac89cd1c36019c1df85ff09ba025c77a8e770dc6599204bc0fd012d080602c806100ce39847038deb09ba03f406b81211cbe1ff41ac89cd1012557472e41ff8c0a00442ff951d00b20184387871103a604640c682831d45026602c81ff1caa398470380d501c603f46f58e5f0132397404bc4ef012d07fe008870f0e22066c0c6811903a607fc1388dfb09de0802138c4e701ae03547538ea9139a13bc75242019be237dc1ef966683ff3aac06a8de701fa025c6fd41d3807e) (ReplayFast.packedGroup 6 0x5cb4b50b3802e5bb2486c017121941c600b95a8a0c7005caea5055802e52ba828c0172a41405e00b924e9f7f005c9f24fbd802e4f9a312c0170c493eee00b93e89ecb005c9f04f63802e4b927b0c01727913d3e00b93c29e87005c9bd4701802e1c0233dc0170cf523a600b88e89e4b005c92248f9802e23e278fc017263d3bce00b93009de3005c96e48e3802e238a6b0c017252500ce00b8032810f005c043432f82960cba187c18b061d2c967ab918f0886460a1b0d28305290c3e18780ed01e603d407394e30d722c941ca974506c24eac14a929f2fd24a0a592c30f01e603d43dc86e8861f1ca418787b92e121cfc3b187610b9e4a12187c01729c61ae44d8872903560e549d58de1045e0d3c0c692852e8a063c3e2830f0ec217949bd86e100461a5c0f6430f802e1f141ca81852f720ce411781cb0e821d0c3ab9283061e3be46b0802327e207b2187c6b9070605b437486e10bd60a7414186970af616c454f96b7061d21461be8bbc861f0c3c5928ef107561ab44288798964b2ddc5948b651bfa2d2a187cb6115f62c945b9830f168d3bc61be8ad09dc3096c12b8f428e1b005c38682d505a60904a594ec98bf21c8415c88da9d8f1c3c382870b0dfa629275cc01708424cda75bd2532d55016e01c805a9d4b132cb124ea38e3e656a645c04f19153a5e3b8946295572aac0334e8f858e52d2745c16126753a0638993689cff00ec9ac4e778d1a58e273ac5b326d9193e38f997284a7193c1294e73805a49ca736c78d28fd399627398f69cb71604c9a48c18e6a230272ac581326d38fe38d95e29b8b1c6cca747d1809a1f420c3c7191b8902960528186928f12344a34e338ef65202714c78d1ce9389610995509c271c7ccac4e018d1a641241dc68d107537f634691589bef1ca49454d01828a34026f9c0ff2cfd204620188109be30b1c17a4839886a20e2473c38d11cd37be10996d6917b168445e4ded899a62a26f4c5a332f90b4616898269bcf1ca4c224de18e52523a6ecc72928f1372639495aa83fb012c0fe4dc78b42663a37cc6f90df61bf437b82e8861f1dc418749b38f6a26ca3e8c1b90fa137163b694988c931c6c3244dc38e524a226e0c66930fd36363b897f4873b0e74bf640a78cea029a6b0c4b12ad1355e39495cc9a875a3c2dc8bd09a0303f408f4321864250c2645c0e11e49256e221895a990b051407e84f51306490a637d7cb13ef0dc4198c37d1575044e19b833102265dd24abc05100ae27dc23f89570b56015c0288b9d88665c924abc95700a2015c4fb8a9f08fe15ec92e8923126a2f944a886ed25aa4c9c3c989450d4a2e72609c72525e92f96392878a973b1d343194aa7a7e22aba54fc6630cd212024fbc95713ee24e40128071124e24f449183d3091624b454bc3c723dd2a4e37b86fd0a4927e679f90f9088643b24fbc927124624e42c38a97152627e44fb85af122e1c74a2a852b14752a5e49c85ff13f201540298923124e161ccc2848b13ee41d48b085af0dc6246c18491b90ebe28ea549ca9312a128ee02b8053099628ea549c02500e20f3ca0c4a638d3a55b251dc7430a4927fe2778fce93f316b44ff89f8944741c42299076940701b403581b693ff09c44fb892693f316b45458a7b148a15fc4fbc05700a266524f9d2472b7e4c820c3c0170496061a23dc0170d724a0c3a0976f2bea4a7c39493d888eb11ec23a867e85f31ca417c49eb8122034c3fe87ff0fe6205440f952f02ea15fc0d849e18a1652524e8c75b0eaa565209fc0e7250904e60ae96532abe04e409f851b2b2926ee0338dd508863b2a4d6c25b25ed266e2278e7530b615fc5b34991856a093cabc498589ea27f24c1c7f910ca5cba4c0c0fd2ab925fe30484dd183125ee11782ed2bd656124bbd89b0b5525c63a2876692d3163c5a749678eaa1d6cab3496188422a5a05ac25d0169256e06c96ae92b3102c20991ea929b1aac43b848d28bd251e21386ab08b90bd639482f4926f0574a1e990c92570c7445a872932190bee01d94fa85971ca416582fa9233063c0ad810f0272322c05080e729d6033492e818890b3052c09848398492032c05447b1892a1234652463d802e18f2347c017267118f69a587628bef1a5cab0450f802e014c9bf4313a3a23d8c22191c680f3198c339827480ef1cfc3dd93f480eb3d6c12e911e80e763e4435983680c301847de8fbf08a23eea022c6b709561654ae940438e4a2f92020cb9d036100fe3599730806b23fc45198d4802f24ac00b8041006a010c022807305b24e5c01f824f273a52249d68075277201dc4f08aa71526280c39b97790d521a0c16088ff11fa240c45b88a310861f5cbe882f314460a7419c94bd26421b441d58311062618f424c814726b101de039803f275a4e7403b837113fd01de0398017272e4eb4495807711d64924bbc837113a101dec0f837113d501d6287803f80ee01cc495803f0e3e1c6c1b793ad10b100fe03b8073272e005c3d882c710724ee41b789d1007e5de448c403f925617dc03982c713f227ac1e3868f0bf2005c9cb89d10e6e010c02082f306720adc03a803f008a23fc47e88fb116e210c03c9783297a0c4c4fb825d04ae04b42ba8f4f2f9e4cec0d44919858e27fc3e4c7290f9120e61be836f14051ec6039872930e901e649580170ede0adc16388dd0986)))) (q (q (ReplayFast.packedGroup 6 0x2112a6bc1c103d552f60808411018d52d633a866d090152ce01c9654a95f03c420e84b68167100c1d6845301660f8443487f0a95303f4b18549989de03f4aab549182d21512a47d621237d522635f97aaa90b14b4c91858524f1520e3629910a903162c92353eb838e083a73ad3eb1cea0feaa25c78d177e512a5d9c48b176551fe2d38d2d23a5512ea258bc4977f51fc2c08585177d51fe5e4857d178531d639b87330e6a31d2a31c2bb28c52ec624a8bb0a8f3331c2be8cd08a6f104429b4f478b764072799cb4f1e8e2dc2797d4791e660384797547981ba03647fb4d138c6a344aa31c2b91899517e15c87372955293e52797b707ad5176a08857b149949c638f92712f5d514693c99529c5316cc7145369b1f20f1c9b4544b8b162f02a24c4ad094e021a7acc6690cc6014402b8486983b3d642c0858518393d66613858b183d309661a8c2d0afa309261dc71f0e4630ea7a3d88f16b91e3e3c7825704ba3d623c7c78f1e8d50f6ac19226a43b1634597512b8e3e183a5fbcbf707162f9a5d8c48d176144a612e86091591449e27680c699331ec464c8cd48f631ec464a848f1921448660d8bbd06e632e25a7cb4f16ce15f45ad4b4f8b0a16045a750b58b7216dc90e497f85c625fa84bc66b0cc64d3a188c7370621272e2c39952936f26dcca489caa08757ec2c38585165d3d0689590b52242449c8948f412086425c2078d33844a564a696cd331a5939d6017803105ad38a67148581166134b66968e751b3150ae304840f2a4d0a2e14580a30cfd4fb639482c72de54a7eaba929f27d9505e16481eca8173a5c44e54098e520d1c3b1531b886e4c6a9fac1f525f901ee03d8350a7db0b141a382f8a7d353e46cf53e7991a318424a8c82a26f406c1719136a7cb2f64ce58baea7c3131421483c729f265049ec88b90b6a21cc22253d9878e5024a7c53c98f0e1e2437f950091cf1afc123838d041a53d4473978701420a6a9e1c08329214ee664e8cdf0e324fe2967c695259d4ece2c285811af1345e6cb93f71a2d4eb611f96eea74f0ed41e9410d8ada043409553a1811a05ca02dc231045e09b2004c6990d6a1ed437040078012001c002800300b6556a9cec0fd2cfd4e460689668a6f700dc06d931ca6b3052c20384ef0a6910fe34388a3087e1982063c14b018d4d461b4957b0e220b5496e534b8aea520a97bc7b327f9194632a86512721213eb588443109d38e60c292f6991301540df91ee98f317fc393871498cf281c2c0945c97a3281c2c0986a94f3160450387970f322284a724a4da9ae50ca50dc1652d6528560688bd114151e6e11682f48cb31cdc50388a10b021dbc26285490caa19643cd991711f5281e2c089010f2e16044808a070f31283e3a087270ec5281e2c0890132a6286c50a873715fa16044808a0732a6286c50a8b7b0d621cd45074a1b920223d42c094de942b24042c08799149a285448085810d621e5c4568735143529365268a150b02240450388ad191129362c0890124ce293450a85811202281c9c58d48949b293417f8a151202160453c94e918f129e65268a150b0224049e68796949b28542c08901140e4f4c5be4a15942a07fa519c725274e571431987610d1f10843474a158b66151c50a8578943731e49e9938b18cd28564d889010b02654c5038b7b24ce1e5c456873515fa283e5ab930d1671281e35697d493eb17e417182db286a18424f8ca4f2d02610428f49a98af648f44d449cf813a02fa4d4c5810afa2dfc4d4930d16b526a62bf858116792686bae8241058e52ec34f81e92f7d266634b86e4932b1dc4c7d49078ea613fa437d39d10de241a4b2c7430a766462437c96510de286c3458719269622e44449359141d2596437837d06f6259442d899892db1cfc3b2486f8d224d349bd886f10ba4d2c1bd837d149a268442d896c92eb63a42f6495f845e0d4249fc4b32895241e494893f273a0dec1be837112ea26544af823b135247acc0b890693534e84503495f932a1c6c01e806712be1a4471c92ff07060e24c2989cf0dc627c24bac71b13ea26a44ba82c728f628541c1869114664bfc53c4a33807a019c01c80770e7e28cc6ec935109825fba9d0c5972825257e4ca93a1120e47ac4af4995921247ac4ca53a1b02e27a29cfc73f328d4e76021894aa72f00dc01e84290d0e51449ac538f871261829bfc57703fd3da601b803b007a44c4b9d8f68a6fb1a6c3e2938e905f6304b9244ffa55a5e62185c88d098620bc18584fe9c731c6c71c888532e14dee01b803d29e138e601e80391c714db63508be4a6d71ecc4695369ab7a49629acc4c5300d4d4601b803d2f854d3638d84c5300e221c4388037007a1a44a78534b807600f438c8610a67b08bc495c15d12552796b3a82e3105a200c6804017802e279299cc01726994cde00b9702a647005caa1531f802e4c8a975c01725d54c6e00b979aa603005cb675263802e498a97bc0172efd4bd600b9484a5cb005cb0e52e1802e613a96ec0172965093600b824ca5b3005cbf15293802e5d8a945c01730d94a2600b98a2a50f005cbfe527b802e609293bc017307149ce00b9820a4a7005cbb3524f802e5fca922c0172f2d490e00b97a8a3df005cbb251eb802e5c828f2c0172eb53be600b8ef8a367005cbab5181802e5c1a8acc0172e29446e00b934aa1db) (q (ReplayFast.packedGroup 6 0x1734a4b81650a8a01c4abf927f26021eb43ac8777120e216c3d2947105b21e749568a1b0f661d7c3d0824f036e452c2d1924f2d364a9ca9081a50aa61c541de82eb27d645640448491060a3fc47124491892243ac1358f41122602bc3f5882b2a3e45543049150aa43060c2b095210e29452ea388579034a5a4cc9792a7184208f414d928322960bd2a4bc5cd0f6649fca4b85792b2b525c2ab9849033d525ec2481a89bb7376c0e88df8a5230a3424151ad883e5e7a8d4d761064945ee2d18c20a2ef5e8c1ce83a1235530862bc83a987523082878d27f309140e613e82832fb239ba7b7cf6f03a23f1a79dd44d22f50ea61ce83a923713086af090f885c30bcc643825e8037006c82f8f3a8033006487882e121f640e427a8c20a0130e9c8045171ac3652d2865d1712195454e7f88f3aa29708a49f5513d8cca19dc13a5125a56a0cd2891cff121f143f613082690cfd43aec668d3d319a123468850e3874a0e9c8bb50d78cca19dc13950c1874e432a85cc669292d413e33198969fc73f8c871426b8f620e141354cff88360ff2059c06719fe37ac72f8e5d0166372a6a5c6a91a95403eb4f969d03113fde361829484d755f457b426384d6098a7facabb06ea2b3a7f8c3a5073646a21d4cff12f450e7eaee83a9073d3fc6365904e87530ea41d091a884a309440e8401b80363fc416e8ff485c30b847fb5007a01e0b7c16e900685c3435c17090b89dcb0534772500fa2460b8c8074e25a18243f485c90f10c4238927d1c04f009a01247d14f318d3a49a2795c039007a00dc798412382465594ae64e71862e39c438a4ead9e563ab2871d5951fbe05247fa5091aafa2c8282fc6c7181a123cc65504f87420ea48d64f998b42062279dd0e3072e435a795c0df1e553ab679580e301b63cea192c02b2f990b5ebec9291038e0c9416b4e6f88fe106caea4959ac2660c4564430d80ce09b46e88ead225239ba183c40512b10876892821d044a44f2182c3052352417c1849152860b0c1c82c8305209d0c1e183830d22951f468758f992072435c84890fd217243c4860809102020b7430483ad0fa157ee0a3815320b139d608c8ef08f3f1ddc14997d90f3e39d2af9c0e10096051cb6a96c2abd70a7c56355e3a0661b2c81f55e1a19e1b2c8854f8580963e1286fc3a321bd45c61d283a722e1432e86583a321ad5756360848308fe10c41fd504d809641327d8c0d3074a3ec27d4c0df1f513fce7f98ff6aaa7554c7d44fe3829a3f8aaa9c0e32aa557363028714ab8b2c8c24a8b68a383095c5644ff39fe61b2c7ff50dfa18e1b2c86f504d809e01348264f85809a01247c24d139a263442892d125043e4702adfd541045a62040914f8380963e0aadec0550452021a00dc2df003556ae0738e46a87b12542478a0ca16b42d4a1e4f8380923e0a068c0dd01a23f32ad4c6c12fa54ac6abe92b0ab3f55f45b7552d81c254b2acac14f029a051481a4f4d874a3d32413cf73104e3f32ac4c35522fd560e05b80af01163f02804c3a520114a6eb4e80be939306e44e4517ba5361eb27cbd0d51ea70e948bc434186120d02248c49d093212446754f2b9e5603640708f529e573cdc06e90ca9e533ca47cb80d11e6d3c9e7958f2722f555f624a848f16313c9e06e80d71e4d45ee79d80d11f313cae06c80e101a63caa1cfd171073e45eaabcc0d313f955d624c8491163150263a29408aa63051c50a4fe382a6051c7f140e580a20394043552d81a63f327d4d5312a5a3ea2ab4c22d04620be2a4fc41d293d3ca606c80d31e51558e0d981b5010d527e078949e8c671afc319555b874e0e8c870551b829a546aaa9c0d51f31554602b8417010d553e9f59283251914de2dd8536800f001ca59552780aa549aaa6c0d501b63c9a099c0fd02654ac60a692b102490cbe025832eaa87096ca59553f84b6209aa93d159006606fc946551b82a2051481d4fe7828e05547f3549fad3a5c6a776c04f1dd9309634f9384983b30746124833901220cc2a250dd8eee1de42d547fb88a65a343fd8810a1a343741d190d0a4f71ca41758714a29b0994be05147a37e1e948e14e6b9cd624aa8a1d1472286088c10a914ca287451c8a1821922ed451e10b82250442451a8a7d14f042a45e2763c51d1d8d46d633f85632fa546c60248453080a5cb27c8c2cd24f53d7616a8e80990b1314633484f88b63212009c08d01163e42005d37709ba002c009884e908b4a14a4f81b68f0f3d747d891bb236a46c4807840308b621123c1c7870aee1e0aa80d2232a023de23c1c7b30e4a1cfc3c387830cc61ea42e78760aa03110c8ff47878f663d240b38787036e1cb403e88d306a11e1ea808f4902ce1e1c3d9873f0e4a1dd40db819b01ce1e1433186650cd219ac3d487ab0152546c3b05521877a4562a8dc06b00fa49fc28485010a0e0c541de915906a154063d9873f2a0154567d784532319541ecc8845708a23f12a80c725250249823c3c7b30e4a063c3c34f6d9e5a114c7b64f498f661c9439f876280eb3d2403a54fb8ca252aaa74d8f50f5550a6263942927494e6629d9398a9cb1a1c43898e508894b963dc92e48e9f1ca4300874f2b6d28ce3a08a32a9bf1c7498253a7847a17fc34f867ea673014499c484581a232120ebc41f0eae1d740e193a70e29018e68088030fda20b40ec81d700c6) (ReplayFast.packedGroup 6 0x8742d18563263e05fc13182eb0e521d74183827904d24a62183c2e12012432caad839f20bd0bae98f85610ec6286c0b5930108f9087687880a71e821e9c003873f1c4a18e493f8491032a5be404d96930eee16a46108283229a09f413c826922e24ed480297d9236a19fc3ae92971fc60bac7c2821d01c23e6a053d27f2b2a49fcabf8f410f4e43c439f8639000e1ddc2d481a90af21c949da80a6843b08742bd83070f9e20c48a3908922da272489f40a78ec6029c0b5930109020a0cc978e312acd3d0639f80071e771b0c3d543b5876a13521bbcae7156e0ddc56a4f37af323cae39487629bb7376c8d34eeb8df61c443878fba9d5b037caa64e75aab63d4a6edd1490c424632489c6cb23c51e7e7d495528c7318e42e785c303465a9c2ce81a52a8a001c2d985cb0f3e03bc2a185412b7a3e14363973b244644fc01d8913082648da489d575227e4434844916d0426051cb62479fa21a0e9c8d14639800e1b1cabf927f12260ad493687770e8e49fcc2489132afe1b1c15a86c3047a001c46994950c7205942a284010e7e1eac13e82830f0e3894612879f0a8e168c6ed4e6f8ec64ab41744ddb8d8e3da416b90ff215641ec8b292291f9a54b40a381010286024440b81748f3f1b1c2bc879f2e7644fc8ff9223246e1824ae246398346067c2bc80bb04d2155431c49138af6001c48996f90aea16a400387250f0a1cfcb7c857529b64a04abf86c724fe1e1c71898490eee4efc0b59301153e54dc0cf92ad2b0a01d45648ac5158e2af49c48ac0922749fcc2480070d8e1e1c1708ddb0b460b5c4894e25883e0f5c2a2872726c1376e363927f0f0e001c610c5790eb12cce171911e94371d8cb5293c493230e948e14913874e4652483d55b1f2d20ae077863c8fa31b0cba8479f8d8e62641418f271ef254044c88fd68f3b0964b0a4759a446468c36592368c73071c33f40e981d218f2170d00121a9001e17080070f661d4ca5f8c6e85c30b842ce86c70c721d643c3c421097d1d66170859d0c72612400386c72afe0ad43d9875f0f4a45ea31cc7bb24fd0b863dd82e08923026c05f42e1800e49fc363957f056a1d7ccd290f105c111f698f85632a410ea62ab8578860b06142d442f7a53a505c1794261a3a20e5c8dc41c78e221c3c73a409f820e5e9200dc37117d9001e003824f0eee1b1c3dd875f24fe55fcb4387470036059450d81912602065c0ce81c730221e8c04f954505c25a9cb9d827d05ae1f44afd8fb12442458431c9134813f059498087590ea611f423f86690cea027c2188283120e4ab4a378032838f001c3dd87b30036067493f81972afe059498087470d8e5a1c3af87770f4a1e840e385a318425cec130826905ee0c1423a42f78eb21d7c8b88481120e460417a41c7800e006c3d287bb033a49fc0cb86c72d0e1d7c16b912280371eec3a386c724fe5a1c3ac87530ebe001c3bb801b30221e8c17b8c2521e20ea40ca81c720721ddcce295670f0e0a3498897d909211e1e2418e6f0cd255c477997d928de4ad21d4c0070f761ecc363927f2d0e006cc0887a321e2071c1d482830f761ecc3d183a926221ddc3ac875f047a48f414681a30af210cc13596850f3e64fa1d4d2b70af2068a1cfc2e305be444a0e3c0070f761d7c3d986c724fe5a1c00d90f105c25cec179931105ae401c573837115a9006e36387bb24fe5a1c3d987590ea61d7c00387770f4a1e8400d944d0f5a5f6479d9491038e0e7c61085a305ad071e13082692541006e3bb8747003606540c681c70b460ea41348787060a56a23c3d33702fa57c47799854838f065404d877705ee1d1c67f85a90ac6158498f83bd0e2a243411f81c72f0d006e93f801b0b4615e4c2481a2803749543bb82f7184a55fc8788787034615542a9826b0246006c16b8ff08f0f1b1c2bc83a922465cec179882a892346a4c43993b2ba50bdec2091ad2a9109ae94e82f30e22098a003c7bb04d649fcabf86c3321e001c0b293010a8a108417b824f09220a0c3c3819305ae3dba3c3c00702ca49fc13587532afe12440db823d0d86643c13e82832602151421082f700e21ecc3ac875f049e1ddc0d2857905ae376c48392ad2ebe493c05488e2892309ac93f957f0d86643c00381652602151421082f70ebe06dc170d0cb05af55f4848848d1665001e93f86c72d0e001a00cd0cf0746436a003c26b2afe1b0cc8787b30eb21d4c3af824f0eee43c40cf81a90af2156cb448fe3092230947958019256e0a0c1368ead051a048c8a182d921960b5c80490e308261b2c0038f4c85af43bc7f995e30096314a00cc491184a09ac3af87530f6643c40cf81a90af25a242ad855d030605fc0c2927f2afe1b0cc878759049e5054793801908360ff4bec82d704fa0b6417981cb219643ac17090092122567c9c092b085c3432c7938fe321de3e0c8698ff321be52cc79b4019984a1b0c3bb83bd0f3a0b84adf882b00320e943c3905890571b1c64c836d20bd1e7661290d704da1c540919159047a3baa248c7b321e2067c0d485790aba1b0c3bb93a730810bde23f993f050642e2175d0f9074a46e2135c5cd0f4a1e743d0927f2afe1d7c3d982eb0c021c4433b90d7137e51ec9a7929d02ca3ae46e481b71de20bdc8a5818310720ccc248826b2a7a397a248d53d1cb10c16a9e8e6285d7173493f86c72d0e))) (q (ReplayFast.packedGroup 6 0xdb45734d1f83be17da1adc35b11b9290e0fe92f51485340e1a790d299fb1bf43828760988333f462085b70b72485a67ed101221216d487c4cc5810663b2604c6d31811290e5218c6e998300ec0248c89843e50aa521c1fd0ef2290c35c82ab047a5d14ba59571104a55146448294948707f43bc8a42989308fc0194c41a43e16ec9154bfba21a48b42db9234971b44341cd91de9487604c2d749c7b0361d14c06912492e3557c4b848258ef24c620fec1fd0f8e1c362d58f33246907f65fd89c70e1a290c3bd88250b4e48ac91a9109171a05541d383a50e52467c8df86df3172490c3aa834705da487c91995972276038420881fd0076087cb6248258b562092521cf2906fa4aba412d22b246a442435b844f0d8e0e6c1d391dd233e1b7c90f98c90506038420884a31eee3adc7ea470d8e1a34b42d39109074e0aac8cf470d938e2fec2d5869b0e1a51ec2278f33245648d488481550d8e0e9c8cf86df0506487c5218411104a128a5fdcb4f0b562fea604c6d918112fee5fd9234981303c44e746eba5de1baa5fdd22b221216ec1d3921f0dbe467a5cdc52d1f9d271e5cd8bfb199e331468b8ce51b021f1c64d940f08522284a218a070d5a271c9c58b1097f7345c5cd835717df4ecc5f78d8e86af0d5c6bc8d5d0a5a2eb62d5922a86af0d5c6c783871ab22f4468143579b021f1c1b683572b0e3104ad98d711b7614b4a198d2886af131c1b7836d070e1cd45038c6711420d5c45f940f0caa52ac6048cfd175a1c7cad98d1e97df15f47a04b9b9a2e2e661b8837d06f636043e38b99197633445cd8bf10b0a1cd4ad98ccb0e321a2ca58839b072e0e2486d834718952e661b88d810f8e0dec1be8b99198e51e45fd8b9f2b664ee25ccc37b06fa18a46cb8bef173256cc65f947311d64924993950d19824e2c6244d9786f60df437598630e32365c65995b3172d365ec318bec9b03443491685b70b5648d268bd2971a2e32f466c8cd71992618c6584d1786e236046cb8db1098e1cd41c3879711f64bb468b5297a50e0dc495752878c523362914c6d3245145de693848b1a993da6c848f68873b0e748bb90da98cb31942c68c7aa49f160426294faa4531b6433f5221a42a48e4310916ea3cf102420791e6a40b1adc24351b9a372433c06d8f3ea373037c06c8f569deb10843744da980ce103c2018ef494ff36a41e38d149497292c53f83c7143146d62ab971c8c931cdc1c482b90c91239692688e50caa23ec3cc51ad80a2015c23f44e3898a138a8d4c27d039145ee56e837f158945c62d69090a2c34844ad0916ca2ab1ecc9da42ad855a0abc0435151a7a62c428a5c2b10566021a8a3c8a130cd44d63dc93b4a24719a433886e4a2271cccc8950ef8e6e4e3a86fc76f0e6650dc99350d7a5aa4c9a6cdcd0b078e366a869c34d010d42ce2629393306d3c1e92488d49c9f0e2432c4e3b964e122c59c4de380ce0efcb2c8e671e0e378c72795931c7540e6058954b141503a602880e89a8340e46a0848f19e542464cd92348fb31a143ec427984f20a1433f50598d521a9c5bf5039892a35026a1c0911a8540462bf93e2a0135aac7d750019186260c40743cb8c7e0f2a4aac1012c61250e4aa99491285266e4cd985b1c522cf2386c7110e19350e0708d4282271c4c0894f5d859a3d72735c31d1cd514de0aa853694671a64519447b80aa11ea4b4c58d12d139b63a48e6c9fe745c47a94133828a04ca7f3c14d1fcd3fc63e2967692c3178c4b045318e8614c27f1cdc725d537b62188dec9f8f1a34bfc4fbb8e52493a7d8c77b216535066a0848d1a31244e48991d49f531a146e24f9ba8ce5adc2944f97883e5b727c2c6f730b13dbe331866b05293da623f85031ea719d433684829e9b3cd412c90309e834ecc6d34f37a44e4d6c8d24f2bb13e4a1a307d7db0c1d3ca6a258bbf179d3ab690f8f77088647f273ad35d2a6a67246d549c3a5a64b5c4e14e258c06180433a866d3279346e331866b052530868dd83a521f50a9e15482a7010d290e07080d31f91286e0c285aa939305348084435886a5b9a0f2c1e5332d20c6ad186d08f4f1a0c3448ac8814f029c90246398e4a1e1223ed50733266642182c0d701c63eba170c0db01ba4652107cead1e51026e2eb84b4800f026c0039412814f116c7e3409b8c72026c0c886390136042400380a7041e168c9da992e841f296439f81090eee0b849da8597325d029e04d86390212059409587290e7e001c3bb86c7014e1b042d1859d2afe49fc3c3930122e21204bc48e6e814f026c31c810902ca04ac394873f03261ddc7a087a7060a5d1cb0d80a72b761d1c23e40a7800e0c143028601013618e4084816502561cfc2ff8f2b069a029cac2961b2e8e064c2d485cb041d0c1631c809b02121cfc0038777060a0ba49da82ea860b026c31c80070e7e042479b42e182123cdc18282eb05d1083ea8099e31486346a0bfd1592519029e469820e813718e400380a70b2e173c2e585c3106227243bb873f0a82026c0c482e100421d740bf42e18a86150417080ef24860a9c80742e19cea0b824e4c007276920c605385cf0b8606a21cfc16b0a890c1e06980d91e59029e36380a724fe1e1a175c5612f090876247849b31a105feab3882b1c61029e31c80a7013643c439f80070eee1d1cabf927f1c4a06542488f410f4e) (q (ReplayFast.packedGroup 6 0x25a46ff4e1d9cc2052c7114e17809a012c7134e1580ce00f4034889726ae137470e8e172d9a3852417c6c5105d4c0e038806b097d4b2e34c95d09c5738ac72b81491c4538ae0a381531c5548163a88bc50a264a9a8a7c80f10b1437622992048a37146c2898dd89c7738eca4b50d9a1ba436218fc31f07290886110914e83df413c13690b9259607ba862c309218943662d593030b5d3bbe3bd82470db619fa6d7c029003e009c12192dc9733100c2068eee82af055c6d78b9921b1525e16b8b6ca92b1ad435b85aca91f1d4419a544da09e42e4240544b8a3252d409c521b84323bb2315c4dd0c5547e625585ea995333342c68ca8a3e746347d791850ff6427a0e2c1c5305d3f9e406885893933f9c0a989c89fcf436c0a78ffa8e9b148c37b871320a90fe629085230e9a0fe27efcfe71fbd4146290805720a11bde37b86fd0a453f0e22b952e9c9b019c70d8e4d2c7a3c3a286cc99070e290a281c50d0a05029e053845108ae3f0a7fcc2dd1cfd3f7ea8d8ff902963f7a8f6d1f923e6486c20791eca3f310448fc415782aa055a8fcc40b082647e28f9c40d082a47ca8d4d73b235114fe29f853d010d3a761c487371d3a573aa1bc23b18354ffe9ff8946a8571cdccb3541da832070aa0bc73b26a54fb617e93ec983316eca5e4a439832290aa05c4110a69303682f8c0ca7db0904350904f217219fa82fc5b320be52da03dc07d00f54fae20c9716803b15f424a801c9e0f4c9c5bd4a33891e170445488a725da3c1a430c73910c11ace3df86b314654d4ea0593b0a40b10149a94d778d2e1b82307c6830c1d34e60288057240934c669c858d0b1634c269ccd390b1e35da6b7cd6f1a4e49c46dc4d5f8476357a9f1d8ad2be23bca230c3dd10ee22ec230989d259115462a884bb24cd0a5e35f829697831cd42c58bc0a77f10ac2148c90a7731d04a2d50df8bf6437a9d9c7c333694e8e3948bf8a7271cd42c594208ecb1ca43b243eb8d7a0facb984205840a5eaa527d067149d1d966818764a71f0574acb536d912614d29b0c8a326254d7638d8719196541be27684e920dd4d6e1df9384a69f1af4bd553378e0e1d9298cc71f012d4c0639e82c111b944e635c82ab2eed434689c90d08497092c16981c8890f19b44e684868ce319a433886e0a5d71c1c3b152d78dfa1c143b152b7b0f6636a489c91322fd3fe67f3951b1ff1088610b822122914ac65a48ac1168e2b64a6a8b4485d74f0cad74117822e0baa957c22f03d54a8638899cf25194a7eb1087669ab335648bec37106f62b52883d7c922fa0e6c8674e3baafa38ea85ad0b5220d430e9d3823d2c0d42d685a90c2a20f42d48835299902a05ea948c36f2cd13e2e20e979e9797012c0248f8a86ef2f2c1bb528781ea4a12499d5e70e8a24ca92cc6b72d52585a8bbc745178945d613b802b2d9144e61d383a522e943fe5f287c6a1e719ac33986e4a187443c2da90fe823f054408f505b874e0e6c8bf410bafe2042c36e503b8dbe1f1a5eac0ff2dca2f5281ac3a723493fd607790fd139d2f2e7fa837306fe2c525d8cba717622f2a7aac68b30953d161eb83d5010a597a794d1f7245e182489c41578296055c81a4daf82a6051c82d4d51a45a422427792109a830404aae4d17895212bc9514cb1a18643ca64dcc2503dd307e45198d6806b00d4ca94c199a8245da5f7cafd07162c4a5e2c7292b6d095e12b8f5504ba445a12bc25b04ae3d125dcc8692d1523e613488f89733052481d4b4f98ea1e5a3c5c71b0e321c7460c43bd883a10641de41db83b60bd21abd1d723a216ec87241fd83fa4c8c5a7835703fa1bec332878b1a2d0d5e0fe932303fa1bec332878b169e2e645f7860101024f3473183570736333c64d986f196d2d3e98f81fd83fa2d3c92c8bc526da26c45dc89a31b3236bc6b28dab1a322f3c1e38c1f27da05b4bd78dfd113e21c41298d8c983f2f3c1bc8c3497732f149b689b117ca2ee4340866b0cd2198c4d18c1f27da5bd40b68a1b07063ccc5b699530d520a7c47f88fb11464bb45db86d109122d746588551098e629c6a84cb1885210ac6898ceb0e824a443174c1f97721dd460f836903461c1c38982d505d2606a60fc16d1e662db43548b5d19620de460f4cb1898e4e8c47d92ed0aa210a41bc8c02978b4db44d88bc519b20dbc5e74bc597720dbc6648cbd192a4a1c66a929919612f0635492e697732f2c5e28bc117723ca45d392998d521cd49735259a5ea2d3c0fe936d22132c346bcc36f158d2eee2fc8773057650d492c4b4f83fa35e45dd8be50d4216ac6208b4f2456442494c83a5291d4a662db83a7233d35e697a8d788cbf602c32f52978a5a50ca892c4952909434e869836f06f22b52869cd5d157535e60fe8bbb1af22f943508f4196120dbc5614d7997ca1a846bc8eb7962e0dbc5684d7997ca1a844d18d791d6e0e0c760929f2d4e569275bc5850e6a1e5c47e88851d6e0dbc5838b0f1b62507275bcac11592507c55e4d81858a0d1ca658745314135e62c2873517ca1a844d18d811af236c65838b0f078e2c0a6c0cd8111921e5c6cbc3871625360647f88b71af22b545879259157535e61b78d5d86da2ada5ddc9b103f9290e6a08dae83fb07f497a8a42971b2eec1b78cb69487290c3e38d5d06e20dec5c68ad5299a0e526aec7c7171a0e54a668d59962a) (ReplayFast.packedGroup 6 0x7ee78d817784e205dc0fd80671cc210346718e070172002c0ca87030df61b7c94f913d137e53b44d7834f1cba4d54a4c8e2284e305dc05c819500ce0efc33b85ff0cca09cc465895883f739a40bbc0b9001606542ff93dd02ee0bf43df88cb2c42074e1d3830c82ef005c00580b902ee19d430286030af20ea44868d3900e201ac25b41778c0a180c2bc9303121903ee1d38eb08173068c03387110bfe02e417e88cb251a03ec7308e071cce25fc72840fb81720bf433286fb0f0a232c384800b0e0626c494f870f0cda067ca9b80172c1202149e18711251e37749ca84191dba019c1df8e87106e00f402c87db0ffe0e9c70699d32ab2390a05cc00b002e1c0c38787110df615e4c1180b927ba003481d40b98e221bec38787033046002c00b93dd001a19dc38883690cda18043028e1d135e27ea006c7b92b71002e00b8dcd001658a40068ecd00ce17fc5258e0901f63844787400d9c9a002e05c801700ce0efc00596432c32155c0068231032a21241d482fd0f661efcce797811e4e256c04585ad089e03143fa8997015e02c412e94c2801b019c1df86770bfe19940ca827311960c341d38958801702e46e68837002e019c2ff86010c0a180c00581950fba07ec525839b121a389c2bc82fd0f7e232c950923b285a0bfc006831b11c23b544dd8d1280173734033819503f60e9c7068ea91d4e002c6e840b9817208c42ff860502ee58640cf951d03a61c44946867704e1284e0339669016e3922424d58b1b9505de05c8231002e19dc38885ff0c0a05dc1b4819f2a3a4a3461981d385fa1efcc8341778172005c33b87110bfe199430283690c7230cc946951d033d02e69ee99d5002e019c1df86010c0605dcb21819f0172212411788cb05fa02f43e385790a1e16842d18ab082331c2437d85ab289616b205cc19f0e2219b438786010c0a04640e980b9135e232cafc98b6817305dc38893dd033e19dc1b48e1d0aea1ecc05c495b9bd637e42dd8dfa8173590c00b87030cda1c3c33b86010c0a16ac2d68e2d0a4a0fa40e380b91e9e27ea0bbd3dd002e19d438786770e2205dc1b4819f142615bc4ad8e0b0f6615e2509c19f0cee1c441b48a290cda256c70587a50525256e0cf88498cee28a4336866504de21220bbd9d5002e1c440cf817711964a3407748cb80ce0efc3328605045e52b20bbc0670bfe02ec52581c681df17fc3008b6d16d22dac9588b210d4e57acbd64017a1d2005c07787030df605dcb2688cb032244f49ee87c5253d232e0bb80170cee296433686010c0a058cbeb83472bf20a520bbd3dd119605dc3e081a904621c442ff86052a3a4a346f748cb82ee06a49ee80ef0ba21f0441b80170b66019c01e83bf0e061c3c38485ff0c02181437d89e700220d644e68edd1b52323c465822f024626bc16c95f91dce1f6cb6387ff1c32340471a48cb802e279c0778359139a323c70e8931264505de0bb80ee8923019c2ff8a13148e0f1c5304017a1d203bc9ee85dd034a4f7407785d10f8a1f044ad964d17225884465801706b227345558491024e3bc25c8c6772c9a19b433286010c0a09bc5c68347024e57e40e98294955738b44c5cc8f1261256e9ee80ef0bba16cc72647ef9732019a077d0e91b9a16cc300860501de058cb268aab0fde042452c81931e4e04ac1a395f9294e4e54b25895a8fdf03bcb268aab227a262c2d986010c0a06949ee85c7171a0d1c09395f9294e373c9ca87030e1e180430180110a46385c3f78c8f00ae0ffc41c8ef0971b19dc388836906ed2aae4c580ef1b9a16cc3008605033a06442488347024e57e40e98ee72c96529c008895b9b9e256a248c6770e2209c61b48d5881df16cc03383bf0e061c3c38485ff0df603bc0fd93dd0f760204138822f024626bc1a781a9033e15cc2e393550a4612441ca839b0c6f019c1df8ed317d22cfa248c70f0e06148c991805100ae46b431b8c8f146109c69ee87bb01021f042d98dcd0fba20dc38885ff251a44f40d485730b8e09c45c38b91171a545c1bc8aab159109c66e69323008e015402b91ad04e24e5470a8f1081df20dc6e685b30c02181407789e7002212444d795f91dce385c0ca895a892303bc9ee87c10e224a3424882311bdf37bc6ac4e11a6ee386a6f7c711264653ac036928e892319dc332826f092201ac9918e1c81df4f743dd87c50f82019c6e685b30cee1c441b48e0b1c3a03bc7308e072c7a38f2077c83700b203bc1cd8e1081df03bc11882b5049e09f41418ee72c9637ba70ec711251a19dc332826f06ed382e33686770bfe180430289af2a3a27eeafc89fa9bdf019c01e87db2d8a20a47038e532cea39426eec31b1ce11fbe6e68067007a1fba6e7cedf1c39256e033803d2d8a398a0fdcdcd00ce398472f81fb1c0d1fbe3f7895b1cc13736033840b081a3bf2424d5370529003603383bf2cb24e540068dce906f59cc42447dd80ce01647978e611cbe07ee0058dca801b0134033803d0fb61f744cb883703f637bc0068e792d6237326e7c0671b9e3a4c748800b1c15256e033803d0fb61fbc4cb8efd1c96256c6ee4ecd80ce3c3c7808e1b0016377a722c40b0015389e0338f15081a019c78a8f0b1c42002c6f24ce380ce0efc67148e180ce0efc7668be91d9626ec4708e589c23019c7668e112c7a39126ffce511b9644a473346378c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164008801700ae014c005853b0b9e05da02cc0170022015c02a805300161c442ff8601033201643af92b9253a4f0470789b51372264c09a84f11d89016638186fb0ec6002c0cd80170bb654ec332801100de19dc2ff860504e607b433a40178022002c50193dd002238b402b8053001617544c54011802e002c5438010802f43a400b800b250e004200bc01100161c0c37d93728023002c0408017002201647458c8680b3004402c866517ca4c8c38882f500ce0efc2ff8ebf1e3239f4cd982dd26ca30e200bc059002e004602c80110ebe3c6a040c00b0022179ccdb866d0cca002c00885e70a8206d438186fb0c7a1b9c2e79411010214ec7128059263e4c8c7a78e31072a2fbc6988ed280b3002c00881690bb64cec005819b0332019c1df866d0cee1c442ff86650c0a09cc02c929d03e2383c372830d074603a4b1a8c0680b319dc33282730ebe232c33a4011802243a200bcebf07463aaa008c00b02ce004402c932301664cec0088059264602cc118800b1b9a16cc3e29933002e44f4b268ecc802f002c991866517ca005a059c6650cda1b9405990ff1e1e3c04b1d8eab02460e642da8ecf0f4a3c5a059c6650cee1eec05982731196121a059ce0b090d01660088f1a802f1c442ff86052a3a370c6ac40118016059c9ee85e12676002c9ee819b264606640c785e10cda19dc38886650dca09cc465928d06ee1e0c2ba80810e061c2494296d9027e01ec7b28eeb026e22d408c8f330c6e3d4c2868f048017002c07d835912c203ec05c871101de0bd4ce7824f0bfe1814a8e801700aa07ec02b8da900ce00f40238053002238ac3ed87ff016a014405981c7032601620e3c067007a004471587db132e284c1d28dd281df03ec05c801700aa07ec02b8da900ce00f40238053002238ac3ed87ff2b5a02d695c805700aa014c38885ff0c02321c17c8e0f132626d44dc84851d8a3b0c9ce8e1e802f005c05c80b4802f005c05c8193033a03bc6e481c71ec907ee0fd822504323a220fdcec3042e3a620e3c0fb01720a0c3ee40ef802e002c07d80b9092206740c99541257626fc0fd83331db24e5407789b1093e378c0e38067077e17fc1d283792c162b220e3c2fd0fba0e941418ebd1fe6417a077c017033a064c4df8b8c802f002c1ac80fb12c202e407d8c871c1e1c4403383bf0e0619dc33286010c0a596400b81a3248606a44f3824f21ea39f44e48e95002239fa00bc0b901f6321c707871105f2124400580ef13621f741418ff3181a3ba400b40ef892215e413880fb00161c4437d870f0e061814301890d30460d6405c8c871c1e0be424887850f72071c28580ef0fbb54f472c83971cad071e9918c870e220be40e380bb06ed1e163e387a50b4630348a9449180160d6405c80fb0a8615042ec84910f0a0a9cce747858e220bd4bcc80270212069415397c089230a9c92143598e061bec3b180b980161d7c78d80b900161d7cb26819d227a19d205cc0fb0e2217fc3028491251a54740d4800b0172175c1ac40b981720d6633286fb00161d7c3c280fb0bfe18143888491251a54743ee8359073d1f7603882708173002c3af80fb0bfe18143888491251a547437d87030a82170c05c467580ce17fc7918de522523a0a24fc4210bae5602248c0fb001605aca1695410ebe53ac33286fb0f0a019c1df85ff1c423a0ccf1936505c630e2243c6770cca09bc03383bf0bfe3aac78c8e7d3366470207dc00b01f61d7cce243598af209c48da819e85fb019c2ff8c172fbe300a07dc0fb1cd109c630286030af224340cf41d3aafe0ad20bbcdd70921048e6b180670bfe29fa00bc71105f2005a077c5af05063fca074cebd1d3e1b2c76140b981d2019c7348f0b1e42380c6f2840b0886127a005c00b21d102d67318059874a3afa00bce5f29463032005c5ff0016593402c8017032244f407793dc802f048c0d2812300b2002cb26801700ce0efc2ff866517ca02e40bb80b503a63944b0993af1591074e091800b0172005c02c866517ca05dc05a83a71d5505de33b871106d25934332826f0dbe02ec9818ef1024e3562091c00b00b20674b26913d27ba17fc077c1fb03a602d611886df2f150166005964d02c6005c03385ff0c021814301805902125f5c16c83472bf203bcb148191149600cc0448f011cfa377c74a8443016903be005819300b305dc0d281770016593403385ff00b2212489e81fb2c5a44a40914059a7ba05dc005964d002e17fc89e81fb00b21ecc3df8575134a03bc1a681271eca5e040e940efac9a44f40774059801659340bb805903f744f403385ff1bfd016600b81770016593489e80671b9a00f42ff86010c0a180c02c8b8d068e049cafc8a4b272a3d9401994a70112373c70b87db07360e9c4cb830d05063b2cb588dd482ef07ec0bb8e6283f73734005964d002e019c01e85ff00b205dcb148f0f1cfa3c640aa821f0c1229f4b624177833a002a091ce7b0b7639e205cc00b033a3c6a005c1771cc605dc0d48177106e002c05c805900ce00f41df87030e1e1c242ff86010c0a1bec4f38359139a3b743f781fb045e048c4d7951d05b257e4b23827083f7005c00580b902ee07ec4f383590cca2f94388928d1ab219d433b8711030a4c8c1b182fd00a21ee43d2848709690bf679985ab1e2d09c63ed87ff00ce3c3c70d95911c6d) (ReplayFast.packedGroup 6 0xcfcbbe82d116b22ca403b8b3b0b124ec444f88771562251a19fc5771695026608187bb020650341ac833f01322d2438d8b2716ae647459c433f96922c9c39f833f00ee1cfc59c8b570b120dec1be8ae5159a1ca44d08a4d16e90d6646986850e7e01dc9da85170af6321c1ac8e3f16310d6639f833f8416145a168c59b0e924ff4a3285f331d208769a084192dfa4dc4c2b420b8af6521a0dec33f04320c42081c5770ae6040c5b281030ae62d8c0de81030ae6180c354857316822c7cc0f88eb2492573ca758af4837b040c2b98b66820715cc2bb84ad0b8e177426d83f502062ca45a584c508522e0458a86a90d0e510c5ac838706de2eec567851b037a082c5be860b0e6619e447d92ed06da5ebc573865b058a0d1c38f942316ed06f61c384c50c0a2bfc47f88fd11f60b04438888525da212c1b6835d15ce05b410e885b16ed040e59a8c8727aa16cc644981f11d64924979869130c61c6c1ac87452ae6607c47988bb10e222dc47588f1258205b497998631286153c0818b11166e0dbc56581bd07823efc16883ef0a3d0f06bb581cb03be53e45b942d18066414408382d0837b02ec0658434820722149a6869108521c6c26285fb0e665bec46e8371012a06f40818173320620641e0889309c21394c7f81510a69153e1b88b0886b3153c1ac87432ef23b0497f8afb2bae51a4c0e876487eb15dc1fa8b290aee15cc26d83f516964f545c086a917822d64a7584c50c0a2bfc47e88fb21de210c9768b3b2f5e05b49398ae70e4653fc9cd93f516f90fd626d85730aee4f541fa864929d618da324d863258205b43778b5724e62b9432494eb15f91bbec0f88eb11e24b040b692f30d2210a4c31871b098a1bbca75981f11d649241ac854f2ef24cd457d46efa49217ec39987952df623741c182333009153ebbc8af287eb2c6ca758b4908522bc4bbc838911f651d497686ef0e3a153ccb08ad884171af4a3495d707ea082c3b2c4cf1de5136e19784ad8aee12b46198765165216cc5a58b81162a1aa4343836f09b653346ac44db962a0e1c1ca860515fe439c8ed8ed711fe23ec39b82c102aa21c497697832f5e136c3f494f097772eec92347658eca2cd61b88b028ecb1d94643981f11e621c4a43857b0be61224b8583c70d224bc43a287690ec20d2c1a4872728922cd23b2cc87182e618cc0f857b11e623ac2f9887124921224b8583c70eca32261b88b12990f0dc45834c338aee2e142568c0d86e22c5a256d4eb09592eee450890132a512b66068577095a2ca458d8637964e2bb41c48bba895b30342b98577085230cc2bd85f3091212b45a58637170223fc354868710e2228c368844508924b3c14e83c701562b3c123944516ed12b62bd85f30d2212242c58429095a4b04c0f816d11e623aca5c8871249211141e3876515fa19245724765aef22bcc57c8727270d12b62c68b49167e2bc45968743071212b4253876528ea1c7456c4c17a90e305a619cc0d0aee30cc92388a1120218dc2bb8c0d290e30ce5a58c17844a2d22606cb2b0aee2e145f4cb4d17d230261bd8ae897d36534a5c4bc58e863efc3844bbb8e3651d45764b998d5a50825c8ce2f1eb52e360e7805881f71c8c1c482b9098a03eca104ab187b20f74a358b7c9557091c36b4a7f92d22cc253ec47b316d296607594148a37163459d400b8016146a514c00b2409284e0058dae93f7002c86c49f580163bba281c00b0a05279e005938e93a3002c7fa432780160c9a4e7c00b24f5273600591769393002c87e49bf801648a2412c00b104926ee0058bc48dbb002c36e410b8016042a4dac00b181109e60058278865b002c19649af801639ba4d2c00b2b2d098e00582629327002c763498b801639aa145c00b0515075e00581d69257002c495497f80164cf24b8c00b139d13fe00584fe926f002c49b4139801604e24b3c00b12cd258600589d088eb002c23a495b801638ca12fc00b04bd2566005955e8dc7002c37148e180166662465c00b24c5212600597e4906f002cc8647ef8016639a3eec00b25b91e1600592de8e2b002cb8c471180166152387c00b2e951c260058dd88e07002cb50409d8016027213dc00b04f51bee005956688e7002c23942ef80160bba376c00b2d490ba600582e88dcf002cb6546d780161b5a28ec00b0a391b960058d568cff002ca6c46778016543a33ac00b2559144600585108a13002c284466d80164a52332c00b0cfd194e00587148ca3162c90e463d8b1a5d049d8460b962a182c5be463797021aa4302d5cf15fd180e1b88b0a8c034afcca945ff8cd619cc37044f18d72637208cc69b0482046224fcb590b162d92248c2c50669121e0058970890b002c16386dd1bc10d66bbc8aee868313748f843338dfe4cda197c23b16990c3663a92d086174adc23f42fda4b21ba217cc72117750b763db93b28167052405942718a7a019a089c7050225081635f8204844b4b5437688c8843b1c7c7e341fb86523caa0f8c49d0439071e394927682ef1c844fa41378e7a0c2a020c155008104d606b91b0824700ec64441198ef64d4207dc6530ca103be38f93e081d3101c19740b9853a430205ac589285102ce10b83408103101ca4c40678dee570202cc71f27b1005e07b842122350046aa293468017016400b801100d601c400587030e1e5244746995c80b3)) (q (ReplayFast.packedGroup 6 0x15d43318b6928ba2d7247bc7250f661cfc47b863925022d74590866328ba2da2519d0ff308527deab786a12d75236e3a1884890d70ae49a9465f8e4e1d0ca3585070ec115c69d8886b1ced152e14f8abc885f161cc1b88a114660e84503414187160b042fc871f11ba23f4969412d80862c842a5812d12422c742c285b30e6a10bc0a092d311fa223435486c70f1a510c2128b1b24fa52141ec8489290638ea2a5c12d12422c7a217c12d02822c744d8835314424b8468680431a2a1cd42c5879712021f5447d92ed11fa2234263854b3256152467d842f0a5a51f4983927d0b7a06bc080840502e6128443f881a825b2c0c0968a7f05b2050458e857113ee236cab7885b0aee26c46868d1d1a2a197c53c48db9362236a4fbca7f30fa15d4ab6869911b70dbc5d54571936233ea096cb0314fe2c74354812d0ae20dbc5d1987d19ee64ac53e457194fe050458e857113ee61f446d49f793ee1f04c7949f786de2e9a46dc73525a655bc2bb88da8ae32c7439a814125a623f44468a7f0b66161493e83d906de15c446d8b1d0e6a161496988fd111a49f41ec85b311f64bb44fb4571b0fa15d4ab68a630cc62b24b988635175104b658e873502824b4c47d92ed11fa223447f88a3160629fc3b78bb70ae22e8c2618043174e1614983927d025a0f64546857514c636045648b950bf21c7cca24a8d976e2e9c58e873513ef1e345d29967117e2e844fb94848ae31cd496988fb25da55bcc3e857711b633e467b992b117e15c467348db91f64bb426188db1a0e162cc9585490ae233aa46dc8fb25da0b64a42865f11b622fc212885b315a43aa46dc85b1a11197e47e888d0b0a1cd498384c3110a23ec3b785f90e3e236c160865e94ff0db458e81411362301c392873525a623ec976836f17124d2c5ff80431802300ccb388bf0ae22ff253ecce70ae2510a4fbc4250912520a305c16d190905061c48387160653ac57641118282044430549c58f6649b24e0c7b3318d260e0ee8bc48207040c5c1496987122ae24a1cbc7000e2f22121c2431891250606b84531305214633896848ecb1adc24140b5816a53ac3b2484b86f62b7457487bd8b162b6a3b2c3f50132176405a940922f9040e4a08b56816b15cc1fa80990a7602d400381030f7a1d945b38be916551d9616887648f7b2c0435487bd10a102d61fa80990ae614ec2e185d90a562bf4425807728ca02d2425cb4916c6212c5c149418b162d8a428cc5718d6247463441038ae60fd404c853b0b861764295810300ee51940038afd016b362c5b18b57167202d45bd410387ea026429d8573020630343b2871b0f7a3b04a3a41039706040c5b1884bb0c62d5a3decaf530c62bca3b2cb3f163608945a0471d8e7e145a32bc7c50bae195a1fac3f50a8615042eb87c5055a1ba2377c7450e520cb4ad24693a8ce31e205ac3dd016919b68f0865ba4ca29fc93289690b162cba1fac7c505f20fd42f98657896612c47a7876880370dec00d43f5a99a1714a7583f48ca344e48bd460ba94e576c94e46058d3619b217cc28b01321ef417c87290a1f1cfc3b042f98a1e026414597090b8a4b943de95c30ae615dc5a58b65276a44e457f84c516522d645738acf0e7a0be2301c37d156d143e04c828b0f7a5c242e2850e8a9f0dec56b420b84165c22287d3b507eb44e45c3428b8aee0a2c5c2828b0aee2d2c145857715fe15dc14583890e6e026436387c507ea1314c3084ad0e522a34437850f09563fc42f9857b1652508432b86ad1b662a8454d450f8a3633c45cc8d48895b1f141c486c7095a12ac7f885f30af62ca439b942101f6195c4e289c1153630e2256c3890a36131439b986119e203ec60843f5851615cc2bb8b6487833bcccaf803285f32ddc58a83c705f10a2e14580990f8a19bc1e085f3072a27dc38780a326910f0604c828b0f8a171489c89f6851702643e2857307ea17cc25584b309620a2c35c83c10d365d1415597532a8a29f21e0c603309a4fcc1e08a8d040a1da4951850f0dee29fc9018b4087834fcc3498a7f0c150a2e04c87c507ea17cc25884b3095615cc301984d05162a343a082050dfe1c5cbb78769220a4a8c28783830dee0f042568651240512b6932863716550f065a68b3f0c0a65e467a428b8d7219bc349854f07060f0434d82ab051629f4baa43c18cb631d41e084c530c2618c59743c1967e12b41e0465b969a499432d46938e86615caff821c8cb7521c32d46038d2e4fc4bcf878487eb02643e285730af617141fa91390c06182e30593f316821c6c1ae864987122bd2305c6930d222e921aed4b125fe0d721fac5c501321f141fa8603951a4eec37f86e904fa44121fac0990f8a171489c857b0ae6180c324865b07ea16c4305838311c90fd62bd859907e9196e1be8bae8c93082c301463786f60df45c98ac90e522932301c0990f8a171489c857b0ae6180c2d8860b07060f0430288508c17441437f93868c0b1a4497892d5115a318a301c0990f8a171489c857b0b32153c1c183c1095a21422a7d1050dfe136e3838760895b4b545a743f598ea51b21e0c37d17450d7639b8c7e86b35de4625433f8e4e1a7ca2d42d18e362502081c371196902662b9857701322d9404c81030f1a15cc5a0823b0ae60dc49da8b0a8133040c04c82d10f1a15dcbbe88d285a315dc5c0878d0aee) (q (ReplayFast.packedGroup 6 0x43542ef85db031e066c0cc919d1eb640341708151018d053675a98091be60b8c8bc897f223d031e84f80ff1eb6031c40098091be60b6417191791ab2447c117957b03dd031e3f588191669003e2d98153018e427c0ca8f5b0cae031c84f81ab0ae6003c82b9931029a53ac9aa414d80a6057ca7582f8818f054c2d9814d0fd23d6c2b98577033a403406380bd0356003c82b80532ede02642eb919501c257f416f82e322f2447c1178f42818f3d6c5608ac5159e2af4a9b981f290e3ebc47980c710e265ea0a6c16d0aee003c82b8053049e05348068e05020e0564a5396a725764aa4162905518dd0536127833d02a616cc0a695fc867b03640698f5b2a6e3eba0a6c0ff049e06c440e8815029a3d6ca9b8faf06e62cda0a6c11b02da06acbfb40c7829a350a007c6f92346003c8ca85d7233a17148d284ed21aa051c2d980b7201a03f4a548809103a06c403280c6816f064c0ce8b91213d003e00791a3033a3d6c00786f921aa03840a391a30b6606c440e881f1012265c19e96b1230a5adc8c683cb234a261405b43cba346064c2e1909f1a82467219ed1a3011a02de0c9909e801f1be486a80e12346051c2d98eb31d5e403407e833d1eb606c4b1f881d103e208c3f98809132e1ffc42b887f2c6259f468084c305fe1cf415c99170e461f94467888314163ebc02882f90a56138420584432be65ac405b958f094a003c34483cb30010cf680680fd0df2435407091a30b663acc7578965233a170c8d2897110aa57f440e89fd130a5974b1f87f309e613dc8c682b90e46106c3f2888309c257cc108833d22f205ac072883292e321648d149658df2435424491a30b6614ac2f9882710b3065484f48278a56403407e80e110aa20744fe963f0fe6139c277990b104e463237cc6f90f6a427c08091a30b92176c8d2919d09da21644058997102e22d4806896503363d6a4b2c10105c20234b34817306e6638a45ac199234520ce7e18fae904f5804a2b8faf060a5b4a410c18b20191ed60c791a28df3177c8d146f784ee463220bc1551eb603640d8882111264d648c6881d0fe6105c1d886f709ce515cb20844f20111bde7ad80d9008210548d34657942a3eba328c833103907be16c82e303de4abc88f464984320a348a4463788221014205919d231a461423b850728ad0c6607080d901a646547ad961f1f5d0886146822082a73ad40aa8153028e05348ce917920ae4034a5381072d4e0c8c18c86f90a0a194a305c195234515c6483854faf72416a078c41d2f3e3ad4078841d0e1e25c434b973c8a63028c3879536895b1a6c50940d181a2209c068958287eb288c7c643ed84d255ec779932a87d33d1c811435d85aa05f4a17434b8e524a2482a83218706182a10ec6990f6a5342105c37b043a082c574428b80e255aa105c20b0a9d0876670821d06f60dc45f8421d8e7e0e449c6404f8f8a14ecae18531270e1da437f87290516013c19086f7043a1ba42f58231116a063c1b2834a8643570c2e986e906420d2eced8b848643059ca75942c809f14ec3e2938705161da40b38b890e52013c190857b0b26174c374942d29d6006ca438650864314ec3e2938705161da439486ff0a621bdc10e86e90bd608c445a818f06ca44e41bb404f8a761f149c386fd0e862594298876917120a2c6fa804f0a3e0f644f8871709ce16cc190821d0dd219c48f6867b07d20fb499f834b0a3618dc5a5421d8a761f143b4828b02ce1d0c9c386fd1bea12c425584b31e9e35849dd821c869719c499f8b64864325942988b76809f16cc2c985d316ee2d9437e8df50dd219ec1f684010af61c5c2738b4b078e18dc02784ac851714ec3e287690e864e1c37e8df52b860d742fa828b06961ba42b880b50a620fd42c9857b170e2e2438b896516960c8415691ed09ce16cc1f6842307b22ddc31bc3c716ca491c256889f009a624455043218e2e139c2d983bf07ae0f5420b8401005600bc549932506423e8c5b284ad885213149239425113e2274438888509ca054429a889516ee1a344f99941088a112c06e82fa86bb15c41fa85930af62e1c5c4853b0e861f149c386fd1bea1da438b8965096212ccc2685c51e9e12b4348835d290e4bc496a950d18c50d763488f4f0c922d04c34835d040a4a8a256c5710b2614c45b2853b0f8a1da43a193870dfa37d425884b31e9e15c41fa87290a622bfc2568b4a8ae314ec3a187c5270e1bf46fa85ef0be6195c57d43f58a761d0c3e293870dfa37d429895c307ea15c425985f5016a2e121fac53b0e861f149c386fd1bea14c4ae184b10bea0fd45c245718b2615ec5c38b890a761d0c3e293870dfa37d43b487290a622594ae18f4f05f217d424486371b4e35c46dd85711a9d18de5a68ce12ede18da5c4c7c5270e1ca4298854f16510fa62cc83e932d12e1e3e284ab27312dce03281b0967f4a0c0df92bd2e612cde0488172966b4a449d04b199f4e0c247c74b018d824b14b9f993895f70be42f749b397ea2fc45f689b317d5211657d884501e6670a57dc5d30dc12b6e9e3832c95630be42f64a8d80a64f42243d81b090e50c253fc4291b1a08ccbd84a7dad6e3e6c29e8520889b23c444288f310e222dc26286910e360f1ca7c93211c265c2ca7884e1043e104c2264a6394c62d0a53cc3831e75298e3d98b210e4a1cfcb7c86392502) (ReplayFast.packedGroup 6 0x1eb417282db16f6187c46e409180ca1ba48d38327018a415c0258041233a05ac01e8f5b01b2054c00785452afe16a420f841b07d61d5c8c28b7b3132048c6ed911f06362cfa03ac0fd0262638c40583790c890196020919d0006427c8d18193201a108401e8f5b01b200dc0a981ab00ca3ebc02880a101d65cac13b91a5231a01d482b80fd09ea58c440781ef010e05ac4834075835601d2032c1ab00ca415c03ac0c5120d019601e8f5b011601048ce8003213e468c0c9900d01b2054c00780fd00ca139c09898e31016265c1bc80ae80cb10840d5839f120d00f68d188590007000c19380c520ae04040258041233a05ac05b806502a6003c8d3815b007a0e7c27389fd0262203c3fc82fb223e08bc0728faf0122551c6a395390a8e404403a91a4807b02dc1938041233a056c8d38003018a415c02591a300ca054c20f841b230a463401e819d201a137c26c80d31f5e5514227905b0c920a340348bb92291034e020919d083e461401e841b231a10848ca80c520ae0404025833900ca054c7598eaf067a1fecb468453073613e43fb829910c60b0cb458840818b01048ce8eb501a502de020919d001e3ad47ad80f902ca03c482b80b722f204bc0628544825f01048ce84010842465469991a6816f3ad4020919d01f203c482b81011eb6054c0a780850802108420d80b7232a469c0979593043e086417f911f167e45220a7c041233a003c062839e81f305b40d5819e81a7057c3ab875d15b620dc2828958818b04040a984e7016e04c2032c041233a003c75a8064800701048ce800f1d6a000c032c0e101b2034c8ca8f5b1f5e10840324003a346000c0ce8eb50082467400180f120ae04047ad80b7018a2c6a078c1652d4e529c08392bb255214144dd40c5808246740018165001e0314b18919509ce30f205bc0b7101503167ad892d1252003c5a180c51f5e017c020919d000605940a981ab0912124c24a80f9029e2d2477a8086818b000c00780c5232a2d0c58d84950dd22d22062c041233a05940b6800f08424ce4b87970d234a55fc5a192f924b62d342c08b40800701048ce8153001e3ad4806803901fe5564b1f87fd1006205400191a513d616e47d7919500a203ac210970d08da46340328f5b011a05d42be81ef2aaa021c0af905680cb14c4b044003a01a03fcaac87fd0fe6202440a8803007201948ca80c50442000c0488faf0c6e3b94078905a844301048ce8153001e05cc0ba854700ea3ebc2d48477231a322c18c835520ae27844bb952904410c661c2917f01e319248d340c580824674273850b2aaa415a03ac041233a003cb4680c5231a113cb8840658082467400784212e1e0cac7d7404180ea40341e5909f064e010418c81ab1d6a0194afe963d033e0b641719185223e03c47a291950e4e209c09c905680cb0f2c03a81ab0b76465403280f1033d01961e5909f20b601d480680ff064e010418c852b230a642c206955709ce54a403290570112024427786f71f5d0f2e305832700ea06ac0d480410aae01d4806840b232a0f2c2038b3307ed102e7ad8075201a01042dd8e4520b64614bdc841720ad101e020855700ea4034295800f07960fdc16c854f20ae5554c8584791e890fde03a900d31c6153c82b43cb801e139ccc185a920ae11a4277918c80eb01d41fb909e80eb468c0a981ab001e0f2c0ce8f5b0fd201d420382ed120d101e3f4837915bd0f2e2dd91950356067420389071eb6416c1e582ed20ae09b403a81012cd62b043f5852d1fcd101e0ce8f5b20b6054c0d5890702c60f2c82b8101080e0d4c9d08819103620343f6812f2cd60bfc4af8074880f06746ac9281309a25ec8c2826d00ea35746d843f78326468a05bc997102e02da1e5c1072dbd0c9e0d58906816f036459a40658082003c07f95590ffa1fcc40a81750a8e16a4227846f2a5e3eba020c04109ce469427690572d4e13a48c685b70a5606ac0328f5b081e427ccc1890680cb46942db81530082139c274918d00ca06c440f87ff09da415cb53900d0a56182c84f83cb2ab1019607080d3232a45d47d74041a34a16dc0a98065231a101c020853501c20364069888f232a3d6c7d7885f01e255148c2844f102101968d285b72346054c0d583f7016e415c0328571213d01960078b5102a60fdc05b90570a2a0c9c806852b01fe103c7ad840b00ca03849bc919501e2642a205c52b001e2d440a983f7016e415c28a8327201a03fc205440fa01a03fc06c840bac7e0f2eb5b990a864f003c75a94a70326381433b8327213e562458640b7816e0f2a1fbc8131012225c40e8b730a690f2e461900c86ab051ca99433d867a106c8c6433d8122108420f9195230a5a341d6941a860b3ebc22784692a5e0c148ca42fd89da16d4a5e41ef84223bb48d340f1801e52bcb0886b701e1056e8d3800f0826103c2049195230a4634a57961107620bf20a7c0d9042201f4042800f0f9e564c3f991952d56113c25b414d8186415c08080fd1042427a061c0c30f6a427a061c15b001e56ac0618e4700fe56bc8ca81ef116a403475a96d9125645e40a780cf1f5e54bc3fb8801029907be7d7844f08ae54548d296e10a320fda061c00f2b563ebc8bf88b5201a056c00781b7019e03b47ad808b0f6a427c07f835502e6206c3fc80c282b309b482790b92185003e8d18577001e)))) (q (q (ReplayFast.packedGroup 6 0x7be2da919e83db02f4681929d230209aa0edc72922b2194a0bac02922b2340c0ed415f8c6a4c620add3032359054e24a92ce829f1aac213848d08bd053634886b10b0e500c479887110ee49d40e893ce802308f415580112e8904ce34d82ab316e06fc1374131a94e069a097ccff0ec1047e1c38bd0821f160444f88ff0f22152207cc0990bd903963a88df51195036604e883881a703b40db40d1913e23fc46a40c7867e5592062c7b30f5d030e2d08006816f030c05b89b116d902de06180b714c62dc205bc0c501861c9405b8b0d070e1aa496888ff06de2b1c350934b16862d745908a7f06da2da442d8ade818b02dc5868d790186031c5b8873316d61acc5b6873715ee1cd45a88731018a1c949a58b4316ba2c845dd930d30b5031e53180c2818b030c05b985d0f6629e2061cb6f016e0dc458640b7968602dc47b80c6816f2d0c5b880d116da2c8406180b711422404bbc80c4818724e45b880d116da030c9708b5d16861c945908bc116a21d0c26286a92af649cc82a8adf05aa0b343918af706f2517c563985b0d423bcc4ad40d193622dbc068837b29722b7a068c18516ba05b44d88b6f16864b0459040c796de60ec1bd8ade81871e3406180c5a9d62bda061cb7116de0b445a140b782da0614bd78b5c8123326c9574075821e5232032c51d0a4d013603a8f9f009a066c7eb404d80ea3e7c0618f2d00ca3ed402b8fc500aa3e9c0298f8f00da3dfc0488fa1009a02dc9e092811fba18844af97e113720dec55140b7804a01c41e98f7f00a63e3c16c8d01100622bc02a8fa701223e840328fb505ce051403a8f9f00ae3f14037805f0c0e52ec7ee82190c4210249bd8641000602863639932809b014c7c780551f4e3cb40488fa100ea3e7c035802300de013416c80a1049e096c0f6800327e20ad2026c0531f1e01547d380911f4201349e040a180ae3f147e0840300a63e3c0a28f2d1a021ff4401880710be1fb444b80d101423f4c27784dd0a65028602b8fc500aa3e9cb4c844f2d163f72048c25d13c901360298f8f004601bc303804d1f4230940f54075804601bc03a80911f4207ac9e0828b1849024603a80531f1e051c02b8fc500aa3e9c036806f0076084c0508fc1012256b47bf89e500c6093c401949f19163f32048c0551f4e01d40298f8f1e5a09744f28090814301547d382130076014c7c7814700ae3f1402f840301423cb4183825d0fb627944cb8f7f1fae59ac0c98f94814302847bf80752b59028602a8fa700a63e3c036806b00de01c4062407580aa3e9c0298f8f00da01ac037807101423dfc03a830701be000c05b8fa1018b2794127929a816f007c8a6407585b2014c7c780a11efe34044018039028e01d2050c2d900a63e3c0a380651f6a015c7e280551f4e009403882ed1f4202dc0508f2d04ba39fc20183cf1f8102de18380a1833a3f5a03ac0571f8a01547d3921b1fb9019602a80531f1e2c6403a80a1016e01947bf40b7816e030e0cc8fd6816f0e947cf40b38746000a03ac07501430b64ad682df1efd01d603a80a100a63e3c02a8fa700ea02dc42380b2816f015c7e28fcd080a01540298b1912163e3c27a8fdb09de3f4c7d382170292017c645931d1f3e173c4ed849713a502867e680571f8a014c02a83391f1e13d47ed84ef1fa63e9c10b81490e8a02cc19a8847058a24246458f9f0b9e280a048d5ad1efd01d602b8fc500a63e3c2778fd300e201b427384f51e263f6a032d5090265018e1718d00809b0974171806280830de41bd8ace807b19c4cb4400f809a509a001d1a3000643540619057007a467403a84ef231a01948d2818f213e003c05080910fe9003e00190d503363d6c0c7909f011a030c82b803d233a01d4277918d09ce01948d28041201a05340a5800f0b52515c2a3990b02ea5b8c09040a188ee0c12048c00321aa066c7ad818f213e0104806814d007a46743ff8817023e0db49d040758082403400190d5029a030c82b800f1186638c40591a3031e265c3ff88170336427c7ad8df3274245e41b9813f27223eba032c041201a00f48ce800321aa030c82b800f09da230c40591a30ffe063c84f8df305fa45e494391948083000c45a90d4807b000c86a8169001e56bc8d1800321aa066c7ad818f213e0664806803d22f237cc40187ed0ffa20540a682e1166900f600190d52346066c0c780c320ae003c0cc900d028a05a494295af2d5a033c8ca86e9018e4a0431c927f308238ecb9484e70a0e47ca001c32700ca465401e8f5b01b2000c84f8153001e468c0c9900d018a415c0208557234a16e40d881850aea207c5868b6f0ffe0dd46804041864e468c062905700824674001909f032640340b58065232a00f47ad80d902a6003c03a85b90362194477a853d16da001c7994075864e468c062905700824674001909f032640340b5803d1eb603640a9800f234a02840488075000e06c429e8650814301948ca8327008246748d38413018a415c001909f0326403401e8f5b01b200dc0a9800f0b5616b42738507089e230c8c69001101e3ebc776864920b501d619391a3018a415c020919d0006427c0c9900d00ca465401e8f5b02a6024424a800709ce01d2048c065064e468c020919d234a1ba48d380c520ae000c84f8193201a3acc7578b4916c61314a60889d0122139c28398e3231a) (ReplayFast.packedGroup 6 0x1c4b518061061644e41b7890e86170e4448f42a380a2013402b805522be114c8b2413788a618848b240a780c2015c02a8051007e029c23f847d244228f2053c061014e014402b830a814f1e34053813713620a8a09bc0a726fe290402780a700ae00fc9bf93cd144a0e0c030866f004a01c437481370ce215cc18c83cf2a0104de3588a772842295a053c78d00c2029c02785b1009e015c01f8383026e23ec3e9802500e215cc1e793f128e64844530935f151d0c66035801f017e0a144e440a78f1a029c2d64137a64e499c51e40a78706015c01f857b00da01ac012805100de01c41e793f1014e255c2aa98db0b5e28ec29596a3125a1c6c491930528aa28f2053ca8b15022d0c7aa871b25fd018603080a7026e0c643be87c70af6015c01f806d00d601bc03896a3128a4c9c47d87d328e60df449e890f2b660dec48b4319826e029c030805700a20c646f485a10f72252405b89271262219c496431980c204dc2bd8935125a521c49143038af2255a17fc36b31b5039600f802507be039209bc2ff12a21ecc09b80a7155e2a0c18c8a75144229545e88389070e277ca758a00826f029c05b87b3060604da193c8cd31ad04de09b8304863315d44ab4137826e1c94035805700aa01440378319056a20ba18cd34b12461aa449a8429021e1a1c02b805110e2228c22498d701560a74a264137814e04dc0304303892a248a17fc0a700c21efc3dc82a394ae2ad402b803f15462a142bd82a314d215ec02b803f15464c9c47f88710d5a1ccc0128071144a0f3cc8993f114ee2a542cf98f914810a8e99388fd111a1ab402b80510a5a218452098db084a10cca218a76826f255c2ba85ac814f018405382ff0baa17343e087c512922544342857b264e23ec3e988ff114622ec45b86ad026e188c23398d50d9e2edc20282a311be5f74181831910b651cc50e43198af625bc4b9859306550c0e1bd899c85470a8c14e837b00ae015402983032ed20e9c73f903f029632c2181c05700aa01444178326826f15ec1bd873300da01ac03780710c6a04dc1938595073e0c0c528946d14dd0c0e394805100ae2a7c0128071079e49a209bc6350af60dec34281370632164c1aa8303073f267411289aa8607216c181435580da01ac037807114a238fc53743038d0a0c0c195ce3f06fa25e2193c37b133e28e442d837d12d50c661bd89a714c2216c1be8972826f18d4993837b11fe21dc1ee8947133a603409b885b143904de99388ff11764b241ee88fd026e0c0e1be896e826f04dc1be895c85ff1eec17f40a784422512030c0a70f76014402b847f124e029c03080b70d76015c49a89451b8e24c42c183dd240e123c3dc894880c301842bf80b680c3029c35d806100ae0c0c18c832b091e481c808832714a50caeb848aa914aa1c6c71f864f21661a049ad8a908633018405383190606015c029852b0a420cac3dc8a668657015c029852b0a42029c35d8a65091e481c193c32b064d0c66181805100ae014c1fa84e70632123c00389ff240d0c6618184c709ce1aec9d2889d111a1ee454e83dd0e720c6427d4303950a5c245a1893b1505029e0308355014e2544181839f07961bacc318b428797162454584e700da015c02880710a8a2e6c52d439f86060184053895106aa0e7c5458a6b0afe2a342958a5b0e36193c859991f15320efc553439f80c2029c4a88355073e015cccf8a67148e00fca30873314c90e7e053806106aa25442c6805700aa014c54692ef0e861d7cb9a995d09821c4c92b83350e6e1ccc4ee430380c2029c4a8835500ae014c181972714d64bcc58e430380c2029c4a882ff30c624b2053c06112a224b41aa806d00ae0144038871b014e16cc1cf8a7b0b0e0c0c52e854517350c0e02b805500a62a343a1875f32ba5cd419384c10e2629cca4790df065627648ae8303236d0e7eb8e839f0b0e160c535439f80e201b42d9854500ae01447e7852d1261029e1aa80a7151629b4b8e8a5f25b623ec3e9981f1431029e1aa893500ae01442b980a686ab014402b833d88fe249a183ca312e3a28d2030c061060d0cae02a80510c423e942299162864f015c02892131fb2114c91243078f660c16036806b00de01c4b5142218e8218ca030c7c100a2015c23f805300c228bc51b87bf147e1aa41828521044214b45184305946e28bc02b80550e8e5cd4b8e8a3d146a444c506422180a2015c23f80530a4228c42c2943d243101863df805700aa0094028805300e21c941828221060e5c743a18a8d32ba14ac3af84c10e260cd41e780612832292c19389d721de2922193c327142e0f1c5384327b07e43bc4e9430780a2015c02983f500da01c42a28fcf060e0c642478fc9240e13bc22c8a4712e64d2c52e8b1d021e10bc9b0430792fa2d0c52f934b0e6a18f45364221860a01ac02b805300de093c15a8221060e14ac2908327053e2a0a193c29f0633299c2968a54860f01ac037824f056a0c14110805700aa01447e78747053e5cd4b8e8a8314aa2deccce8a74860b161c2c7858d14be5c74536422180ae0144110918a85ff08ec52d42fd868e1242172c5ad25fa16aa170d04f2172120a168cb670aea2e12161c69131de566a14cc6ab31b10a2e39f87b3299d09de39f87b329dd029e053999484d7069431681a884433eb42299190842f0adc15c93a30ca5)) (q (ReplayFast.packedGroup 6 0x12f202ac15b027600943c6805500a23a6a0adc23d0276056c502836f130d056e09d837d06e2258a09dc023297104de81a910e812701ac038809280df003c0358071012655b2011c137126a003c011813b0b9617142e8857b02da0094036806b00de01c4807877b008e24c42cc89272e86228407294e100862542072c05700a62a4c1c1838901ca246a09dc0230af605b4012878d00aa04dc49a82e5128a4c9c47d92ed0a9a10a44914137830a247c1b8895106da0dbc48b987d121d01863af90d0804700943c6806b00aa0144037802307060e241c3830b1236247c148974d0569008e012878d00da01ac02b805500de01c40308935030a008c09b8395248204ec4a2916b241e18849194023801e01ac03885730aba008c25b413780ae014402991dd20c2472c7db84f508b624c492e892680c305b40128061016e3214496406180ae014c030972712610186012800f0e6a131c46098610d52249c2558948804b0c1401287bb0f72003c0358071097a056c36087a5026d00960308305001e0094035807100ee12e209bc05500a201bc148829b047a5e2a012d39f026e003c25587770042007c012843b03122aac02a805107220a4209bc00f003e5c242e985c5034a5dbcb8d40d78e521d82058c74505f9029e035807103fe1e24049cf5909710186007806b00e20c1425b806100ae01449fe8de90af21d1c13b40618d76015c02a91611289011e02b80531aa1008e03580711a7212fa007c023060a0184053800f24da2542007c00f008e008c3be8302801f248c0238061001e252402b8051014e024c5ce86870d5201b4035805700aa01bc0388a37092a459490480b1053a1b4446692492ef2275409d9241264e28f2058c6a900aa01448888291147a0e0c3ca86212b39024e053824f00c2003c4a4868700a2013402b847d0546109c246857b1e12024c058931281271aa43b788cf119a231c924809303765de4ca9932704060e1c41a87e28163018402b8051008e280c1d390f6814f0184007894900a20134035805700aa007c03782b5017e000c14f882f12d60744058404780460c144918061001e008c06b8949026e46b405380470af60e0c112995311f61f4cc0f8a48826f018400780231292035c09b864b124d04de2b9813700ae01445168a5b14f6521c2bd847f08fa291209bc57302de088409b416f8ae61ccc49a868525e205bc112946d142105be02b80510af60cf209bc05700a2287c539822525e615ec23f8a3c81af25240b780d70aee15cc55a8a2514ae29dc09b829d02e104de02b805500a244444178aa314821ccc31e40d782de2524028804d00ae015406b9843144a1a1c0b8829d222220bc1488aa314820e0c3ca848d11fe482445181372fb905c6354805700a205c4520847d262615ec46692492b9e4c9c4f19241154505c68d680a7008e15ec53b83831776295a0b7c94900d6007c012806f00e20ad405f8003053e152c4c3857728720f4ca8040d781ae610c55a40d780d601bc15a898f053e000a058c05700a23db47b940a78b2a46b2023c05700a20dacb924023801e018402380231292504c0588a03014d02c62d28926814f001c05b86bb00ae015402890b5124e251449886c10b4612043538935084a248c45f882f113e0a7460f404780c2003c01180a71292014402b847d140643dc19582a30d76011c010801f016e123c9048905128a247c1ee83db1262371c7cc88d3126a42ac48d817102de07e44aa40238046249c4a480b11262029c003891f01ae1e0c1b8895081af1aec4a283dd0be615ec2cb8935274a4ffc49140b180ae014c2cd9726814f0e441b590970e21008e2ce91ac801f029c18c800f276e015c02882ff148a0dac84b8785070e27ba007c0a7276e0c64053805700a2003c17f8a44801f0c6405386c700c2015c012805100e201348ea91cd080a003c80a83ad073e0f3c8e4400f801e0b64053806123aa015c8e68051009a035c02a915700a6419401c81451a02200c90d91e2801f029c03091d500ae47342028051009a035c02a915700a641940dc83190d8e011c011806f06aa5d24ad690150072051400784a121ba21ec10a8213132e000c89680b103d609947b3400f80ae47340299065080a014402680d7109e4784363800f0fee21f4a9784a3214639548ef855714e6537c4d5400f80a641940a2803900aa455c00791e2875b035c250887910f61fcc4cb952f0162428c0c88f6686ab009403893c1225a0d541e991c886ab01548ab82130076015c8e68051009a014c8328047075a0d54ad69014873f110c8ef819d1ecd0d5620280d7028a2d4c03490dd0e3621a498283e083730c6405386c700c201b402b8055008e0084012805100a601c402683550d3253449db928102564f041e99005073e41948ea9157239a405489691c901ae101407e81450372084c1d687e100d21f6c86e87cb10d210f41e3844101260f8433c8a98873f0d549db869900ae01441b5878531b627bc1c38a4486ab014402b82ff14810cae028804d00ae014c1954319814e018418c432bb25a41ca18cc051009a015c18393b7061701b4035806f00e25a8c1b590970f0a0e1c48f4307a3aa114c8e642fd80aa014c17e40a780c2015c02880a70af611fc23e9709148a0c2c51b85810b0a0c1a185c57b2e12291402783c8814f029c036806b00de) (q (ReplayFast.packedGroup 6 0x2cac28386a1138a06bc0638505167a142e24a84290d5660dc15f889e8a0b141c4e281af15d249b4c568505018e125434384c50d422f944e285470d8e1dd496681df00d6142c055973b033623bc865857b0eaa25841b6941914fa51e2285c0c7092a1a1c21486a1138a532414e9419077e5adc222946b10e6235c82c98d68a0f27140d78b4c8a0b3e2ca0c44fb8cea1bec0cf44f985c6384a26fd8372cf20a62249c6a1138a32e466c823b31bd10b631a8096806b1a1c35494430b0212545e88034857f228c4388687089210b436841af857e0e1c27d849309f249b43e080c70d52093c26f98ad084a510c2828b1b16861a1c2c08035940e514492f81af006914161c384c5016e16049288a0689bf0e1c27c926d0f82031c354878d09be04b469684291776510c1b68c1489bf0e1c063824f09ce137c58d8b4308521a1c72d8581140e00d42de85c1035f22844398155082a14cc0d7854d303217f444844df870e02dc5e88a0706da228426f44fb857e49b43e080c709f6125405b44fb86da2b5a27ccb1f047a2d04350926d0f82031c354868709f2125427d88ff10e2228c25e98d7053a53240559275088e11241df8425184a62b469b44fb8d5257bc3c683870f2a1e647148af51e664c345b044f9a4da1f041b68c26857f124c58586a124da1f0406386a9057e2c6c5a184290d0e125408788711146112422ed8d7085b02ac14e94c8857f13e493687c1018e0afc216863d0e66117458842bf89f213ec06386a9266a0afc58844fb8d4249b43e080c70d5204b421492472886227c65e8a7f08fa32fa22ec4c50d524efc3d8854911424bb4216889f11ae21d431e845f08ba1bc439b83d909f6490462144fb8d0e23bc9898251132910b63d893bf19223294087938929ca329a15fc4c50bf61ccc99392e711fa23ec4f489ed17d63a5c97682bd057e5304216854889f349b43e084f78b0202da063c043018d13ce13e826e818f031c05b44d983121362196c99b0b5a4342191c2c50e525a9c1968323253913b6a69819d2e89031e4d880c689bf619c5fe44d98ea226ea25ec3c7116e21c4a7c926f088d12960968d2689431a8451940c7818e2d8c249c7252695031e0638b49138a2c9c2628b830b022f44c5f8bef11422404993957316f5031e5a486a10eea09044e28c13092605b40ca93ed04ea08b459397af114224045c1858117a24c9c1c18b7b28f651c43a080c6892727141208b492eba49541b48383059a2bf42498d270cb2301a249cbd11705124633a812a867f1d0419f44819fc6132c46d87ef05920fbc101447d88521254a72447983ce5582237c7b32df111b691e85d511a511a62e385dd0bc2176407c41ed83da119e4d88b4883db07b44e08ac108b745541b78b0683db3d243a487b328264bdc39284e70eee4dac596848f0d8e16cc09c807b1ad612f483d9555203a19d4c16400f801e07b20edc00f03b505d6007817481f3003c07c434b801e0d2a1f6c00f07d911660078ab088a7003c57d4243801e090a1e0c00f0781110e0078bc485f3003c17c4099801e0262220c00f130502d600780b48233003c08c4017801e005a21ec00f0a7d10be007874c8857003c9f14417801e23e2207c00f315510360078d168817003c68141fd801e07f2156c00f0559101e007914a854f003c15341fb801e07ea201c00f105505fe007817e87ef003cab143f5801e51221f4c00f1c71029600780a487c3003c75c43df801e1a3a1edc00f26350f4e007872e8797003c97a43c9801e4b921d6c00f0fb90936007824c873f003c96c436b801e37021aac00f25250cf6007928a8657003c9444319801e3e420e3c00f038d0c2e0079272860b003c9294303801e3eea17fc00f23dd0bf600791ea85cb003c8f242a3801e3be214dc00f2365099600791588443003c88d4213801e43b2101c00f121907e60078e8e83d7003c83841bb801e418a0dcc00f20a906b600790168313003c7df4171801e3ef20b7c00f1ec5056e0078f608277003c7a740e5801e3d0a053c00f0e01024e007867a810f003c4744071801e3c92037c00f1e3d01ae0078ef280af003c4714033801e00ca02ac00f010d014e02991d90b76474a029c5b7239d014602a805131c6014a02ac3e91ff9014e82085bb20f5014681198e321050136a0784951131011e29781ad0b7d009635488308047051c0aa908280431614c918f06803f1a0c366400f804224c400f8055004a003c03580230af6172c2e285990b2624b449a892712a210ac9268f1d01c9008e028800f00aa01ac02680210b66008c02b80530a4217942eb90af221a55e4844401f80aa003c023801f00d7178c2e88a8c808f0084498401f80aa003c2bb80470d32007c2e98092808f637c02a4021801e015402380250042163c02a800f00d601bc2eb923480d70094010805525b623ec3e9892d089e003c035807109721f0c4a8981f124501be02b805300db48c4cc492148043249c09d8055004a00842bb816e8043015400784ab02b6008c036802102e201bc09581a300aa003c2f480a682e304ec012816f92a224b4c31893482b7015400780478ba2172c2e28046803f0154011800f00da008400f98f3308604acb8d81a08277015401185732ffe249a02ac055001e26c498140b1a4f21e4a02ac95106f6245c05880550d72003c03580710d8a) (ReplayFast.packedGroup 6 0x1cdc3998c4318b2317c1c39335140e451c62a41e58ede2c6c0f28c591926050468441e58176160446488fb25da07942a4816d084a09ecb7341e38482529409ec1810881003e0d7987d138a1a84ab685771e66003a092d8f101de01642968d7a816317e45a18cd91906360cc5394f90e3e1dcc39e82c12869003e0d7805303d2072c06386a12ada15dc4e294e330fa0d0409e81e30b7a22a445392ed2492003c09286a901624c24c9186f327ee31c2092c00f0d42031c0d7987d2ada15dc4e294e300a6072c0f48341027a078c2de88a925da22ac45b81f702490fb65a0940f1ab507de0d7805303d2070c0e586a129a22714c3e87750eaa1b7426082cb27ee4fa2007c6a1018e06bcc3e956d0aee2714a718053039607a41a0813d03c616f445588a3024a1dd4096834f1a42003c34186cd1a45078e09e86a1018e06bcc3e94d12ada15dc4e286c729c6014c0e581e9068204943af81e30e520b643ba8495093a126c0968755069e4f9c5138a2b1a422694007954f1a4618d48409169204234040a281f72915003e1f586bd001e0a9ca6443818e3e501c270413d8d42031c0d7987d2ada15dc4e294e300a6072c0f48341070204f21a0cb43097e12843438341085265041f64381892a0e0209ec1af0d4255b42bb987d138a16ac09e43419b32364463d871f0c224ca4a8642cb818e1a1c0d781dd30fa1ca43ba82cb168104f6092844f0d4206bca68956d0aee1d7c02981e90386078c4e2987d0e520b64063877529c61d541a786dd134a04f42318b3f08d612841a0901f245e41fc8b38d0110062194b45920c89432d0c25084be88d7049435081af29a2014c0f194e30eaa07a40e187750dba031c16c872930fa55b42bb834f027a118c59f934f2d0226943af91f7240241a48f4915b068213bc3108d7e88c711ac23194c489430f1c2508d90897f04b468c44a1878e10a41f6cdab325235f21a0c1af00a607a40e186a129a21dd436e968109820d3ca7187290eaa269409281dd138a61f406383810d0e0d0480c82cb168214b41e38d74868306bc4e2838130fa0b641a08b410a5a1374c71906887032c6c096852d1a090d0626081af0e52031c3ba868705974fdc477930f0156229c2e081ab09f610aa09ed68109821dd44d2875f2036486483b91ed23e20b2c68080fd09ba1ff4aab8b411636202400e8687035623bc09e80ab09f5049635081af29a255b42bb875f00a607a40e181cb138a61f416c80c70d8e093c3be8775096a34b42d38265203648640a8834116822c6c0928687100a21341c0835329c61b74bb984c127be51fc47780ab04f2532209ec13d09aa0ee483b8981240d0d062d38d2d09ba47c4b4086dc85972d0c3af86dd24325a041a042659a5a1b1c52190eb025a12542468b43328234d2029c1e3138a1a840d7956d0aee5344c3e80c70d8e1dd494682cb27560b14164875f069e08f41378275054e02ac05d819b04ca10ac0298a430a1a0fb4696995311fe21c427c405380a602da1f6c3e50b5a4a92029c6c7096a0fb469685a721f60e54760805287db1c4c38383e5126e14920f1c1af03c60fb41a682f287db06bc350956d03c6067411e8274835f27140d741e5a98215342148b1a835f010c0d7835d07da55ec0f2842b80d662b20f2c1af06ba0fb4abd80c70d8e1284936878129d651dc25f80bb0066066c055925507061c4c38381e51242266c2d6995311fe23ec43892ed08564b8c27c8e811f62507486844f9825a1a1c05b957d24ea6064598442b835e1a843ba829d04f210941db8f5d085512fe0d7925507061c4c383957b03ca09041ae8921018e1a843ba93ed04ea0a7411682a904f21094035899b0b5a654c47f88fb25da10ac21e8487085d10ae45180c70d5206bc49086a1025a635c15f848d168634d4a408d2e87db031c36384a1035e53ac0f2835d12421a843ba816d030206549f683ed08564c940d787750d42031c490835d03ca53ac36384a102da06549f683ed085616b44cd824f09271b1c25a80b72afa3dc40e88fc887db0a74354824f070609e421280b707da2c7c216caf5154a635a1f6cc85006a2c6a0f2d26d018e1b1c0d784f90942079412089210d421dd41f681cb256a12fca3d836902da06549f68279050a109421684930a0a125459544939a1e12546cc442d84820da40b697ab09262d0461d8d0f1b3e10b46d044bf83ca06bc1f68f45018e1b1c27c84a10f020d743ba870705a655940e1808500fa08b425f93ed0ece02ec0cd957f006637b452190ca87db031c36384f9035e128412089210d425d4c13a8195033a0d741f68a43096a266c2d6913715d1147625384230b9a11fa282cb431b5637f468c4493969a2cac6fe8b7883cb06bca75849303ca2caa249c9a30aee02da0f2cae9035e031c24a8505134615dc3638921092612d44cd85ad03ca46ec16f901b033230820f2c1af1242268c2bb85ad1336031c36384b5092a079494087750ebe24dca239219283241dc80d96b708fa481c44f9247010114160d7892116cd124e0d7835d315a01ac0ef92cc835f27140d7849309f315dc19798428927124c0d780c70d8e1df416884a0892706bc4e28b4d138a06bc57489c50a0a06bc350823d018e0db42498c9d19be1a1c24a84bd01de221c27c4519938a2caa28ac1cb0a0f03bc5bc4505a4da1f0405b89c5035e))))) (q (q (q (ReplayFast.packedGroup 6 0x53444d980b703da2c3c9b48aba81a350342fd86c3282215ec4698c99096a034434e94d115d62c2c56a8b070e7621aa068c50f3082031e6d891f48173504439f85a90aee61e466180070ec102c601a86c30161014e01a86c300a602c698b8b0880a71c9439486fd0bf61b0ca08857b0e7e234c3bb804718a232ac65b821717f2505c6674047960e521c58540358d8650442bd88d30e7200d402387170e521c9439380532b762c549fc8b0a80a72fcc66b8b4319a6518c2618186808f504458280472b7602da023c4e70e7e1874097857b0b522c2c1ee8b07290e2c542bb9210806b1cfc4698047160a1ca42d984e7091600d43b18761198a50fc2a240478b66011c6ac403589ce18740978034808f139c36194110e7e16a430e8725025e501464c84b5006b48241ee8b04803b1abcbf3823308c1003e35080c7035e55b4c3e8577138a003c0ce8199024e00d400e80b1008e2c6c1a380531a42343c341842b1a321b1c25a8cf3148602e426f4053803a06bc3ba80c70d4255b42bb89c5139a0d1c02382c5001e067401a819330fa093c096818903d6390421a8347058a24cc289899b0925011e00e81af138a02c4029800f02361dd45a6804716f102c60f494ca80a7031c354876f0d0e007435081af2ada003c0ce80350aee61f43ba805316822d0c21484952886043c45186d1053a27dc0f582330c9a13646a94053803a06bc3ba89cd0982014c06386a90d0e1a84ab6800f033a00d40c9975d024e15dcc3e842b299243ac14e86d1119e233445192ed249202c46c880d11a7902c6c5f8ccb1a6e0e1c4e54053803a06bc007811b0eea011e1e3871f299627340e584c12b8d007635081af2ada003c0ce803503265d740938199025227142bb987d0e52031c3ba823d0856532413a829d054e072c0f482ed023e1a1c023801d0d52014ca7c80b110ba60d2029c053168500760f481cb047a046c3638a43024a2d046b28d2b08521aac2bf82bf003a227c3a193f70982273a092d4f9097a22e444388731c2639dc69d4047818e06bc394987d0d4255b42bb89c5001e04a40cc81932eba049c0ce803508565324153823d04ea072c0f482ed023e011c6d58d9f1ace142c6a24047835e1a84ab6800f033a08f413a81e9024e00d421580c70aee43ac394987d138a04a40cc81932eba532415381cb05da047c343829d0eea1aa402386d10e86233c46689cf25da492426095cf190262fc63e411f9636047c62e8d091a4233b4a158d10823f2c6c14e86c7096a1a0c38f80b122a60a1413e97ab1a961b4430788cd0c6a49246918b112bde317a058c2650a7a500201ac23f2f79007634398d7119e4bb41f681251b3e39d4923400f938a1a840d7956d0aee61f406394e3001e37246f082f3039607a40ee8035003a04b402380b1068210ac9b740b18d0e1254029948529f203bc4588c7119764924af74053892a1aa45a08429057e043a023c12d0d5239d41a08047168224746a94047892a1aa4a428d75322a31ca00ec035035e003c94e82b705e607a40e580c70d4255b42bb89c529c661f4023801d1b3e359c6d58d891cea503c24a892e803b031c0d786a12ada61f44e286c70aee538c00782f3039607a494e82b7006a011c34387071bc202c424a81251682356c2be9525003a06ac16584b50b4e3082023c5771636341425f8c61144e28ac6908d0f31e214b439e85f90d061c7c3b8857d07025e0c3f283c3111622a4458927d008e16f489586350c7e07c201ac1af001e0bcc0ee929d1b92031c36386a12ada15dc4e2987d006a2c6c0298d0f1a3210ac6798a43202214acc0d4053835e00d458d800f253a0adc17981e9018e1a84ab6857729c661f43548b230bf21c7c0298c5b1a0e1cdcc2f95ce80a706bc01a8b1b30fa031ca71800f1bc24a7417981e916460adc0e58aed0e3e1a0c2fc876f0e6e493c64995ef11fe23f448088b711ba1f5489586110c6a135c6cd98bd266a33a201ac1af001e0bcc0f48de1018e1a84ab6857729c661f41278053028202dc08f8b4118da32cc214838b0069047e0d7987d0d4255b42bb94e3001e378417981e900a6050405b81e3189e047c63e41e3818e06bcc3e86a12ada15dc00782f303d2014c3548141016e1cdcc898b5e8283031c02986a9035e003c17981dd03d2072c6f08dc90d4255b42bb94e330fa05045a181e529f20e1c45892490f3257bc2158c64828317e43548687092a05045a08429021e21c445189953032635c11995048283125435494f9078e22e442e887311a211742234053938a2d3406386a1035e61f4ab68577138a003c17981cb03d202dc0ee8dc900a6367ca7c88b910e663e42158d3a80a71a1c28a400f818e06bc35094d12ada15dc4e294e330fa1df43ba833900a6072c0f481dd0386003c0f1814103ee1b740c480bb03d60a741688b4319b2366464185051b560e1453f816d10a6067c0d583aa85a32d3416886870a0d07ae0158027017607aa0fbc0c70d521a840d7956d0aee5344c3e87750dba13040c484cd099e02ec0f5829d016e635c46888cf119a21749769249317e2d041ac94f92bde31f20f2c6a919a633246268a7f11fe573a0a0c0c7035e1a84a68956d0aee014c00781e303d2070c0ee94e330fa1dd458d85190ede1b742608189099a133c05d81eb03ca316c64a8d110e6e05020f2cb1b03ca) (ReplayFast.packedGroup 6 0x10f43a18f850a5213fc2668175031107c6373958483db515c959924b2bee4d3a0aac1552d8907ae0a8803908223bda053c22d014d037e11180df16a5079612f836b2f11078e11480a6839b55a415a41af868e28a20c3c6b10b0e117a0bbc0151acd05ce38489bb0729050626595d90272149208ec4270d561a1c43888771146198422493cf04a20a62057d6c502aa051c27e40ad858e0d2a04bc743337102560809126811f039404c815a811b134c0194069812a08d4c814015969a01a400a800f17090056034808d16562ba42628721078e005404784e505c62f4a047c241001e0f1c3468429098a1c842fc8771110e220c44288b710e25ec498788f129f253c4331869b2f5e072c055816d04da50bc92a82b70e0e0b343f2827d0c5e023c31a873b1919023ec0f8dbc811b2ba4034800f011a0dec672408d95d202341ba8b84811b003c034cae9011a01a45d78373193901a60469121098a005457487210bf21dc4214868d078e023c2d98ad1039e183441d994100b222c445c8037015a15ec295841510e622242228e13030e1224ad88097015e01a40bb889709d6502a057c4891412078c11b86c91189025e31f81e2811f025c5e7808f00e62ed4057854717862efc94b40afa66a2f5c31a89b117b1025e34681cf01de0dcc66c408d811a2caa047cbbd17b63a8c5e7408d969a1a3400a8ae900ba0dec5ed808d02da023c0778bcf0aee08ec9e4408f878e1a3421482e31c26221c43884451362010c9f2408d931a26241e3868d08521c8430397af1bfa49c444f889d039a10544388885089611140c380dd0fb6265c057808f13623634cdd405d86f22ba200acb2b002a2ba439085f90ee210a45a684c5272e0f1c70089f32642025c10080dd116222e424a8411261e2224bd78e13030e023408e805d028213a427583af0fca0aec15e99031512010c5594141969a2ba400a84c513e608043908429012e12542089321117222240c3848d0a6a1644447405d878e1a0c1bf966902ee1fac275936c802b2ba400a805d06f635c202ec0150a8e031c0079120802b2cac2628ae90e4217e43b88429078e1a3470089f32642080404b88b1117210442da930f11125ebc7098187011a047402e8a89002a225440d853509d636b40b9405d95d24c8445c88891c26047470088b1261e5ebc04683c7098a1c840c389f3040210a404b85b509121044295857b01ba00dc34685f90ee201740a0837f03c62acc00a9383103606ba0f1c2dd2881050699088b91112384c08e8e0111624c3cbd7808d098a1c840c382010852025c20880dd006e59a43f587e70fbe205455689b115660dd40b9405d95d24c8445c88891c26047470088b1261e5ebc04683c7098a27cc10084290e42025c2da841101ba00dc34685f90ee2017400a881b028259a43f587f11102128c22a845102e623141d782390f9905063b885f9098a10a41e3868d1c0227cc5748721012e4c8445888b9040210442da8889261e5ebc0468e13023a017400a881b039a0844244857b0c0e093c1bf81f3035e078c46286a5028244bc2bb8dbf0f8a44c20a0ca4f1a9e05046a641e3af5e08dc0b941afa61e5ebc2148771035d005606e803710fe1fb425180af08aa114446283af046a00520d7c45502e608dc4624187898a0f1c709815109c1050616e86990dc1047e61a84951815031e233800f018e050408f8b4316820e4412396f706c64c440b686ff0af62c6c3438429092a153444f8871088a0efc7988b448283031c5a28b41169a010c5a18b1b025f10a423e810e824b0e0c633411f8f6e4ed2063d155169a2d0405c80c70c6a047c47f88a316361aa424a98651581047e2c09309023d031e2c080c7119e2334976924911921bccc5f8b1a823f2d1c4738af0818f56d458d40b980862d0a01ac7bd15b9006e01a87b3162a031c58680350f72006c3be80b9023e04946ac8b0b160e3a8c1be8b0f10b62aea092c57b161245f4394923d0901047e5828b0705860df41df8db1184a2aea05cc0c70172047c64c84b51e061a443b68b13160a109c3558b07303e23cc43888771146198493a93cf04a2635a08fc0c70172326458980350f4a047c2d086c3160a2c2c355998b10ea233c9e798d730ca030414e94c71575047e00d8b088173006c05c85a5161102e63be873f00361ddc5848d5918de02e442d8ea501a3132cc4a81da8037034401a801b0f722c4c4338b068037034408f857d27f2521c1be935d172e216c00d411f81a21b0c3bb8b0716162c14296945908662c3c9d3833081a302dc063c7bb006902c60b385f480a717240634047b10e1bec0d140358d861cfca08857b006a4ff42d1804716122c2c5878053149a2c1a029c7170e4a4fe458a4047806a4ff439383c90e7e014c3b040358e7e234c3618777006a2c441028047262e02c43938a0f28d6513c9e2945726860bbc30c40b18d86011cadd9317016e2c245828b0f32862c1a023c8d30d86504401a8b11008e50342bd80b10171031e2e182f881732c2c58a9487160d02c6a0880470e4a1e0c359944f0aee02c425c85cb12da63cc03d40b18bea014e0038b12808f1cfc2d4865f008e014c39286b324c2326425a80c680a732ac6678cd719ba01cc65b40358d8650440588035008f15ec0234035962a2c14361873f006a014c05880b9281a03441e4976f0d32)) (q (ReplayFast.packedGroup 6 0x16c1fb818106ba059cb408423077200cc0ee94eb06a101b612098b104da00bc0e1836900ce624c16180f9030a25ec742402f8482624c033806d005e03e498882c30f8e241a036d81b28f500be017975d03163782017c06d048209b4c58904f005e021c9889437070609cc34082c3256a5eac573878b25fe2b8a043c2413162624c036802f08d24c4416182fd06ba06cc022904f04da4ad42348087123262da043c18b2b4e5ecc1bd803d02a901b6017806704820ccc1e885ea805f019c988824131260b0cc58826d0f8e0ccc1b4818b031e37847a2802e80cf4c4412098930586019c03687690bd21f1a036c26d31620904c498067010e03d4988904f00b6070c0b3836306d201544c58419083a0bac0c2818b2e6217a42538cfd0cb6055c910806d24063552043c0f50482021c02d81c302ce0d8c02a898b2aed021e3a195a70ed2147c2f493ea80cf4c4412098930586019cad38769010e1d0c384852325761f1c04c81a8810f09b4c5880672b4e055c12087692622624c16180870f8d055e95a8709301a1d04941408780ce0904c49809904da62c40438163138d021e82797ab10de021c120806730360da48a19893013216ccc58930b316e45d48268a4f02ae46e400c90e323ce5b12043c24100ce606c1b49893209e62c413698e92b4e539c52c89c7316e4ad494187410e11019e9888241316209b43bd81c306c60da4bdc808700ce259cac281a880cf17bc03381fc810f0904c58826d03860da4c4982c30132021a0b1d6a70351055681282df237d04ae0c98181088607f2009c013165504361d191c481ef021c0fe40e980ea529c0d4409f8ab615e2043c1850af1011609581a6804708c41578023010e056a01ec49f170900bec3495011635004e58e858b163d00263e2804f0026008c0b3802f001203a43a28741013e0d34151803d0bd601142d8403d82ce1f141a682a30dd217fc3a087450e0e063ca52928f2a9e0c7c01e40e9804626c43e2876101ae1bfc074818f28ee3562074c7c50046059c00480d7013e0d2415186710dd200bc4d8804f0bd616c408681851ab1002601187c50e7e5c2406b85d300121ba2066c3ff3111027e01787c50046059c67e8013009e35aca16822b12be542c3749771277617dc2ef85d307fa61342b3865b23fa483c842902524564f2c315403d8f8a1ae489c978701ee00a4ce0402f8f8a008c02784ab1fe201dc37486710bfe024c06698db007a108c13f828301620f5401795e5013e35ac9558ec123bd03363e2802309561ba42ff867126fa26c406680b1031e1d94141836718dd03363e2802302ce06d467e84ab0dd208c4aa8809307d64fbc03b89b100260dfc2bd9869168e2d2c58d8b4d21ae2d0204fc7450ec21bfc19b40238f8a0ebc25984b10276004c3e283af05f212ccbb7862480271f1402785b30d8e058c07483af096612c425582a3081604ec2078d6119fa084411782f908a6027c9dd85f703fe5ce443783ed02565f5c1988027019a16c491b878d0d6a0f24b8d820f0026008c105876b16ed03a60c587c5136203a43b080d70dfe51dc1ee8376819b1f1449f80cd09560dfc23b86e90462101a074c7c502c6066449f89b10316065c383874528ee055437485ff285a0bb40748c6e82ab1c1c0c5947702c61f1425882a3081656641bb40e98d3609d2009c20f004605540098f3501d23cf2009c20f02aa0a940098258854b40cc07490cc84b3083c15282591e9a03a485d41559e7242dc864801304b20a92011d04d00460c1420a8154860b3dac8369133230e1e7485340238812008cb62410d8f8a15b467e8541060a0432203c5f5080b108c1fb40458f8a1ba411885ff0ce2011435c82af02b603941fb8cfd1ad615b418781830316553cbc340458f8a013c25586b70b2a01141bf976110a20fea201c5410f8a19bc37484b3080a1892182c5410f8a173c2f280a703c6024c11683050bfe0722086c56d021a1bf4382840303410fb60b1840f2fae0fb207bc5f7045e4fc43e2866f2d5235dc07b84b11f161b5c205825f29ad0c1e1838fb8880b1d5c205875d09fd0fb6bb8856c87bb1f14bb743c9880e5db21e2d37f0787176c05a85c32e12175c29587c5009e0f0c2b983c51b4e35c46948d8f098a4fdca19889d1b7622347f897491a9e21846de43c58ae60f0c2ed80b50bae14ac3e2804f16b22ca45a58b650e6a491ca19889d16ee22347f8974926c64b1a1e1c5db016a013c1e18573093d0f0e2ed80b50b865c245c243af8bea02c42f9438b816a17c21c0c63513850dfe3e291f886eb175c2ef8098816317242e385c3013202d42bb85c500a653ac89c97ca80131f1435a941100121da437082310d360dd402980b106a10dd6a6e837686b3154c02b4341878e0f14a954339b33617d405b4331b09a1ba20a0c77902810bce3b9930081a31de406841338d7204ca0bac03102e90b763a18a7c837b0e240de42d18ef61212006c5d100190b2e98a8ca881b31c5406c4227844e2cfa161c77b27d90996385826481df1a34077407180e2236215fc35d1ce505460a89808857b1dc492742bb8a123da20fdc77903f5099637e899284a306040194239833e0ea40d44235802a2de2116c6ff25d508a60078aba842f160465142018c2e412c83a908720a609b4b8f86cb2e4630dc17181971fd107de202894083e7) (q (ReplayFast.packedGroup 6 0x7c449080c51d8215d417f8be50052081c12286632f0d03161c180c482d705acc2841f18aea07c2114c6dd253907fe261871f05e507c61388229124207fc56a822924ba010c05b892103e255b434c8b0716262c5c8928b088453248492e836f04e208a4139956c84eb010c05b4273808602dc34c800f159a2b4455e8f41224a075a114c36f03fe003c55b41ff8452003c490857503fe2c4c1b98acc84530db411442718f662c02114c2291242003c1388b9f0f66168ca09427192421b1c1088b16845315d492e8043045202dc344829f12422c242c28735004a12540964229924208a2135c7450ef21ca43718adb2b49099e399838084b30dbc12c94eb161d09663548af92ef20e2447f88fb11464bb4c32825904ce010c354849519a62d0c4908d9127265ebc6be816d0615099e021812d192e344458d982b0e860b1c1a58d0884b35de447f88a306f2010c14f86a9185e635c602424f8d4e5bec193421392026632108c7b3049e0b6414f800311a6083e91d942d1e91080634e82012d6e4e12105c6ad0e664b9c06342018c6257d496641f38c6a4c84459801e83e304b464e41d7960e0dbc56041798d5a1aa49dc8d68822b05e42c981150365070e13395cb04124912089c921018d0196162874f2482083403281128013070c1e28008839f2d9428d8b84804f00b401386fb00ad070e234800282631b8c03a41158e260b3c08a835481d303a40984075af9e013c2b9859324ba05e403a964512ea4d520d9c7511091069e1bd8ad882ef1044b9941758ebe17c20b8c6bf28d65eac1f38209006505ae3618ec08213042417441658dc60c8a0b1c1cf01dd056e24a8bb282ab33442bf8cac825310e401940d98d8a0362075c14502a9008e07586e9058e51dcc1d8023025206140c982c702b203ac157815b0e1904a609481630a7a0ab204fc28329f9008e1639847058e51dca7e95e901d6008c1d7809f07520ce20b1c74301ad027e07581630047008c163929d2f721ca43bd816b0a1209c41564023858e4a74af480eb02ca027c01183c30be1008e0588022813f0b1c0b2928d0302027c8a681a8813f0b1c94e95e90e521dec3ab809f0ca5059607583af1436058e85a83af016d035606a953e8147028c3c2412b831637dc117929c81ef0e9c88e40eb81d603c61a781291bc103ae078824701d60d343b487b900123784042807d02ea0b1c9558369061e04aa078c9b101d60b1c394877b054603c43a181710372236c0fc8653061e15e426680f702c64a7494694e32f720594288972b292a00fc1b041658a421064b89805482c71dec0c0874328021d84206816281ef1b7c3b040f181e25c2415189b101d60b1cad780f728ed058e21d89be81e30a8c16387290ef6058c02a84a901e1058e16387290ef612bc078c5a90376194c39f85ae81d70b1c075929d251a05ac00b822f2672538c3af99a108f6630a075c2c702ca03ac0ac83e081d703ac3a282c70eae0bd43a9847b0e86059421099a106d21ae414a8a5909561512075c16508420b1c394877b0ca619d4078817730761ae4123982b150e52940c881810326624c0b187030a06013c22181f301d612bc14a899b037e3ddc7ea878f03a105de36f83de82c71084bc48545137e100c3b1415984621e6a0abc343068a01520aac04b0072314a09ec5fb0d5a1ccc1ad866080131f140048768826f1b1406c83c0821b1a4c1eb409985225cdc1494067847a09cc3338158806b467c1d191be805f090403383690dfe00bcbae8707032e0b541668713049a03b4127948d001e066c04c97532eaa1a7c08681671ad64a14115813d0a461d841eb85e90f7600d49e58137040104f6b8f85e7150e14ec3d4813d02071d64081413d8bce48d209bd13b204a27948b5410d80ce09041b4802f03361bfc38380ed013604343b34035807a04dc1bd8034826f357ccd38176821b179cc24409b8166470a04cc24100ce0da4166975d00da08b4033975d04820da4166806d0dfe1c1c1e6824100ce0da4166975d00da00bc37f870701da06dc2f3876680db059c4af4067831a00ba030d08522d60c248df402f805e0614126402f805e4c441209893058642e482798b104da019c04d810d00c2179c543848300da039c02d80e480c300bc04d8061005e043404d824104da62c416198932622019c04c85f1042608bc0364099b1620904017810d0a86026c85c904f04da0b0cc49931100ce5a141ba84830132016c0648054821b026c120826d31620b0cc499311005e019c85c904f0f8e043409b409b848209b4c5882c331264c4401780672172413c04d8f330af204340d2813d04d5043654396ad0905026e29d803d0026040cc20809b021a179c5439500821b026c086875f0bc62c9486589f90d96438a086c38b120e016c109409b8bb602d2033c067133614ec32d40678a561dec033809b010e04340e187570eba0da43298f37013e176c1c58d6d1a4a36dca198da2821b021c03640998bb64342043c4690f8d019e033806d0f8e179c868406d821a000a033c77b03861d7c3ab875d03ae0d8c1b48653070605b42608067150e07c40d440679e6e3ab46868cef29361544693402fa6220904c4982c32172413cc58826d00ce00bc0e1836900da063c0c28087027e1f1c2419090810f00bc3bd98b104da070c036824106d2063c03385eb0dba) (ReplayFast.packedGroup 6 0x1a540898729003e04bccee807302c64cd46a64163a7124cd41b78154825f1a74bda41138042044c0b184c5317e2284480889f10e216045e8812f0f923c1a097c6b30e8204ba0b1c4c5317e2284480858127124c2457c412f885204bc1c48c76825f0e0c3c68043266a0cac2868445070e0f1c1514113898a62fc45089010b021ca434e812f29a24c9c3df93b916f5017613a8025098a01742c098bf1142240408981631c9e2be4993812f0549044e13a805d0b0200945e8801f024a044c4d8812f054a082c5fb4125898a62fc44e8885113e22ec43885810f1a1c7c9c483c701de601c1298a9b137a1acc4db411387122be202ec05d04ea0094010837902261ecc4d88c2325ee303c0398272822726c461f40ad86de006a02ec05d046a0a7c363800f0f66083c001405d80ba1a743d98638806b1a740e34025804a0dbc581402580422c741bc827522aa2cac3a18725098a02b401282b7059a0b541698bdd0e6e43bc15e8bfd0e3e01ac602869d12b500960dc81ad02da0492010c9b100420094007803506f22b42086c49529ca227a012c2750042009401a810d02262c6c1b6801a821b14b42be800f021a060ca198abd0afa14b40868183286608445934183801e0de4564410d8e7e1ecc391852d05b2131c2be8771001e1dd434e861304024e141bc83bf021a5094cab82b71752600c4414035936209d40108059006a060c012852d0afa074c603943304e74a0461b41d3809a2b5a0c1c0430f661efc149811f187d00d601a87b304ea0084012872500b200d413992cb0a5a003c0e9804d0a96060c1458003069a0a0cc838fd320723dd2026c52d0afa01320e9d2810a5a15f40e98b2684e74b2c2738007164e139c3d99281000e14b42be81d3a8662dd201ac2750042009402c857d09ce007c021827724fe55fc4d881d30f0e09cca48841f283200d43af94d10cc619a42d596851e6e353469399431b7100d6007801f00860bdc0cc85ab006909ce02c84e704ee26c40e9827500420094296857d04fe007c02185ab21a21d7c1a3839504e509fe021927f13621e1c0e9801f0b5643443af92812a063cdc0b68d6e84ef139c13a8021004a15f402c852d04ee09fa149c0250a5a131c2be84e7001e16f445588a911464bb49fb88bf175e129432a986484ff003c00f80430b56440c1d3839b165660fc8cc91d9286626c459e827f265e0a145bc96dd283109de2738275004200942be80590a5a09dc00f80430332063ca7194b9072a16ac76091d884ef007c0218bac80b3007c063800f03ad009602c8025001e007c3df87b31b4a2f246878d9f092a2d04a0f9453110e19540bcc8a330c901660bc8059004a139c007801f055e2d04296827715923674614836f058509de00f805902f200941578b410a5a1c9439f926109ce09dc1498c0118560f1c00391fa85270a4c161c7250e7e498400391fb307636c213bc05902f20abc273800f003e09dc1b78942855f007caf48adc82f3007c00783791589016600f8d0f00b205e46164059804a007c6cf800f179257a45a095251b4a14b4a0f83c700b21254443887104ba111a0bcc01f001e0de45e4412d803e2d9a012c01f25021ecc5b3402184ea00940bc8021003e2d04273812d224a26c45b142a5936208045bd402189ce26c4100812d004212eca074179804a09d4273812d0e561a7400f89b1054a2d040bc891c854b139c09687350b0a130c89282a527ee2f4445083871202659416142a593620a4e00f8b62804b0a4c13a858509ce003c00f82a5136204b415782df004a30ac26393f711422404a8694eb17cd009639a8585001e007cc91849511f60094976829f281e2e2a157c4e7025a007c1579125018d0abe273812d13621cd42c2801f32ca23f447d888525da503c16d8d9c854b09d439a8585054a0bacc918797264e0aba175c4e7003e23f447d888525da26c409682a3281e0b6a152c29304ea1cd42c284e7070e1e5c47d92ed054a131c9fb812c85bf1e9cc678b8e854b1cd42c283870f2e23f444284e7003e0a9434c87bf29a204b416d8c28854b0a9439a8585070e1e5c47e888509ce007c6ce812d05b7507c5a042a589ce007c5a0912502590a4e1b682750526007c15280c7003e2d04161c585098e10a49fb99291142510c50386ad055f2c443598d96854b139c09642a3801e2b2412c8cda824303fc9d481208527139c09684c30a5a1cd42c2912505261c8c21482bd05b6138a149c00f003e26c45e38b8d1b390806007820084ff003c99641d3801e010c0e94273a3c2443c1d0800283a749fc0e942018e8208020f7d18f03de465a138d21f0f4a47420f8cc9906de056e5d8815b1742123c5d540c58ab20f6a00fc01f0aea11ba00fc575008602dc0f889b117ca19a400f85670996031459e8b2b169a39945ad40c5808638ec25a9043243d007e0f8857500862f9433189b11c76268c490800f018a15ec2d787431d6e62cc3cc88ff114609c455f8abd159a2b244a6801f159509c6c32836f1625060e3d9873f29d103160c189210aea11bc062420780362c0a062c0c503e2010c2d786e31d81060e0c181f1008615d42378be50cd25bc20c1c0c50aae003c4908183040e11bc75d4207818a155c4d1838303e2010c392846f13622f942d78ec10a1a198c33584b511b65e54bc3831722a6062c80340c58706)))) (q (q (ReplayFast.packedGroup 6 0x5a040bc4163806a0574002834f069a56341a383cb072a1eec3d28245267604fc2b58ff7037e37da0aec755000a00c43bc802903b6156c0cc957b02fe07740974035800a0d3c1a387790eaa00d42f080d3267604fc0cc818f02c6015c0ae826d2dce0d64177416385a206ec1264057872a1e940b1805682bb0014a4e812e806b00143aa803502ba05ee384812e82f301140eb415d800a057417f834f027e034c26984d10ac200cc0b1c249015100d6002834f0eaa00d40aec5d505fd00d63bc80d3267609b4176803505dd056e296825715923ca4a2985831741002e00581ce807b002c01e40878016021a0a9c00b27b5025e00580968283002c11c41398016669a020c00b008104be0058c6e825b002c178412980164f5a092c00b129d048e005894a8243002c3e3411b80162d6208bc00b1675044e0058afe821f002c5b2410d80162d2a084c00b162904060058b7c81ff002c69f40f780162b9a077c00b0af1037e0058b28814b002c567409d80162f32048c00b0d4502160058b7680e33d2c3108f5080df036c9ba404980162c1c58a8b13160a219c5844045a3ae471c26e9012806b13442698243040602b417f80330176068405485d5027d001604183cb00160014043818525d1001600580350db600143e287b90eb61d7c02280491ab1018e1f2814080930b3433f95c906ca13440524045aa761de418a86ed036607f42ac8278808713bc02140358016001401a90f32c0a3562002c0350f8a1ee43ad875f010601bc022818522460d4c6b5807b0ef201c4126957b02724a1435c86c70a8e5c8c4cc80bf033a54dcb9e92af01123f7c3cf91ed0092018c042809d01223e0c0028bca813b3f94822903705c62f52048cfdf02464124823903101223f82042cf812056330481640639fbe012c0318085211a048c8474085809602740919099010a3fb204ec3a72135021602584dd0246037c84a406380964014080817b1032206c3ef82fb0446400c88a911709ba0482024d00523da1e7c7ef8049010a02740258062813b3fbc84990a9214a54448564063820205ec40c88171002224c3ef881f013a3ffc03190be813b06c407b821b2336464c2968536810b027481f40499fbe0214024809da05e41e47f5906b2102024607f9518809301247e58f9318323f42024d547074e4272002c04b009200147be8f892a323e1a042cf9d2126551c81f406f9ad650b436a89f501260574042824d0aaa01ba042c437086615742b1856507f207f2022c083030a020c03d87c5250a09340dd87790089020e0058d58806b002c36c80350f0a3562022c10b033d00d601a87c50f721de43ad875f086610dc21c84b701ea01ec1cf86dd036615640fe40358eb61d543e287b90ebe10640a08035095216ba01ac00b0f8e10749f884a9010a1b4c36f80452bda4ad4048823f006a624a022c7790db21b4c36f809d010602141a880450ef21b6436980ef0cc901163bc8083086e10e41cf86dd09a615942ac8044813b26d404e826f047e55c417f819500ad03be005823d048e0dda063c00b048200bc3d285d50f8e034cc4940b982c2065c99d9892815b0eec269812880e70b3cc0a406580162e0202ec5ef07c217c202cc1a50352045c084404383ee19748a74035aa8a0a52012c199031615b2010c181285d007e0058b84802b01fc1fd400f863a057441b400b801e005400589b11599005602c80150086298c005800f003e2b143638021002a002c00780430ee200949fe9413096a056c2bd8f09157a2afc08e97a6804b1ecc00a40218042003c0058ac2802b002c00a800f15810056005800f003e2b1400a800b001e010c05b8abd17a20e1c4b494eb15750056005800f15a1002e0058015169a002c22d4015801600541b7801f018e26c465a401580160054354801f16822c6c214849502f2043a00ac0b90017002c00a801f06de2c2a00ad155001626c4a758021003e04b400a8b1d1a1a31643a183792ef2300447f830b006a0afc45181811a12070c41e8d0a802b008400594eb136204b400f8043002a35cc6ca8c7b0e860de4bbc8c2711fe0c2c01a82bf1146060412c81c3107a364a00ac00b29d626c4096801f16c6007c354829f0859002e00a94eb0015005601284c504ea019400a8bd10b0262fc44f88a1116e24041c393271622080435982a30c1a049200ac05d162e002c02e806504ea00944d88237002a080411a4015802a13145c1869508521dc414f824f135236d4086854880cb0dbc005802504ea019402e8b1680cb1ca4262877517a21604c5f8383070e2284032821280bb4dac0054051853e08dc127400b804a09d402e8695022601cc00581630e861f245c1829f16fe125434a84290ee21a9c0af824f0da208cc11b88cf25da21b4bd79837089211140b680ab077e52943ba8cdf195a186c6f6883903c206240ed400b80e601743948275004a10a426280210f661cfc10e94d10cc61a74a08857b0a92293444f88a3001636146c386a702a5002e3d9804329a2198ca08873f0f56087497b84b5015a15ec3d9872d0f060b6401095030e06002c0c9805080e70174039983b00ba01cc16380250d2a09d4089872902c604bc19e816d2f5e22744428b7901de384c0e5811b2755058e0108b5a80e7009434a827500ba044c01080ad00e60dbc6634073804a09d402e80ad0d66) (q (ReplayFast.packedGroup 6 0x340407e8203011a1ff485180892531035e38280d722f903363948dc9060603348d783a521ce08b446d929d004a00a4b7f40cda8120e52062c779025e006c8be8087024200146e48303053617540628395058a2734a658745066a1584147826303490316c1991aa80370dc45818371003502f60cb94d2809317e40ff402d847e0232006c7d1005a03bc05e974f321e15ec3e880b72bbe001c0068e3b018a0124086811b01be14b4c928efb1dfe047445540498fa202dcc87857b2bbe38ec062873f06fa01243b6994b10ce23cc58e894d023a17ec5aa40c5822e2cbc596926b11da652a016c0bd2e9e1f4405b802d2bbe001400380c5019a045c5978b2d0eda14b439e84c30e36652c8de91d71e1a23ac18087e4819b1f4405b80bd005a577c003974f000a643c24780cd021a046c296800d242d0336aef857b0fa202dc066837d00932b04cc3837100910336342848f329623cc47a88a30faa0a642e0829d03560e72062caf115de2bcc4338112805b02f43e880b7005a2bc457a8aef1f52044a016c0bd0fa203143e884b5005a0e1410340c5816e0314a388e3b096a00b4130839b00f64a1487c40c5818a045c086810f014a1a2414f84de818b03141be8abe818b1a141be8ac51b8a2b0205ed90f0af601945a480bd16c6521c59340bd80ca1f4405b8b490e362ce42bd95df16ae14b4a2a8b26814f548cbbd8b428103462482991970102402a048c73f0f764bea03cc0790f1a1cd40488797264e2c449c58ec081232c0c084871932362c2c2c2857b00f24b6c05b8b050f8a1adc5278db132d901e608488fb0fa6254c58140758ece00143b04063822a01d202bcd510baa0116022907d20de4212022c045245613d49054045a0de524a016ce3b23a100a601481b524fd00a60cb98490a82179c0b080290dfa1c2c382849108164b5a009c65b0d8a004c7cb9500805361242ed85cf031615a42a085e70bca0584014802d282600d60819234805b61242f285db0bce150405381e304425a9c7bc9089244648dc89f916d238603740a4841304ba3fe2014c2ad0dd1009e0488664800b1d6c3aa8005068e009c0ad8029006a1de43af981700f201143dc87a50f4216842d1802d2a8a12d402b867505d206442af841703120d5c05b40578052009c3af875b0eaa001401a815b00f201142d185a1005a55143d087a50ef2068c2b18056808b07f402288db0352068c16480bd0406018c205407982b600140138029006a1de43aa80c50aa60bbc0858141017a02ec20581db077a01e4090869b02c605741374079804e154c0028755018a1de40ad810b006a00a40a080bb017a1e943d0864300af2724a63402782b600d400283470ef21d5406687b902d60314c0b80270e26156cc0887a300ae01e41768263033d01e6c57928c80af1de43d182831392015c13e975e804f1d6c3aa80050ef21d7c01480cd006a056c3dc816b018a009c0b9981710b60d3c177856f312a06540ed807904da643c14182a704f20ef4b9480b700920dc4086811701be046cca1808482e71de446d88bd0996121a0b5c34d069e0bfc096958d047e0774baf928d02d606948d4933282d7064413e8079321d03360148035000a1d543af80cd000a056c014875502421de4062870e82b71d54002815b0086154c0bd41638daa1b6c4e8415d8cd619cc4e890f282b7056c126812e82b7061409740cdaec203440fe40458ef219d417484cb03f900a6014875f000a00d41a382f9069a0d3c02280cd0ba204b617f958d03ba55c494697bb0ad50336002804500521d7c3aa8035068e0be409887bb069a11642ca815d005a551405e80bb0816033401881d5052103363dd845902ba165442d8131011a033411f8296811b1de404681da808b1d7c0028035068e0be4021c3cb025d00a63af8755000a00d41a382f902621f141a680292f16641c22c802d8ef260a402c40298ebe001401a834705f20d3c15380290b2a65fa014c029000a0d3c153885b053a1d7c3ad8755006a0d1c17c87790262279c3e2802d050e0a1435f947105fe15ec2e880cd09a2042c3dd8ec1065e04b45a788ff1146056c02296b71f6e475c8e5804320c100b601480050ebe1d5401a834705f204c43dd8163005a17b20b1c34702ba51c43bc805905ca27220aec779072a06ec0b9402d800a0d1c3af803505f2174417f4029800a0d3c153885b053a1d541a3877902621d7c01a82f90f8a0d340188029005a5d7c0ed981702e20a040ae89c9034a15842f6848907ea04b63dd812c82bb1eec21980cd091204b6760832f31660c3447f88a3025a2c4c1b88064825b04b4368415b96362cb49898b48806b056c3aa8005006a0f6c1e9906709a6132c21c843302ba4d0c0b8923e82bb17a41a6875f0809056e3aa8005006a0f6c1e99067015a157c265843908666214062867d084a19a41a7875f01a64cec94383cb224604847fb81bf038a44240eb81f103de056c7708b1d152e2b2201ac779000a0d3c1a3875b0eaa1d7c01a80310052076c0ae8163079605fc0db933b027e01fc1e7816b02f2078430c416b879600c43bc802903b63b040c4856102d50626760856b0f4207ea0bcc34f01a64cec0bc818384da04ba0bcc2ed03ba05e20bfc005006a05740b1834f069a56340188029005a1f142ea81b50ad6062c6fb952703ba0704c99978e82f3) (ReplayFast.packedGroup 6 0x5d7c019825f229a62d403583b70cb616c4022806115e5005e163802128e25d741ae80f10ef6031c0c58df7050a08a40ee844103c900060028063012a0b1c2d9837d002e011c2348001048e53aca528ab9030205f409594a107ee05c415095cf11f61f4c3bf871b1581000600282c7011253ac00094b881130d340ac8088800300143bd872901e220dc00d82c700120dec1be80010322641c6f093ab04521d7c0e58fdf004e0e9c80590532342465c68080fd082a4ddc4039183112e0ed42738534804f0dec81e90cf1ff6442c8808d0101fa088c20a9377100603ac5e988af0c8d00063bd872901e220dc55c8027237201e41d3903d1e7e006402580370ebe62d48859101217a42c420a814b0fb601bc414800080f346e48838f57219e414c1d2814722e654c43af98b51f5646848cb9119051a105473f9144804f0b1c3bd82b5013e53f4123807f050a09f40138097074a01e47af4097a1b6431481e4079874a4174a988fb2804f1ca436e98b528ce072430c816f004d005e0028063012a0dec1be8097016a01e4886834d074e000c04f9907002d025e04a80f1058e1ca43bd81b5048e53aca528837030205f40c7818b031a04ac8449027039a3de402a804b028a000c200817101b6550caa7821522d902563e2802329fa091c18794a4811300641d297c480c70dec0168ae9000a09042d9800906f6016456c8ad71222245456e871b303e618c34892ff089a2b8c19f8ae080b30e0c1c495c915a5011e09c8bbc803705f4bac4009800a061400d942f0e0e1bfc00480748037006c016c37b0c05006ec158004801300141bd837d001260ac55b4009800a0f2c0c2824d0aaa0bf41bd975d0012006c0168ae50d721812016c52b0af6030c60d811f186a4fecc0f401b830a5d7456b4009800a0614a1782cd330e0e0cbae824d0af60bf41bd837d0012543447d87d315ae0decc0f8ad880135d745f18be117ba1c6c031814d17ce04645ef4005825e006c8be8371000a00b4004804700b22d9c65c94871605016602c80891682395458140898e3623940318ccd2b66332c345951329622c4439b93bb041a312a031c601329501665a188e51991011e004802d000a04bc00d917d06e2016431480471686332438d858d194a018c66a83e328ea2c449868c4c80c756cc9e98cd326622c42023c629008e16045a0871b00c656cc9e98ccb2a262c42031c1212812022202cc01b1819011e10b815480130dc48be8729025e0024023800507ba00b400d8059270e0d1c42d935d00c608ec04488e50b1a0b2ca3a8c4480b345f400d812f005a0024002804706e20d1c1ee805910b64d74031823b01122394c31858d1941022662594751999016602c80b1072a19b202cc39523bd011e1b8812f000a0024016801b22fa1ca404494cb069a0d3c9be83f5012a025c05a809b072a441c8ef8ed10eaa011c372805905d209a426a83bb29e609ecb92409b82ea116204bc34d16061a441fb885b07d64d7458892ff162d02561fa87430a76166407c943b07ed02261b8812f16060024016801b22fa072c0f4935d280623cc45b935d068e4df403194f9019d018e65c8c4728ea32d2004c00900c602d48be81990bb60ccc94e40638012026c031807993224432031c01b001245f4016837d23be0e5414180bd002d00268be801b025e01e41d18009074a37242d9802d000a0dc45818063072a43942f485e70baa523413091d723ba4184208809521420c940c6885b07aa0c4a004c4690556002203cd17d005a04bc00d8079011202c42ec85dd0bc213b422c4089a3560e54155974529a645cc0cb97c680f300b400d846900c60e548d54063a2fa04bc1b882c52996508c0e58b03160e4e04587402d825e006c8be872907060e6c1cc83971d82538c1a395a52d4e00b40278096805b0d1ca71823d005a02e40909408805b431c01690e0802f005c7eb402d8556048200bc1d11ef10016097801b22fa005c1cc83830ef200140988ec11bce1bba002c005070604841358ec0800b1de401680051b92018a016c2ab0005005e00d8371162e01e438d812f002e1de48be872906e22c0c34892ff162200fc3a08075083600b49a183db0e1d00b63bc84ad104a0fc40164079825e005c00d917d06fa0dc465c95b301122d0c659935d160601e40a69305195e454464f4089ab6632cc0988079195d018e181870e804b1de46f38164802f04bc00d917d0e52005c0128087024200140318dc906060a6cb748de7022100963bc80cd069a0d1c49b4017803604bc8be80c5019a0d1c1ca917d003604bc1b880c5019a0d1c3bc837b06fa419400b808923b6052c06b812705da0ba4896874110b6478c588935d082a0094afc803107aa472430480cf99b62be4a3a8cde804b478c176912d024e5d7c8ab836b1cfe188401280cf239a439c20580e10832475206bd1db02960d1c3bc8729202a00e468080fd0ffe035c17382ef11b61d048f18b11250610548ab86210286473406792b30816472420c8b0326ee125c8ea40d78e52136c94640898e521d5c42d89af23c60bbc80a912d1a02087c401882d03b2182493091c8802f012c8be801b025e0dc4066837b06fa132c268808905da035c89680292d822c0c42d803b21ce47248f1905b028e087c304801719b632cc8ea84990681022626887050e26151c946901503ba))) (q (ReplayFast.packedGroup 6 0x150411e81b507ee358404c805a803f007c0108082803f004c00e8021003e009c2f385e522720e540da85cf0bb605a41a18157025a14e401a4027804e0072010c013003a173c013802e803f007400f85e70b9e02441a4871c803f00b400e4013803a004c117802c8027004c29d801c802700c4010801d0b9e179c01c8031003a542c0b48541036a35841fb85e70bca024c01485cf0bb61dec048824b05fe081443780132a6e02fc7b780d92a8a196c67f801e8027179c2f285cf0bb6004a01cc71d072900c6010838d003a008418a80310b9e179c2ed85e521a65dac6e182ff002500c6236801c8043008400e8349005b15041fb4021803a0084013c0f3004708c40724021803a00a42f385e5004244b480a8003043600ec8ea80e31db61d743ab89e71226478c8328413009605140758379107d008600e87d10b9e179c2ed85e502d23b04a7e824707d208ac04c8013802648d200ed0f102d24cec00e80d32d5a0084a7e8329299204ba010c169036e007403d875d01060c64ae4401d8ebe05a400e81b6803f45bc7ed908b205248e49109227242a08640a28134803b00741a380f301da1d5c00f983b0a2e1ddc01082ef0305008628090f0803f03cc394813f072a1dec384982b29720b1c123818b031e1bec0c08df7003e0a5411383b92a4d007e3629170803b1d7c00e984901e6000a00ec29d027e05a4c24807f01ea03b403d875d0eae0c5418d801f0ef60e3c87884e70366238415d84911336007200fd0d3209e62da00ec093027e017c001902924723f6c00f8e47027601b400e401f844600e403e80f501da262c9138f7b2116104c045825b028a01ba00ed0292116450417198e28033000404e4017800e007a007c001014900360a981310015001e0068007247a0e4c3bb800f035e020a007c017000e234c00681090ee6019406f87bb016e48f41c9874b0d86046c00c85a3001d006608d806501be02dc2bd8009003222acc92810c8033109c343894d003a0402006d4eb000f005c03280df0d86001c39f80910722006405b800d30e2046c007c10f009a0432003c11301be1b0c00b80650212043439f8385000e39b405b8495001e002425a842706de0294010810f09961684041872901a2216c3f7808507e6057c08040218a8e15fc0778020801f005c03280df021a1b0c0898109000e39b405b8495266a04040f98085001e043c2148023014a216c04140238ee61a1c028400f802e019406f810d0d86044c08480071cda02dc24a9335020207cc042877708664e9c00740078e7e0434160877301be005c032811b000e1cf42618023016e14b402686f5021e0214393807480470434261801700ca037c34386c30f7601dcadd94130012043c2bd848d274a23bc44f8877029e0dbc0e840198d86005c1c8968329d6003200bd13502121ee4bb7800f86de0292004c001022d001634f824105a657c40ef84f32759000600c800f000200141bd802d02da008c00b824100b2002427b87d9004e301a004c37b0012006456e402d805a005e00c8017181100b600c800906f62b74002802324aa0e0c00c800f00020dec27b8ad7004f089472a8c30804700b400cc0052972000400b800f0242002400c80ef0e190066002837d0012000400b800f0242502401193ab03021d0c0fc844107060062011c0ef031606447bc910d07360e9c8ef8003050607447eb400f801e0014a759963000a003c1638017000200243bd94fd048e52e40be830f0046006434d870f055651bc0234019800a005ca5c816d00120df455c801916ce2ebc9608bbc80330004004837d0e6e2b1427b889a801f00b400b8001001200140078045004d003e34d800506ba090400c8017000200243bd800f0ebe0aac278832d014604cc1d6400f802e0004004800f01de07f2007c0050012000400b8019008a1dec3a182ab006251dc92a8119085e1bfc007832c80630aacba2877b0e1e011434d835d048206440ca910706be011c0188d1f02660f5405180a718820e9c4928b42808f0eb40b786dd06590116120869b06ba1dec2d683ad08ea04ca00cc01700020024002802d003252542d6860508ca44e200cc02d000a002400080170032011c120804506f6015400b8001001200141bd80ef17f630d46138b4309ee01644724055887a03bc60e9234808f0ac4acc8906808b0acc9b340198032009e155802e80331a6c12089fb292a16b43a18605277a11c44228e8d1c8e2a4a00bc017003100861389222803300241bd8add034e00141bd8ad7258205b49744017b0760012000c0050122001403180f1058e16cc1bd80012eba008400b8019036a063c0c5818d1bee04ac072805529d6409c0748441245a1004844814b1a0203f44039377112e47fc29a81ed00ad006600b800500c60b1c000802128e2002404a80f1016a443404483a700060aa4153805d04fa023cbaf84a7088616c200bc063000a0b1c004809508d2000400b80892eba03c439485b30ef60dec1be94eb106e01140138de1003206441d38078804f00141638021008e11040e589a12eba0d74004877b2f761b743af80272d0253cc1d3977b0101011ebae8df12f764eaa022c77b0e5203c4a758837058e00844d094712eba0d7414182a9054e0a1413e80e52ebe110c0228df127561b740c8968129e6108c28e85d10cb63f540e88f76808b) (q (ReplayFast.packedGroup 6 0x904a3d832106d1002e0028007008e02dc0878017070e04345e880de8013005c0028007008e04a4001803502024c9c47d92ed11fe1ab42fd80a5016e043c092812301be1dbc21498bf0d2a0dbc9a28661020a132403440078006001c052836f29d60422003c003000e22940844007802e0e1c06f8687021e10a4002800700061dbc08684c51776002c98681010f2a23fc47e88fb25da0db4bd780f7027a216c38f8084800b043c002842901bd001608d810f0006005cc9494430d5a00d40804003802e044c39b80070712043400480df0006043c01e986e8007000c17e800c8007044c0068003010a001408680090236037c261800f002203da004c005008e037c0068009021a044c008c017071202dc5e8982b021d00260868005000602140068113002e0e2407b800f098a043cc0780b730ee037c004868d2e024b0cc5d400f802e1cdc3b78ec906f223ec00780290021001608681130006021400b873707124b4c47d876f000a03dc76482b911fa23fc43885f9001a3a5c261810f0236603cc3b80b701be63e40044005802e044c39b838925a623fc45b8003010a043400980050201004e31a932101bd001600694b90ef61d0439486fb058e194c35f946b2f560ee410482508007004c00280a5002e1aa4089873707124b4c47f88a330ca1224006837901ee22ec00c8101000607d494186272ac20f6406f992700122a7c14694fc8007044c00b87370712004c96988ff000a0294451801d002a044c00b87370712004c96988ff000a029400c81010d52228cc328489053e1a244e18003105e029414f85fb11fe005c354876f01be54dc0388255087d000e0028013014a0a7c089801706f203dc39483890e6e1aa496988ff11466194244800d048e0054001877b013e2a7c23f97250c2a11e406c83b303c2028401980df002e044c39b838900264b4c47f88a3000a02941bc80f7053e1aa400698d7016e014c00d40038d8a001c9c2861901be2a7c0228002802b00340898007002e1cdc1c4801325a623fc00280a500320404123829f0d12270c31d86a911466194209848906f203dc39488fd111a0494091801d0d8a0054015843107620fbc4ad86190236037c0f398d7093202dc00197c1008a0284b94857b00a616544fc80af021d000e0018021052900560898007002e1cdc1c4801325a623fc00280a50032228c1bc80f7053e007436286a930ca122400682c70ef6007c384874325664e1400a80df1ede000c010d53700962c9200fc113002e1cdc1c4801325a623fc00280a50032228c1bc80f7053e0074362800d048e1aa4c328489058e1dec382801f00425ad400ac729270a1864334804503ce120c77185110029008636280070006012c14a80cb08ee032405f80df164a0b74b4a401d8012649c06f4019800a0294006837901ee0b1c3bd946b0e8231e41dc9489000a02941bc80f7001a082400c94b8802700140068113004e010407b801111f64bb40068017305652e4087804d02da037c09493448023005cae786b1001200dc2198007002e0e244568795007a002c99a8100800b004400689a101ee1a7c120877b000e044c00b83890e6e0d7400280df0076002435892d111fa210c9cd801305fa043c005986f0219004e00b81130e6e0e2435892d111fe21dc21380b70916061c060802303ea0034120801280230034089801707121cdc35492d311fe240443888a30faa001406f8687002202dcc6b8495053a0e9cc5880ab3032043c0c298d3049900464d080df0d0e0d7400380170e6e0e2496989030fae23fc43880f705720cec3548e9d0d3e1dec09281230b660bf4087842900220eac14e98b10156043407d84490af600740058489026d0046343873707124b4c47e884311fe228c35483a7028e1b444e18413093206f4b62400d8022001c00b81130e6e0e2400692d302120dbc00788fd10860b041ca83a3009e0c42008c113001a0424041810d002e1cdc1c492d311fe23ec451836f001e23f435482c110b602142fc868300421c7c02486d102025e0c08d810f02624cd416b400d822604241608007072a005c1c4812f00220a741d1804f001a0c440168843016e23f4c5d88ad0f2a00242c281010062046a008c12f0052001c1ca8113002e0e2411e8039005e0044011826f1d424a0c239803e809f07d414e823d1a360264a644013b186004a008c0110025013604a801280971b1c0434047809e004a022c6c72f2500fe01f801280770eb40094039b18a004a01bc785002500d69c5801280634f4c009402fa692004a016c7c5002500a634d8012804f1a5c00940238556004a010c68304cd007e3898264803b212c01e401982fa0942009c00100c9003600180211ece096c00e905b21ce059c00080190fa2008c8f08013003e002c1f48083001a005a00fc3f500b60292009c01d20b6439c0108f6700060064011801323b664042f59015031e428c00f96f705b2019c86940238162477a00cc00300423d9c06d8037003a416c873801323b6059c942928701ce475402f8fb901aa1fac3f389970fe60064b558307004607ac0bb901520ca041cb7040238446478a00ccfb923aa000c0108f6704b6007482d90e70026476c00091e10b6a115c00c82e101fd008682d90e70336477a00fc9ad29ee054200ec0b3235d004e00e81b5004600740098169003e) (ReplayFast.packedGroup 2 0x1000a1de40018745000e03dc1a382c51376009494e94cb066a1344953807304060234056828d051202a40ce80bb0085001e16c800706a6020a003c109000a0614a7a8002800b000c00b810f000a001c02380b70012002c08482cd021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37728 : (runProg 6 (evenMask 217) (s37728,get4 s37728 0) p37728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h87 h96 h102 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R Z7081 u64 64),(R u1 Z4 1)⟩,⟨(R Z942 u23 23),Z4408,(R Z7815 u116 116),(R Z942 u23 23)⟩,⟨Z1818,(R Z5355 u102 102),Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6094 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3696,(R Z7285 u116 116),(R u68 Z171 68)⟩,⟨(R u87 Z1162 87),Z4656,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2026,Z5488,Z2026,Z2026⟩,⟨Z2753,(R Z6394 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R Z7479 u46 46),(R u1 Z398 1)⟩,⟨Z1342,(R (R Z4965 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2216,(R Z5675 u102 102),Z2216,Z2216⟩,⟨(R u121 Z2935 121),(R Z6658 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4170,Z7661,(R u78 Z633 78)⟩,⟨(R u30 (R Z1525 u14 14) 30),(R (R Z5052 u15 15) u79 79),(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2404,Z5800,Z2404,Z2404⟩,⟨Z3196,Z6901,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3471,(R Z7165 u116 116),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4500 u102 102),(R (R Z7838 u46 46) u116 116),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z5384,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2623,(R Z6166 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3739,(R Z7366 u46 46),(R u65 Z212 65)⟩,⟨(R u32 Z1200 32),Z4703,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2053,Z5533,Z2053,Z2053⟩,⟨(R u117 Z2788 117),Z6460,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4074 u15 15) u79 79) u102 102),Z7513,(R Z462 u14 14)⟩,⟨Z1375,(R (R (R Z4995 u15 15) u79 79) u102 102),Z1375,Z1375⟩,⟨Z2237,(R Z5697 u102 102),Z2237,Z2237⟩,⟨(R u57 Z2955 57),(R Z6706 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4273 u106 106),(R (R Z7683 u46 46) u116 116),(R u78 Z700 78)⟩,⟨(R u32 Z1614 32),(R Z5127 u102 102),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2439,Z5831,Z2439,Z2439⟩,⟨Z3245,(R Z6958 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3574,(R Z7201 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),Z4548,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1936,Z5417,Z1936,Z1936⟩,⟨Z2689,Z6242,Z2689,Z2689⟩⟩,⟨⟨Z281,Z3797,Z7417,Z281⟩,⟨(R u57 Z1248 57),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5554,Z2083,Z2083⟩,⟨(R u117 Z2846 117),Z6522,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4102 u15 15) u79 79),(R Z7565 u64 64),(R Z545 u79 79)⟩,⟨(R Z1418 u60 60),(R (R (R Z5013 u15 15) u79 79) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2285 124),Z5737,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6797,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4305,(R (R Z7728 u46 46) u116 116),(R u65 Z843 65)⟩,⟨Z1717,Z5158,Z1717,Z1717⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5947 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R u124 Z3302 124),(R Z7015 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3644,(R Z7261 u46 46),(R u4 Z152 4)⟩,⟨Z1105,Z4600,Z1105,Z1105⟩,⟨Z2003,(R Z5453 u102 102),Z2003,Z2003⟩,⟨(R u53 Z2736 53),Z6330,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3840,(R Z7443 u64 64),(R u4 Z352 4)⟩,⟨Z1302,(R (R Z4946 u15 15) u79 79),Z1302,Z1302⟩,⟨(R Z2157 u46 46),Z5580,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2906 u116 116),Z6610,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u68 Z583 68),Z4134,(R Z7619 u46 46),(R u68 Z583 68)⟩,⟨Z1487,(R (R Z5031 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2334,(R Z5768 u106 106),Z2334,Z2334⟩,⟨(R u124 (R Z3099 u116 116) 124),Z6848,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z899,Z4362,(R Z7795 u64 64),Z899⟩,⟨Z1788,(R Z5317 u106 106),Z1788,Z1788⟩,⟨Z2496,Z6018,Z2496,Z2496⟩,⟨Z3355,Z7039,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,Z7107,(R u1 Z11 1)⟩,⟨(R u87 Z956 87),Z4419,(R Z7822 u64 64),(R u87 Z956 87)⟩,⟨(R u4 Z1828 4),(R Z5361 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2576,Z6114,Z2576,Z2576⟩⟩,⟨⟨Z175,Z3713,(R (R Z7289 u46 46) u64 64),Z175⟩,⟨(R u87 Z1166 87),Z4671,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2030,Z5501,Z2030,Z2030⟩,⟨(R u53 Z2757 53),Z6406,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3910,(R Z7483 u46 46),(R u65 Z418 65)⟩,⟨Z1349,(R (R Z4970 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2221,(R Z5681 u102 102),Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R Z6669 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4185,(R Z7669 u46 46),(R Z651 u79 79)⟩,⟨(R u32 Z1560 32),(R Z5076 u102 102),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2412,Z5806,Z2412,Z2412⟩,⟨(R Z3208 u94 94),Z6911,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7171 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4510 u102 102),(R (R Z7842 u64 64) u116 116),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z5391,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2658,Z6186,Z2658,Z2658⟩⟩,⟨⟨Z225,Z3759,(R Z7386 u116 116),Z225⟩,⟨(R u87 Z1211 87),Z4716,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2062,Z5538,Z2062,Z2062⟩,⟨(R u53 Z2808 53),Z6474,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7533,(R u78 Z478 78)⟩,⟨Z1381,(R (R (R Z5000 u15 15) u79 79) u102 102),Z1381,Z1381⟩,⟨Z2241,(R Z5707 u102 102),Z2241,Z2241⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6719,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4281,Z7699,(R (R u78 Z704 78) u94 94)⟩,⟨(R u32 Z1623 32),(R Z5133 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2449 u79 79),Z5839,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3258,Z6976,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,Z7210,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4560 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1948 u46 46),Z5422,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2721 53),Z6270,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u87 Z317 87),Z3806,Z7427,(R u87 Z317 87)⟩,⟨(R u121 Z1270 121),(R (R Z4915 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z5559,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2865,Z6574,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4108 u15 15) u79 79),(R Z7577 u64 64),(R u4 Z554 4)⟩,⟨(R u124 Z1429 124),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2316 u46 46),Z5745,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3037 121),(R Z6805 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z859,Z4310,(R Z7775 u64 64),Z859⟩,⟨Z1734,Z5171,Z1734,Z1734⟩,⟨Z2484,Z5966,Z2484,Z2484⟩,⟨Z3317,Z7024,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,Z7269,(R u4 Z158 4)⟩,⟨Z1118,Z4616,Z1118,Z1118⟩,⟨Z2008,(R Z5464 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2740 117),(R Z6346 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,Z7461,(R u68 Z366 68)⟩,⟨Z1317,(R (R Z4951 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2194,(R Z5655 u102 102),Z2194,Z2194⟩,⟨(R Z2910 u116 116),(R Z6626 u64 64),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u68 Z590 68),Z4146,(R Z7625 u116 116),(R u68 Z590 68)⟩,⟨(R Z1498 u94 94),(R (R Z5036 u15 15) u79 79),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2344,(R Z5779 u106 106),Z2344,Z2344⟩,⟨(R u124 (R Z3103 u116 116) 124),(R Z6862 u64 64),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z908,(R Z4373 u102 102),Z7800,Z908⟩,⟨Z1796,Z5326,Z1796,Z1796⟩,⟨Z2500,Z6034,Z2500,Z2500⟩,⟨Z3373,(R Z7049 u46 46),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,(R Z7124 u46 46),(R u1 Z15 1)⟩,⟨Z970,(R (R Z4476 u102 102) u106 106),(R (R Z7829 u46 46) u64 64),Z970⟩,⟨(R u4 Z1836 4),Z5371,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2585,Z6134,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3726,Z7301,(R u1 Z186 1)⟩,⟨(R u87 Z1176 87),Z4680,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2040,(R Z5521 u102 102),Z2040,Z2040⟩,⟨(R u53 Z2761 53),Z6426,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4057 u15 15) u79 79),(R (R Z7488 u64 64) u116 116),(R u65 Z427 65)⟩,⟨Z1363,(R (R Z4974 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2226,(R Z5687 u102 102),Z2226,Z2226⟩,⟨(R u121 Z2943 121),Z6678,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4254,Z7675,(R u78 Z683 78)⟩,⟨(R u87 Z1594 87),Z5086,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2426 u15 15),Z5817,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3231,Z6917,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,Z7188,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z4520,(R Z7847 u64 64),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),Z5399,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2663 u116 116),Z6206,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z250 u14 14),Z3775,Z7399,(R Z250 u14 14)⟩,⟨Z1221,Z4730,Z1221,Z1221⟩,⟨Z2073,(R Z5544 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2820 53),(R Z6490 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4088 u15 15) u79 79),(R Z7545 u64 64),(R Z515 u15 15)⟩,⟨Z1389,(R (R Z5004 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2264,Z5721,Z2264,Z2264⟩,⟨Z2999,Z6740,Z2999,Z2999⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4290,Z7706,(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),Z5141,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2453 u79 79),Z5852,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3263,Z6986,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3614,Z7224,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R Z4568 u106 106),Z1079,Z1079⟩,⟨Z1982,Z5429,Z1982,Z1982⟩,⟨(R u53 Z2726 53),Z6294,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3828,Z7431,(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),(R (R Z4920 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z5565,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2883 u64 64),(R Z6588 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4116 u15 15) u79 79),Z7597,(R u4 Z561 4)⟩,⟨(R Z1441 u96 96),(R (R Z5022 u15 15) u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2321,(R Z5754 u106 106),Z2321,Z2321⟩,⟨(R u121 Z3041 121),Z6822,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z885,Z4314,(R Z7783 u46 46),Z885⟩,⟨(R Z1761 u102 102),Z5181,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2488,Z5982,Z2488,Z2488⟩,⟨Z3325,(R Z7029 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3675,Z7275,(R u68 Z163 68)⟩,⟨Z1125,Z4628,Z1125,Z1125⟩,⟨Z2014,Z5473,Z2014,Z2014⟩,⟨(R u117 Z2744 117),Z6358,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,Z7468,(R u68 Z373 68)⟩,⟨Z1330,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1330,Z1330⟩,⟨Z2200,(R Z5661 u102 102),Z2200,Z2200⟩,⟨(R u57 Z2920 57),(R Z6638 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z619,Z4154,Z7637,Z619⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R Z5041 u15 15) u79 79),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2377,(R Z5788 u106 106),Z2377,Z2377⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6871,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z915,Z4385,Z7805,Z915⟩,⟨Z1803,Z5332,Z1803,Z1803⟩,⟨Z2504,Z6054,Z2504,Z2504⟩,⟨Z3380,Z7068,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,Z7149,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4488 u102 102),Z7834,(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R Z5376 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2610 u116 116),Z6150,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z202 65),Z3733,Z7315,(R u65 Z202 65)⟩,⟨(R u87 Z1180 87),Z4692,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2046,(R Z5528 u102 102),Z2046,Z2046⟩,⟨(R u117 Z2781 117),(R Z6442 u116 116),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z436,(R (R Z4062 u15 15) u79 79),(R Z7508 u46 46),Z436⟩,⟨Z1370,(R (R (R Z4991 u15 15) u79 79) u102 102),Z1370,Z1370⟩,⟨Z2233,(R Z5692 u102 102),Z2233,Z2233⟩,⟨(R u57 Z2951 57),(R (R Z6694 u46 46) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4265 u102 102),Z7679,(R u78 Z691 78)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5106,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2432,Z5822,Z2432,Z2432⟩,⟨(R Z3235 u64 64),Z6940,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3521,Z7196,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),Z4532,(R (R Z7852 u64 64) u116 116),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),Z5406,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2672,Z6222,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z256 78),Z3782,Z7405,(R u78 Z256 78)⟩,⟨(R u57 Z1239 57),(R (R Z4906 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u102 102),(R Z5550 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6502,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4096 u15 15) u79 79),Z7558,(R Z540 u79 79)⟩,⟨Z1394,(R (R Z5008 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2273,Z5728,Z2273,Z2273⟩,⟨(R u57 Z3013 57),Z6786,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4296,(R Z7719 u46 46),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5150 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z5859,Z2463,Z2463⟩,⟨(R u124 Z3295 124),(R Z7008 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3633,Z7242,(R u4 Z144 4)⟩,⟨Z1088,(R Z4586 u106 106),Z1088,Z1088⟩,⟨Z1990,(R Z5446 u102 102),Z1990,Z1990⟩,⟨(R u53 Z2731 53),Z6314,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3833,Z7439,(R u4 Z345 4)⟩,⟨Z1288,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1288,Z1288⟩,⟨Z2145,Z5571,Z2145,Z2145⟩,⟨Z2899,(R Z6598 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z574 68),Z4126,(R Z7608 u46 46),(R u68 Z574 68)⟩,⟨Z1459,(R (R Z5027 u15 15) u79 79),Z1459,Z1459⟩,⟨Z2326,(R Z5759 u106 106),Z2326,Z2326⟩,⟨(R u124 Z3090 124),Z6826,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z890,Z4340,Z7788,Z890⟩,⟨Z1765,Z5189,Z1765,Z1765⟩,⟨Z2492,Z6002,Z2492,Z2492⟩,⟨Z3341,(R Z7034 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3689,(R Z7281 u116 116),(R u68 Z167 68)⟩,⟨(R u87 Z1157 87),Z4645,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2022,Z5479,Z2022,Z2022⟩,⟨(R u117 Z2749 117),Z6378,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z384,Z3881,(R Z7475 u46 46),Z384⟩,⟨Z1338,(R (R Z4960 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2209,(R (R Z5665 u102 102) u106 106),Z2209,Z2209⟩,⟨(R u121 Z2931 121),(R Z6652 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4160,(R Z7642 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z5046 u15 15) u79 79),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5794,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6880 u46 46) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z932,Z4398,(R Z7810 u116 116),Z932⟩,⟨Z1814,Z5338,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6078,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3386,Z7077,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7083,(R u1 Z8 1)⟩,⟨(R Z943 u23 23),Z4414,(R Z7816 u64 64),(R Z943 u23 23)⟩,⟨(R u4 Z1822 4),(R Z5356 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3707,(R Z7286 u64 64),(R u68 Z172 68)⟩,⟨(R u87 Z1163 87),Z4660,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2027,Z5493,Z2027,Z2027⟩,⟨(R u53 Z2754 53),(R Z6398 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3886,Z7480,(R u1 Z404 1)⟩,⟨Z1343,(R (R (R Z4967 u15 15) u79 79) u102 102),Z1343,Z1343⟩,⟨Z2217,(R Z5678 u102 102),Z2217,Z2217⟩,⟨(R u121 Z2936 121),Z6661,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4174,(R Z7663 u46 46),(R u78 Z634 78)⟩,⟨Z1553,(R (R Z5053 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2406,Z5801,Z2406,Z2406⟩,⟨Z3205,Z6902,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3472,(R Z7166 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4506 u102 102),(R (R Z7839 u46 46) u64 64),(R u4 Z989 4)⟩,⟨(R Z1865 u116 116),Z5386,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2634,Z6174,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z214 65),Z3750,(R Z7369 u64 64),(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),Z4704,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2055,Z5534,Z2055,Z2055⟩,⟨(R Z2805 u102 102),Z6462,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z464,(R (R (R Z4076 u15 15) u79 79) u102 102),Z7516,Z464⟩,⟨Z1377,(R (R (R Z4996 u15 15) u79 79) u102 102),Z1377,Z1377⟩,⟨Z2238,(R Z5701 u102 102),Z2238,Z2238⟩,⟨(R u57 Z2956 57),(R (R Z6710 u64 64) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4275 u106 106),(R (R Z7684 u46 46) u64 64),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5128 u102 102) u106 106),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2441,Z5833,Z2441,Z2441⟩,⟨Z3246,Z6964,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3575,Z7206,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),Z4550,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,(R Z5419 u102 102),Z1937,Z1937⟩,⟨(R Z2690 u60 60),Z6246,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3799,Z7418,(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1250 57),(R (R Z4912 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),Z5555,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6526 u116 116),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z546,(R (R Z4103 u15 15) u79 79),Z7567,Z546⟩,⟨Z1422,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1422,Z1422⟩,⟨(R u124 Z2287 124),Z5738,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6800,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4306,(R (R Z7729 u46 46) u64 64),(R u65 Z845 65)⟩,⟨Z1720,Z5164,Z1720,Z1720⟩,⟨Z2481,Z5954,Z2481,Z2481⟩,⟨Z3304,(R Z7018 u46 46),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3645,Z7262,(R u4 Z153 4)⟩,⟨Z1108,Z4602,Z1108,Z1108⟩,⟨Z2004,(R Z5454 u106 106),Z2004,Z2004⟩,⟨(R u117 Z2737 117),(R Z6334 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3854,Z7455,(R u4 Z353 4)⟩,⟨(R u30 Z1305 30),(R (R Z4947 u15 15) u79 79),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2159 u46 46),Z5583,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2907 u116 116),(R Z6614 u46 46),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u68 Z586 68),Z4136,Z7620,(R u68 Z586 68)⟩,⟨(R Z1495 u94 94),(R (R Z5032 u15 15) u79 79),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2336,(R Z5770 u106 106),Z2336,Z2336⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z6852 u46 46),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z901,Z4364,(R (R Z7796 u64 64) u116 116),Z901⟩,⟨Z1789,Z5320,Z1789,Z1789⟩,⟨Z2497,(R Z6022 u116 116),Z2497,Z2497⟩,⟨Z3357,Z7042,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R Z7114 u46 46),(R u1 Z12 1)⟩,⟨Z958,Z4420,(R Z7823 u46 46),Z958⟩,⟨(R u4 Z1831 4),(R Z5362 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2580,Z6118,Z2580,Z2580⟩⟩,⟨⟨(R u1 Z176 1),Z3718,(R Z7291 u64 64),(R u1 Z176 1)⟩,⟨(R u87 Z1169 87),Z4672,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2032,Z5502,Z2032,Z2032⟩,⟨(R u53 Z2758 53),Z6414,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3914,(R (R Z7484 u46 46) u116 116),(R u65 Z421 65)⟩,⟨Z1355,(R (R Z4971 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2222,(R Z5682 u102 102),Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z6670 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4186,Z7670,(R u78 Z679 78)⟩,⟨Z1566,Z5080,Z1566,Z1566⟩,⟨Z2413,Z5807,Z2413,Z2413⟩,⟨(R Z3209 u94 94),Z6912,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,Z7174,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4511 u102 102),(R Z7843 u46 46),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z5393,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2659,Z6190,Z2659,Z2659⟩⟩,⟨⟨Z228,Z3761,(R Z7387 u64 64),Z228⟩,⟨(R u87 Z1212 87),Z4718,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2064,Z5540,Z2064,Z2064⟩,⟨(R u53 Z2809 53),(R Z6478 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7537 u116 116),(R Z490 u106 106)⟩,⟨Z1384,(R (R (R Z5001 u15 15) u79 79) u102 102),Z1384,Z1384⟩,⟨Z2242,(R Z5716 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2977 121),Z6725,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z758,Z4284,(R Z7701 u46 46),Z758⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5134 u102 102),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2450 u79 79),Z5842,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3259,(R Z6978 u46 46),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R Z7211 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4564 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),Z5423,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2722 53),Z6274,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u87 Z323 87),Z3823,Z7428,(R u87 Z323 87)⟩,⟨(R u121 Z1271 121),(R (R Z4916 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z5560,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z6578,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4113 u15 15) u79 79),Z7582,(R u4 Z555 4)⟩,⟨(R u124 Z1430 124),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2318 u46 46),Z5746,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3038 121),Z6806,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z864,Z4311,(R Z7778 u46 46),Z864⟩,⟨Z1735,Z5174,Z1735,Z1735⟩,⟨Z2485,Z5970,Z2485,Z2485⟩,⟨Z3319,(R Z7025 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3671,(R Z7270 u116 116),(R u68 Z160 68)⟩,⟨Z1121,Z4620,Z1121,Z1121⟩,⟨Z2009,(R Z5465 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2741 117),(R Z6348 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,Z7462,(R u68 Z367 68)⟩,⟨Z1322,(R (R Z4952 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2195,(R Z5656 u102 102),Z2195,Z2195⟩,⟨(R Z2911 u116 116),(R Z6628 u64 64),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u68 Z592 68),Z4148,(R Z7627 u46 46),(R u68 Z592 68)⟩,⟨Z1499,(R (R Z5037 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2345,(R Z5782 u106 106),Z2345,Z2345⟩,⟨(R u124 (R Z3104 u116 116) 124),Z6864,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z911,(R Z4374 u102 102),(R Z7801 u116 116),Z911⟩,⟨Z1797,(R Z5328 u102 102),Z1797,Z1797⟩,⟨Z2501,Z6042,Z2501,Z2501⟩,⟨Z3375,(R Z7051 u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R Z7141 u46 46),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z4480 u102 102),(R Z7830 u116 116),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z5372,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2607 u116 116),Z6138,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u1 Z187 1),Z3727,(R Z7305 u116 116),(R u1 Z187 1)⟩,⟨(R u87 Z1177 87),Z4686,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2041,(R Z5524 u102 102),Z2041,Z2041⟩,⟨(R u53 Z2762 53),Z6430,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4058 u15 15) u79 79),Z7501,(R u65 Z428 65)⟩,⟨Z1364,(R (R Z4975 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2228,(R Z5688 u102 102),Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R Z6682 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4256,(R Z7676 u116 116),(R u78 Z685 78)⟩,⟨(R u87 Z1597 87),Z5087,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2428,Z5818,Z2428,Z2428⟩,⟨(R Z3232 u64 64),(R Z6930 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7190,(R u65 Z34 65)⟩,⟨Z1023,Z4521,(R (R Z7849 u46 46) u116 116),Z1023⟩,⟨(R u117 Z1911 117),Z5401,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2665,Z6210,Z2665,Z2665⟩⟩,⟨⟨Z251,Z3776,Z7400,Z251⟩,⟨Z1224,Z4731,Z1224,Z1224⟩,⟨Z2076,(R Z5545 u106 106),Z2076,Z2076⟩,⟨(R u117 Z2833 117),(R Z6491 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z517,(R (R Z4090 u15 15) u79 79),Z7547,Z517⟩,⟨Z1390,(R (R Z5005 u15 15) u79 79),Z1390,Z1390⟩,⟨(R Z2266 u60 60),Z5724,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3010 57),Z6742,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4291,(R Z7708 u46 46),(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),Z5144,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5855,Z2454,Z2454⟩,⟨(R u124 Z3291 124),(R Z6988 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3617,(R Z7234 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R Z4572 u106 106),Z1082,Z1082⟩,⟨Z1984,Z5430,Z1984,Z1984⟩,⟨(R u53 Z2727 53),Z6298,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3829,(R Z7432 u116 116),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R Z4937 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5566,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2893,Z6590,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4118 u15 15) u79 79),Z7599,(R u4 Z563 4)⟩,⟨Z1447,(R (R Z5023 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2322,(R Z5755 u106 106),Z2322,Z2322⟩,⟨(R u124 Z3084 124),Z6823,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z887,(R Z4324 u102 102),Z7784,Z887⟩,⟨(R Z1762 u106 106),Z5182,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2489,Z5986,Z2489,Z2489⟩,⟨Z3331,(R Z7030 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3677,(R Z7277 u64 64),(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),Z4632,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2016,Z5475,Z2016,Z2016⟩,⟨(R u117 Z2745 117),Z6366,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,Z7469,(R u68 Z377 68)⟩,⟨(R Z1335 u94 94),(R (R Z4957 u15 15) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2202,(R Z5662 u102 102),Z2202,Z2202⟩,⟨(R u57 Z2921 57),Z6642,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4156,(R Z7639 u46 46),(R (R Z620 u14 14) u15 15)⟩,⟨(R u30 Z1505 30),(R (R Z5042 u15 15) u79 79),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u78 Z2378 78),Z5789,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6873 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z916,Z4386,(R Z7806 u116 116),Z916⟩,⟨Z1805,Z5333,Z1805,Z1805⟩,⟨Z2505,Z6058,Z2505,Z2505⟩,⟨Z3382,Z7070,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,Z7160,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4489 u102 102),(R Z7835 u116 116),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z5381 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2611,(R Z6154 u46 46),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z206 65),Z3735,Z7335,(R u65 Z206 65)⟩,⟨(R u87 Z1181 87),Z4694,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2047,(R Z5530 u102 102),Z2047,Z2047⟩,⟨(R u117 Z2783 117),(R Z6446 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z440,(R (R Z4064 u15 15) u79 79),Z7509,Z440⟩,⟨Z1372,(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),Z1372,Z1372⟩,⟨Z2234,(R Z5693 u102 102),Z2234,Z2234⟩,⟨(R u57 Z2952 57),(R (R Z6698 u46 46) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4266 u102 102),(R Z7680 u116 116),(R u78 Z693 78)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5107,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2433,Z5823,Z2433,Z2433⟩,⟨Z3237,(R Z6942 u46 46),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3524,Z7197,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1044 u23 23),Z4534,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1919 u102 102),Z5407,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2673,(R Z6226 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z262 78),Z3789,Z7406,(R u78 Z262 78)⟩,⟨(R u57 Z1242 57),(R (R Z4907 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u102 102),Z5551,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u117 Z2843 117),Z6506,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4098 u15 15) u79 79),(R Z7561 u46 46),(R Z541 u79 79)⟩,⟨(R u32 Z1395 32),(R (R Z5010 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2274 124),Z5731,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3014 57),Z6787,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4298,Z7720,(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5155 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z5862,Z2472,Z2472⟩,⟨(R u124 Z3296 124),Z7009,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3637,Z7243,(R u4 Z145 4)⟩,⟨(R u30 Z1090 30),(R Z4588 u106 106),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1995,(R Z5447 u102 102),Z1995,Z1995⟩,⟨(R u53 Z2732 53),Z6318,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3835,(R Z7440 u46 46),(R u4 Z346 4)⟩,⟨(R u30 Z1294 30),(R (R Z4943 u15 15) u79 79),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2150,Z5573,Z2150,Z2150⟩,⟨Z2900,(R Z6600 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z577 68),Z4130,Z7609,(R u68 Z577 68)⟩,⟨Z1464,(R (R Z5028 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2328,(R Z5760 u106 106),Z2328,Z2328⟩,⟨(R u124 Z3091 124),(R Z6828 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z892,Z4344,(R Z7790 u64 64),Z892⟩,⟨Z1777,Z5192,Z1777,Z1777⟩,⟨Z2493,Z6006,Z2493,Z2493⟩,⟨Z3351,(R Z7035 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3690,(R Z7282 u64 64),(R u68 Z168 68)⟩,⟨(R u87 Z1158 87),Z4648,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2023,Z5481,Z2023,Z2023⟩,⟨(R u117 Z2750 117),Z6382,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z387,Z3882,Z7476,Z387⟩,⟨(R Z1339 u94 94),(R (R Z4961 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2210,(R (R Z5668 u102 102) u106 106),Z2210,Z2210⟩,⟨(R u121 Z2932 121),Z6653,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z624 u14 14),Z4162,Z7654,(R Z624 u14 14)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z5047 u15 15) u79 79),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2401,Z5795,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6882 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z938 u23 23),Z4400,(R Z7811 u64 64),(R Z938 u23 23)⟩,⟨Z1815,Z5339,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6082,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3390,(R Z7078 u46 46),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z7087,(R u1 Z9 1)⟩,⟨(R u87 Z950 87),Z4416,(R Z7819 u46 46),(R u87 Z950 87)⟩,⟨(R u4 Z1825 4),(R Z5357 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3710,(R Z7287 u46 46),(R u68 Z173 68)⟩,⟨(R u87 Z1164 87),Z4668,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2028,Z5494,Z2028,Z2028⟩,⟨(R u53 Z2755 53),(R Z6400 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z3898 u15 15) u79 79),(R Z7481 u116 116),(R u1 Z405 1)⟩,⟨Z1346,(R (R Z4968 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2219,(R Z5679 u102 102),Z2219,Z2219⟩,⟨(R u121 Z2937 121),Z6662,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4182,(R Z7666 u64 64),(R u78 Z635 78)⟩,⟨(R u32 Z1554 32),(R (R Z5056 u15 15) u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2407,Z5802,Z2407,Z2407⟩,⟨(R Z3206 u94 94),Z6904,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3475,(R Z7167 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4508 u102 102),(R Z7840 u116 116),(R u4 Z990 4)⟩,⟨Z1871,Z5389,Z1871,Z1871⟩,⟨Z2635,Z6178,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z218 65),Z3756,(R Z7375 u116 116),(R u65 Z218 65)⟩,⟨(R Z1205 u23 23),Z4708,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2056,Z5535,Z2056,Z2056⟩,⟨Z2806,Z6466,Z2806,Z2806⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4078 u15 15) u79 79),(R Z7518 u46 46),(R Z466 u14 14)⟩,⟨Z1378,(R (R (R Z4997 u15 15) u79 79) u102 102),Z1378,Z1378⟩,⟨Z2239,(R Z5703 u102 102),Z2239,Z2239⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z6712 u64 64) u116 116),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4276 u106 106),(R Z7686 u64 64),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5130 u102 102),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2444,Z5834,Z2444,Z2444⟩,⟨Z3247,Z6968,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3581,Z7207,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4552,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1945 u46 46),Z5420,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2691 u60 60),Z6258,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z303 u15 15),Z3801,(R Z7419 u46 46),(R Z303 u15 15)⟩,⟨(R u121 Z1265 121),(R (R Z4913 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),Z5557,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6530 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4104 u15 15) u79 79),(R Z7574 u46 46),(R u4 Z548 4)⟩,⟨Z1423,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1423,Z1423⟩,⟨(R Z2290 u106 106),Z5742,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6801,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4307,(R Z7731 u64 64),(R u65 Z849 65)⟩,⟨Z1723,Z5165,Z1723,Z1723⟩,⟨Z2482,Z5958,Z2482,Z2482⟩,⟨(R u124 Z3307 124),(R Z7021 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3647,(R Z7264 u64 64),(R u4 Z154 4)⟩,⟨Z1114,Z4604,Z1114,Z1114⟩,⟨Z2005,Z5457,Z2005,Z2005⟩,⟨(R u117 Z2738 117),Z6338,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3861,(R Z7457 u46 46),(R u68 Z361 68)⟩,⟨(R u30 Z1307 30),(R (R Z4948 u15 15) u79 79),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R Z2161 u46 46),Z5586,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2908 u116 116),Z6618,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4141 u102 102),(R Z7622 u64 64),(R u68 Z587 68)⟩,⟨(R Z1496 u94 94),(R (R Z5034 u15 15) u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2339,(R Z5773 u106 106),Z2339,Z2339⟩,⟨(R u124 Z3101 124),(R Z6854 u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z903,Z4366,Z7797,Z903⟩,⟨Z1793,Z5322,Z1793,Z1793⟩,⟨Z2498,(R Z6026 u64 64),Z2498,Z2498⟩,⟨Z3359,Z7045,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3425,(R Z7117 u64 64),(R u1 Z13 1)⟩,⟨(R u87 Z961 87),(R Z4472 u102 102),Z7824,(R u87 Z961 87)⟩,⟨(R u4 Z1833 4),Z5366,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2581,Z6122,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z180 1),Z3719,Z7293,(R u1 Z180 1)⟩,⟨(R u87 Z1172 87),Z4674,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2033,Z5505,Z2033,Z2033⟩,⟨(R u53 Z2759 53),Z6418,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3935 u106 106),(R (R Z7485 u46 46) u64 64),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z4972 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2223,(R Z5683 u102 102),Z2223,Z2223⟩,⟨(R u121 Z2941 121),(R Z6673 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4187,(R Z7672 u64 64),(R u78 Z680 78)⟩,⟨(R u87 Z1590 87),Z5081,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2415,Z5809,Z2415,Z2415⟩,⟨Z3211,Z6914,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z7180,(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z4512 u102 102),(R (R Z7845 u46 46) u64 64),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),Z5396,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2660 u116 116),Z6198,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z244,Z3762,(R Z7390 u116 116),Z244⟩,⟨(R u87 Z1215 87),Z4719,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2065,Z5541,Z2065,Z2065⟩,⟨(R u53 Z2817 53),(R Z6486 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7538 u64 64),Z493⟩,⟨Z1386,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1386,Z1386⟩,⟨Z2243,Z5717,Z2243,Z2243⟩,⟨(R u121 Z2979 121),(R Z6730 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4286,(R Z7703 u116 116),(R u32 Z777 32)⟩,⟨(R u1 Z1663 1),(R Z5136 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u79 79),Z5846,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3260,Z6979,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3603,Z7220,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4565 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u46 46),Z5424,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2724 53),(R Z6278 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3826,Z7429,(R Z329 u79 79)⟩,⟨(R u121 Z1274 121),(R (R Z4917 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z5562,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),Z6582,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4114 u15 15) u79 79),(R Z7586 u116 116),(R u4 Z557 4)⟩,⟨(R u124 Z1435 124),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2319 u46 46),Z5749,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z3039 121),Z6818,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z879,Z4312,(R Z7781 u64 64),Z879⟩,⟨Z1736,Z5176,Z1736,Z1736⟩,⟨Z2486,Z5974,Z2486,Z2486⟩,⟨Z3321,(R Z7026 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3672,Z7273,(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),Z4624,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2010,(R Z5467 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2742 117),Z6350,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,(R Z7464 u46 46),(R u68 Z371 68)⟩,⟨Z1328,(R (R (R Z4954 u15 15) u79 79) u102 102),Z1328,Z1328⟩,⟨Z2196,(R Z5657 u102 102),Z2196,Z2196⟩,⟨(R u57 Z2914 57),Z6630,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z599,(R Z4149 u106 106),(R (R Z7629 u46 46) u64 64),Z599⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5038 u15 15) u79 79),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2346,(R Z5784 u106 106),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6868 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z913,(R Z4375 u102 102),Z7803,Z913⟩,⟨Z1799,(R Z5330 u106 106),Z1799,Z1799⟩,⟨Z2502,Z6046,Z2502,Z2502⟩,⟨Z3376,Z7054,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3441,(R Z7144 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4481 u102 102),(R Z7831 u64 64),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z5373 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2608 u116 116),Z6142,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u1 Z192 1),Z3729,Z7308,(R u1 Z192 1)⟩,⟨(R u87 Z1178 87),Z4688,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2044,(R Z5525 u102 102),Z2044,Z2044⟩,⟨(R u53 Z2763 53),(R Z6434 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4059 u15 15) u79 79),Z7504,(R u65 Z430 65)⟩,⟨Z1368,(R (R Z4977 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2230,(R Z5689 u102 102),Z2230,Z2230⟩,⟨(R u121 Z2945 121),(R Z6686 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4257,(R Z7677 u64 64),(R u78 Z687 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5090 u102 102),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2429,Z5819,Z2429,Z2429⟩,⟨(R Z3233 u64 64),(R Z6931 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7191,Z35⟩,⟨(R u53 Z1030 53),Z4524,(R (R Z7850 u46 46) u64 64),(R u53 Z1030 53)⟩,⟨(R u117 Z1913 117),Z5402,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2667,Z6214,Z2667,Z2667⟩⟩,⟨⟨(R Z253 u14 14),Z3778,Z7402,(R Z253 u14 14)⟩,⟨(R Z1234 u96 96),Z4732,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2077 u102 102),(R Z5547 u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u117 Z2834 117),(R Z6492 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z523,(R (R Z4092 u15 15) u79 79),(R Z7553 u46 46),Z523⟩,⟨Z1391,(R (R Z5006 u15 15) u79 79),Z1391,Z1391⟩,⟨(R Z2267 u60 60),Z5725,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3011 57),Z6749,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4292,Z7712,(R u78 Z799 78)⟩,⟨(R u65 Z1694 65),Z5147,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z5856,Z2459,Z2459⟩,⟨Z3292,(R Z6991 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3619,Z7235,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1084 30),(R Z4576 u106 106),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1985,(R Z5443 u102 102),Z1985,Z1985⟩,⟨(R u53 Z2728 53),Z6302,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3830,(R Z7433 u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R Z4938 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z5568,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2894,(R Z6594 u116 116),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4119 u15 15) u79 79),(R Z7603 u116 116),(R u4 Z564 4)⟩,⟨(R u30 Z1450 30),(R (R Z5024 u15 15) u79 79),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2323,(R Z5756 u106 106),Z2323,Z2323⟩,⟨(R u124 Z3085 124),Z6824,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z888,Z4328,(R Z7786 u64 64),Z888⟩,⟨(R (R Z1763 u102 102) u106 106),Z5183,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2490,Z5994,Z2490,Z2490⟩,⟨Z3337,(R Z7031 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3682,(R Z7279 u46 46),(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),Z4636,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2018,Z5476,Z2018,Z2018⟩,⟨(R u117 Z2747 117),Z6370,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,(R Z7472 u116 116),(R u68 Z378 68)⟩,⟨(R Z1336 u94 94),(R (R Z4958 u15 15) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2207,(R (R Z5663 u102 102) u106 106),Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R Z6646 u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4157,Z7640,(R (R Z621 u14 14) u15 15)⟩,⟨(R u30 Z1507 30),(R (R Z5043 u15 15) u79 79),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u78 Z2384 78),Z5790,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6877 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z917,Z4389,(R Z7807 u64 64),Z917⟩,⟨Z1808,Z5334,Z1808,Z1808⟩,⟨Z2506,Z6070,Z2506,Z2506⟩,⟨Z3384,Z7071,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R Z7162 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z4492 u102 102),(R Z7836 u64 64),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5382,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2613,Z6158,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3737,(R Z7341 u116 116),(R u65 Z207 65)⟩,⟨Z1182,Z4696,Z1182,Z1182⟩,⟨Z2050,(R Z5531 u102 102),Z2050,Z2050⟩,⟨(R u117 Z2784 117),(R Z6448 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z450,(R (R Z4066 u15 15) u79 79),(R Z7510 u116 116),Z450⟩,⟨Z1373,(R (R (R Z4993 u15 15) u79 79) u102 102),Z1373,Z1373⟩,⟨Z2235,(R Z5694 u102 102),Z2235,Z2235⟩,⟨(R u57 Z2953 57),(R (R Z6700 u46 46) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4268 u102 102),(R Z7681 u64 64),(R u78 Z696 78)⟩,⟨(R u32 Z1611 32),Z5109,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2435,Z5824,Z2435,Z2435⟩,⟨Z3243,(R Z6944 u116 116),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3546,(R Z7198 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4536,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1925,Z5411,Z1925,Z1925⟩,⟨Z2678,Z6234,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z268 78),Z3794,(R Z7407 u46 46),(R u78 Z268 78)⟩,⟨(R u57 Z1244 57),(R (R (R Z4909 u15 15) u79 79) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2081,Z5552,Z2081,Z2081⟩,⟨(R u117 Z2844 117),Z6510,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z543,(R (R Z4100 u15 15) u79 79),(R (R Z7562 u46 46) u116 116),Z543⟩,⟨Z1396,(R (R Z5011 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u124 Z2276 124),Z5732,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3015 57),Z6788,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z828 1),Z4299,(R Z7723 u46 46),(R u1 Z828 1)⟩,⟨Z1706,(R Z5156 u106 106),Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z5868,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3298,Z7010,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3641,(R Z7244 u46 46),(R u4 Z146 4)⟩,⟨(R u30 Z1093 30),Z4592,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1998,(R Z5448 u102 102),Z1998,Z1998⟩,⟨(R u53 Z2734 53),Z6322,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3837,Z7441,(R u4 Z347 4)⟩,⟨(R u30 Z1299 30),(R (R Z4944 u15 15) u79 79),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2151,Z5575,Z2151,Z2151⟩,⟨Z2901,Z6602,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z580 68),Z4132,Z7615,(R u68 Z580 68)⟩,⟨Z1473,(R (R Z5029 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2330,(R Z5766 u106 106),Z2330,Z2330⟩,⟨(R u124 Z3094 124),Z6833,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z895,Z4352,(R Z7791 u46 46),Z895⟩,⟨Z1782,(R Z5315 u102 102),Z1782,Z1782⟩,⟨Z2494,Z6010,Z2494,Z2494⟩,⟨Z3352,(R (R Z7036 u64 64) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3691,(R Z7283 u46 46),(R u68 Z169 68)⟩,⟨(R u87 Z1160 87),Z4651,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2024,Z5482,Z2024,Z2024⟩,⟨(R u117 Z2751 117),(R Z6386 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R Z7477 u116 116),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),(R (R Z4962 u15 15) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2212,(R (R Z5670 u102 102) u106 106),Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z6654,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4164,(R Z7656 u46 46),(R u78 Z631 78)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z5049 u15 15) u79 79),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2402,Z5796,Z2402,Z2402⟩,⟨Z3158,Z6884,Z3158,Z3158⟩⟩,⟨⟨(R Z940 u23 23),Z4404,(R Z7812 u46 46),(R Z940 u23 23)⟩,⟨Z1816,(R Z5352 u102 102),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6086 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3412,Z7079,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3420,Z7089,(R u1 Z10 1)⟩,⟨(R u87 Z954 87),Z4417,Z7820,(R u87 Z954 87)⟩,⟨(R u4 Z1827 4),(R Z5359 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2560,Z6110,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z174 68),Z3712,(R (R Z7288 u46 46) u116 116),(R u68 Z174 68)⟩,⟨(R u87 Z1165 87),Z4670,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2029,Z5498,Z2029,Z2029⟩,⟨(R u53 Z2756 53),Z6402,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3902,(R Z7482 u64 64),(R u65 Z415 65)⟩,⟨Z1347,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1347,Z1347⟩,⟨Z2220,(R Z5680 u102 102),Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R Z6666 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z644,Z4184,Z7668,Z644⟩,⟨(R u32 Z1557 32),Z5074,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2409,Z5803,Z2409,Z2409⟩,⟨(R Z3207 u94 94),Z6909,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7169 u46 46) u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4509 u102 102),(R Z7841 u64 64),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z5390,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,Z6182,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z219 65),Z3758,Z7378,(R u65 Z219 65)⟩,⟨(R u87 Z1209 87),Z4714,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2061,Z5536,Z2061,Z2061⟩,⟨(R u53 Z2807 53),Z6470,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4080 u15 15) u79 79),Z7531,(R u78 Z472 78)⟩,⟨Z1379,(R (R (R Z4998 u15 15) u79 79) u102 102),Z1379,Z1379⟩,⟨Z2240,(R Z5704 u102 102),Z2240,Z2240⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6716,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4280,(R (R Z7687 u64 64) u116 116),(R (R u78 Z703 78) u94 94)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5131 u102 102),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2448,Z5837,Z2448,Z2448⟩,⟨Z3257,(R Z6970 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z7209,Z88⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4556 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1946 u46 46),(R Z5421 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2692 u60 60),Z6262,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3803,Z7423,(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1268 121),(R (R Z4914 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z5558,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,Z6570,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4106 u15 15) u79 79),(R Z7576 u116 116),(R u4 Z551 4)⟩,⟨(R u124 Z1424 124),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2295,Z5743,Z2295,Z2295⟩,⟨(R u121 Z3036 121),Z6803,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4308,(R Z7772 u46 46),(R u65 Z851 65)⟩,⟨Z1729,Z5168,Z1729,Z1729⟩,⟨Z2483,Z5962,Z2483,Z2483⟩,⟨(R Z3314 u96 96),(R Z7023 u46 46),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3649,(R Z7268 u46 46),(R u4 Z156 4)⟩,⟨Z1115,Z4608,Z1115,Z1115⟩,⟨Z2007,Z5462,Z2007,Z2007⟩,⟨(R u117 Z2739 117),(R Z6342 u116 116),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R Z7460 u64 64),(R u68 Z365 68)⟩,⟨Z1316,(R (R Z4950 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2189,(R (R Z5653 u102 102) u106 106),Z2189,Z2189⟩,⟨Z2909,(R Z6622 u116 116),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z589 68),(R Z4142 u102 102),Z7624,(R u68 Z589 68)⟩,⟨(R Z1497 u94 94),(R (R Z5035 u15 15) u79 79),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2342,(R Z5778 u106 106),Z2342,Z2342⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z6855 u64 64),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z905,Z4368,(R Z7799 u46 46),Z905⟩,⟨Z1794,Z5323,Z1794,Z1794⟩,⟨Z2499,Z6030,Z2499,Z2499⟩,⟨Z3372,Z7048,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,Z7122,(R u1 Z14 1)⟩,⟨Z967,(R (R Z4473 u102 102) u106 106),(R Z7827 u46 46),Z967⟩,⟨(R u4 Z1834 4),Z5369,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2582,Z6126,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z181 1),Z3725,Z7299,(R u1 Z181 1)⟩,⟨(R u87 Z1173 87),Z4676,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2038,Z5508,Z2038,Z2038⟩,⟨(R u53 Z2760 53),Z6422,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4052 u15 15) u79 79),(R Z7487 u64 64),(R u65 Z424 65)⟩,⟨Z1361,(R (R Z4973 u15 15) u79 79),Z1361,Z1361⟩,⟨Z2224,(R Z5686 u102 102),Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R Z6674 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4188,(R Z7674 u46 46),(R u78 Z682 78)⟩,⟨Z1592,Z5084,Z1592,Z1592⟩,⟨Z2418,Z5816,Z2418,Z2418⟩,⟨Z3230,(R Z6916 u64 64),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7186 u116 116),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z4516 u106 106),(R Z7846 u116 116),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),Z5397,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2661 u116 116),Z6202,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z249 u14 14),Z3763,(R (R Z7394 u46 46) u64 64),(R Z249 u14 14)⟩,⟨(R u87 Z1218 87),Z4720,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2066,(R Z5542 u106 106),Z2066,Z2066⟩,⟨(R u53 Z2818 53),(R Z6489 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4086 u15 15) u79 79),(R Z7542 u46 46),(R Z514 u15 15)⟩,⟨Z1387,(R (R Z5003 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2249,Z5718,Z2249,Z2249⟩,⟨(R u121 Z2981 121),Z6733,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u32 Z778 32),Z4288,(R Z7704 u64 64),(R u32 Z778 32)⟩,⟨Z1680,(R Z5137 u102 102),Z1680,Z1680⟩,⟨(R Z2452 u79 79),Z5849,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3261,(R Z6981 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,Z7221,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z4567 u106 106),Z1076,Z1076⟩,⟨Z1977,Z5425,Z1977,Z1977⟩,⟨(R u53 Z2725 53),(R Z6286 u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z334,Z3827,(R Z7430 u46 46),Z334⟩,⟨(R u121 Z1276 121),(R (R Z4919 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z5564,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),(R Z6586 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4115 u15 15) u79 79),(R Z7587 u64 64),(R u4 Z560 4)⟩,⟨(R u124 Z1436 124),(R (R Z5021 u15 15) u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2320 u46 46),Z5752,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z3040 121),Z6821,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z882,Z4313,Z7782,Z882⟩,⟨(R (R Z1760 u102 102) u106 106),Z5177,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2487,Z5978,Z2487,Z2487⟩,⟨Z3323,Z7028,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3674,(R Z7274 u46 46),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),Z4626,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2012,(R Z5472 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2743 117),Z6354,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R Z7466 u116 116),(R u68 Z372 68)⟩,⟨Z1329,(R (R Z4955 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2198,(R Z5659 u102 102),Z2198,Z2198⟩,⟨(R u57 Z2917 57),Z6634,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z618,(R Z4152 u106 106),(R Z7631 u64 64),Z618⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z5040 u15 15) u79 79),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2347,(R Z5785 u106 106),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6870 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z914,Z4380,(R Z7804 u46 46),Z914⟩,⟨Z1802,Z5331,Z1802,Z1802⟩,⟨Z2503,Z6050,Z2503,Z2503⟩,⟨Z3378,(R Z7066 u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,(R Z7148 u46 46),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4484 u102 102),(R Z7833 u46 46),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z5375 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2609 u116 116),Z6146,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u1 Z193 1),Z3732,Z7311,(R u1 Z193 1)⟩,⟨(R u87 Z1179 87),Z4690,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2045,(R Z5526 u102 102),Z2045,Z2045⟩,⟨(R u117 Z2780 117),Z6438,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4060 u15 15) u79 79),Z7507,(R u65 Z431 65)⟩,⟨Z1369,(R (R Z4978 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2232,(R Z5691 u102 102),Z2232,Z2232⟩,⟨Z2946,(R Z6690 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z689 78),Z4260,(R Z7678 u46 46),(R u78 Z689 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5105 u106 106),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2430,Z5821,Z2430,Z2430⟩,⟨(R Z3234 u64 64),Z6934,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3505,Z7194,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z4528,(R (R (R Z7851 u46 46) u64 64) u116 116),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z5404,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2669,(R Z6218 u46 46),Z2669,Z2669⟩⟩,⟨⟨(R Z254 u14 14),Z3780,Z7404,(R Z254 u14 14)⟩,⟨Z1235,(R (R Z4905 u15 15) u79 79),Z1235,Z1235⟩,⟨(R Z2078 u102 102),(R Z5549 u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u117 Z2835 117),Z6498,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z535,(R (R Z4094 u15 15) u79 79),Z7554,Z535⟩,⟨Z1393,(R (R Z5007 u15 15) u79 79),Z1393,Z1393⟩,⟨(R Z2268 u60 60),Z5726,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3012 57),Z6781,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4295,Z7715,(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),(R Z5148 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z5858,Z2461,Z2461⟩,⟨Z3293,(R Z7005 u46 46),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3629,(R Z7237 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1087 30),(R Z4584 u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1986,(R (R Z5444 u102 102) u106 106),Z1986,Z1986⟩,⟨(R u53 Z2729 53),Z6306,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3831,Z7438,(R u4 Z341 4)⟩,⟨Z1282,(R (R (R Z4940 u15 15) u79 79) u102 102),Z1282,Z1282⟩,⟨Z2138,Z5570,Z2138,Z2138⟩,⟨Z2895,(R Z6597 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4120 u15 15) u79 79),(R Z7604 u64 64),(R u4 Z566 4)⟩,⟨(R u30 Z1453 30),(R (R Z5025 u15 15) u79 79),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2325,(R Z5757 u106 106),Z2325,Z2325⟩,⟨(R u124 Z3088 124),(R Z6825 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z889,(R Z4332 u106 106),(R Z7787 u46 46),Z889⟩,⟨(R (R Z1764 u102 102) u106 106),Z5186,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2491,Z5998,Z2491,Z2491⟩,⟨Z3339,(R (R Z7033 u46 46) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,Z7280,(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),Z4644,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2021,Z5477,Z2021,Z2021⟩,⟨(R u117 Z2748 117),Z6374,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3880,(R Z7473 u64 64),(R u68 Z379 68)⟩,⟨(R Z1337 u94 94),(R (R Z4959 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2208,(R (R Z5664 u102 102) u106 106),Z2208,Z2208⟩,⟨(R u121 Z2930 121),(R Z6650 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4158,(R Z7641 u116 116),(R (R Z622 u14 14) u15 15)⟩,⟨(R u30 Z1509 30),(R (R Z5045 u15 15) u79 79),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u78 Z2390 78),Z5792,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6878 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z926,Z4390,Z7809,Z926⟩,⟨Z1813,Z5336,Z1813,Z1813⟩,⟨Z2507,Z6074,Z2507,Z2507⟩,⟨Z3385,Z7076,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3470,Z7164,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4496 u102 102),(R Z7837 u46 46),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z5383,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2621,(R Z6162 u116 116),Z2621,Z2621⟩⟩,⟨⟨(R u65 Z208 65),Z3738,(R Z7342 u64 64),(R u65 Z208 65)⟩,⟨(R u32 Z1197 32),Z4702,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2052,(R Z5532 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2786 117),Z6450,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4068 u15 15) u79 79),(R Z7511 u64 64),(R Z461 u14 14)⟩,⟨Z1374,(R (R (R Z4994 u15 15) u79 79) u102 102),Z1374,Z1374⟩,⟨Z2236,(R Z5696 u102 102),Z2236,Z2236⟩,⟨(R u57 Z2954 57),(R Z6702 u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4272,(R Z7682 u46 46),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 Z1612 32),Z5114,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2438,Z5827,Z2438,Z2438⟩,⟨Z3244,(R Z6945 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3550,(R Z7200 u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),Z4540,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z5414,Z1928,Z1928⟩,⟨Z2679,Z6238,Z2679,Z2679⟩⟩,⟨⟨(R Z277 u102 102),Z3795,(R Z7409 u116 116),(R Z277 u102 102)⟩,⟨(R u57 Z1245 57),(R (R Z4910 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2082 u102 102),Z5553,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6518 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4101 u15 15) u79 79),(R (R Z7563 u46 46) u64 64),(R Z544 u79 79)⟩,⟨(R u32 Z1399 32),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2278 124),Z5736,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6789 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4300,(R Z7727 u46 46),(R u65 Z840 65)⟩,⟨Z1712,Z5157,Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),Z5871,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R u124 Z3301 124),Z7013,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3642,Z7259,(R u4 Z147 4)⟩,⟨Z1103,Z4596,Z1103,Z1103⟩,⟨Z2001,(R Z5449 u102 102),Z2001,Z2001⟩,⟨(R u53 Z2735 53),Z6326,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3839,(R Z7442 u116 116),(R u4 Z351 4)⟩,⟨(R u30 Z1300 30),(R (R Z4945 u15 15) u79 79),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2156,Z5576,Z2156,Z2156⟩,⟨Z2905,Z6606,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z581 68),Z4133,(R Z7617 u64 64),(R u68 Z581 68)⟩,⟨Z1485,(R (R Z5030 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2332,(R Z5767 u106 106),Z2332,Z2332⟩,⟨(R u124 Z3097 124),(R Z6835 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z897,Z4356,(R (R Z7793 u46 46) u64 64),Z897⟩,⟨Z1787,Z5316,Z1787,Z1787⟩,⟨Z2495,(R Z6014 u46 46),Z2495,Z2495⟩,⟨Z3353,Z7038,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3692,Z7284,(R u68 Z170 68)⟩,⟨(R u87 Z1161 87),Z4652,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2025,Z5483,Z2025,Z2025⟩,⟨(R u117 Z2752 117),Z6390,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R Z7478 u64 64),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z4964 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2215,(R (R Z5671 u102 102) u106 106),Z2215,Z2215⟩,⟨(R u121 Z2934 121),Z6655,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4166,(R Z7659 u64 64),(R u78 Z632 78)⟩,⟨(R u30 Z1518 30),(R (R Z5050 u15 15) u79 79),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2403,Z5797,Z2403,Z2403⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6900 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z941,Z4406,(R (R Z7814 u46 46) u64 64),Z941⟩,⟨Z1817,(R (R Z5353 u102 102) u106 106),Z1817,Z1817⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6090,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R Z7080 u116 116),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37728 ok37728)
