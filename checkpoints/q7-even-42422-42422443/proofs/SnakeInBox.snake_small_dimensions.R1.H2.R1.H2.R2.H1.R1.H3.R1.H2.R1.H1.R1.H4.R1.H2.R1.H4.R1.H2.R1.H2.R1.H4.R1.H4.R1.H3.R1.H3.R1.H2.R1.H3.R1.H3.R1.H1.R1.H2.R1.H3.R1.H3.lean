import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 122056931524646) (lf 90117)) (node (lf 6641602578041397330052) (lf 126452763508832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 8855473085556978401338) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915945) (lf 999913473130086480) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1384581) (lf 3457381) (lf 127556503011396) (lf 1384581)) (node (lf 97318390292621) (lf 94563234922540) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 9298185953719744233562) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 6493929531958414721038) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 1035922479140667397) (lf 10403094675) (lf 10403094675)) (node (lf 64325524332597) (lf 837768491972378676) (lf 64325524332597) (lf 64325524332597)) (node (lf 1117012018962432152) (lf 1022405085873045518) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549813) (lf 8191345242015231868948) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094669) (lf 102261024309253) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860077) (lf 1035945568885194806) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287299617) (lf 1022418281489170468) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544902398014) (lf 127553684439066) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597573) (lf 3244349) (lf 1044936275599523896) (lf 1597573)) (node (lf 1384489) (lf 1080989263820882020) (lf 1384489) (lf 1384489)) (node (lf 119860392116362) (lf 1080983764853276750) (lf 119860392116362) (lf 119860392116362)) (node (lf 893003) (lf 16846127196) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 3408241) (lf 127557308317776) (lf 10403045515)) (node (lf 12819243151) (lf 9150422824656682041388) (lf 12819243151) (lf 12819243151)) (node (lf 990910679371776148) (lf 1117019159478976608) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507057856721) (lf 7674638246268285353998) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220755) (lf 98965106835508) (lf 1220755) (lf 1220755)) (node (lf 1098977826827436180) (lf 963869282746941492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 1022435872601735188) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712130791) (lf 7674593214670058078230) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214780943) (lf 1144016568860000314) (lf 2214780943) (lf 2214780943)) (node (lf 12819243169) (lf 139646433230902) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076773038304280612) (lf 1022438072832983078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 8191210140623480274976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3359055) (lf 12751192124) (lf 1155205)) (node (lf 12416524453) (lf 1144040758250029158) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534087) (lf 1135039055815114830) (lf 52232104534087) (lf 52232104534087)) (node (lf 1958091) (lf 8117243009348296425484) (lf 1958091) (lf 1958091))) (node (node (lf 9961593089371192508422) (lf 3473785) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695672337) (lf 9150566939844758159404) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110882003) (lf 9372081021903331885156) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 8191291195521168441358) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 1144013270325116980) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 1135006070466150452) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690001999) (lf 1044959918186889238) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905641238713) (lf 8117450180428713984022) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613844508694) (lf 136348368306254) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1613893) (lf 102261024473146) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1022435875017654328) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227925) (lf 122056528871456) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598023) (lf 3359067) (lf 7969930293024530235454) (lf 598023)) (node (lf 12550758563) (lf 1144052852273938437) (lf 12550758563) (lf 12550758563)) (node (lf 16107839688) (lf 9298185951520720978006) (lf 16107839688) (lf 16107839688)) (node (lf 1024109) (lf 855760899175579660) (lf 1024109) (lf 1024109))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 9150666019036560490540) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1022408384273760268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 8191093040436098662420) (lf 1859763) (lf 1859763))) (node (node (lf 14563877013) (lf 131948911968261) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 102259816349750) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612375) (lf 1022413883174158368) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056411) (lf 87971265249306) (lf 2056411) (lf 2056411))) (node (node (lf 12013887651) (lf 119855693693018) (lf 12013887651) (lf 12013887651)) (node (lf 963880284776317062) (lf 8412697184591615311930) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642341) (lf 16845881406) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 114360215797796) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 999895880608219184) (lf 286727)) (node (lf 8412526040113757855876) (lf 136347495694341) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399365) (lf 9150666026733141884986) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 13959454800) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1646737) (lf 3424615) (lf 118760544075846) (lf 1646737)) (node (lf 792728653582860428) (lf 1026915279751790636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832836819) (lf 9150666044325327929434) (lf 14832836819) (lf 14832836819)) (node (lf 1958119) (lf 5903651735997144842254) (lf 1958119) (lf 1958119))) (node (node (lf 12013723795) (lf 1080958477629521964) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 8412553066105004310580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 50033349713947) (lf 1022431474152505358) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023543) (lf 5903651740395191353366) (lf 2023543) (lf 2023543))) (node (node (lf 14832378005) (lf 1026922978548154426) (lf 14832378005) (lf 14832378005)) (node (lf 1423205656064065580) (lf 1144031961552699446) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 12986944728738332016672) (lf 1022435873675477028) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 140203773386943) (lf 91270202834976) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597575) (lf 3547567) (lf 8117459206319666413624) (lf 1597575)) (node (lf 7046766631) (lf 1135032459349426276) (lf 7046766631) (lf 7046766631)) (node (lf 6241787917) (lf 131948912312398) (lf 6241787917) (lf 6241787917)) (node (lf 909355) (lf 15571116136) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 3506545) (lf 127557845188696) (lf 13624369291)) (node (lf 12819161231) (lf 1026915279751987244) (lf 12819161231) (lf 12819161231)) (node (lf 1098999269854576788) (lf 1135039055815114848) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1085498367919587536) (lf 101164599672846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12147957909) (lf 1026919680013271092) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930775) (lf 9298122882434240004148) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725987057755) (lf 16845537300) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781975) (lf 96767089967126) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375612431) (lf 117656804573262) (lf 6375612431) (lf 6375612431)) (node (lf 12752191648) (lf 1135032458745249846) (lf 12752191648) (lf 12752191648)) (node (lf 134705812644005) (lf 16845684774) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227913) (lf 8560172043696106668064) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3490127) (lf 13288128572) (lf 1105927)) (node (lf 15637881001) (lf 1135039056419192944) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929432590) (lf 1144052852273938510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056395) (lf 7674566187574735667212) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 3375485) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 1035922479141093420) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881943) (lf 9372081023002843512934) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056437) (lf 8191345238716696985614) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 117656670355510) (lf 5972893719) (lf 5972893719)) (node (lf 94300641405253634983526424) (lf 9150611980239078457396) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510338127) (lf 1022418280818081818) (lf 6510338127) (lf 6510338127)) (node (lf 1121531563521933496) (lf 108861718052886) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6509830161) (lf 138547525812302) (lf 6509830161) (lf 6509830161)) (node (lf 15369576645) (lf 1116994970222968890) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394278) (lf 16845832248) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162391) (lf 96768029491236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3490139) (lf 8117540274411494113342) (lf 598033)) (node (lf 33538393350187) (lf 810742494550982700) (lf 33538393350187) (lf 33538393350187)) (node (lf 131955422724240) (lf 9298239994716249522262) (lf 131955422724240) (lf 131955422724240)) (node (lf 16980517101) (lf 8191237151226128269324) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 810742499852582956) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 9372062976718496792620) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 1022421578413490188) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389599349) (lf 7010591491709087449108) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 136348502523958) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1135009369000722486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17047478490) (lf 1022424878290599968) (lf 17047478490) (lf 17047478490)) (node (lf 14020088513050675347516) (lf 96767358402586) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88253503491431971867082756) (lf 1035947767908483077) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 9298140900131284402234) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738601) (lf 15235317828) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309863) (lf 127554355527716) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 108863462883376) (lf 548875)) (node (lf 10847144904496058220550) (lf 138546787385349) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638077641) (lf 9372062984415078187066) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 999917871176597592) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793767374980) (lf 3260777) (lf 127556637229126) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 1144008871808253996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832836805) (lf 9372063002007264231514) (lf 14832836805) (lf 14832836805)) (node (lf 62129454063665) (lf 6493974567954688507918) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 1135001673158066220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 9297996781644673400884) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584816600607743361050) (lf 1022405086275698708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147447) (lf 6789122477532624715798) (lf 8121147447) (lf 8121147447))) (node (node (lf 120957017735316) (lf 1080966174076698682) (lf 120957017735316) (lf 120957017735316)) (node (lf 8523341883) (lf 1080983764853276726) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 16845668388) (lf 811043) (lf 811043)) (node (lf 1148555359906676926) (lf 8560118000500578123808) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335443) (lf 3260741) (lf 8191345261806441168952) (lf 1335443)) (node (lf 3825606697) (lf 1080990363466727526) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688330010636) (lf 1035953265466703950) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 109412288176133264657432618) (lf 78074720927756) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 3473779) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780697633505422) (lf 963864884700430380) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 52232775721031) (lf 1144052852273938528) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367650955440) (lf 8191210130727875624974) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3691175955) (lf 1035926879268028468) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 8486484157588052852788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810651) (lf 1022418280549646358) (lf 1810651) (lf 1810651)) (node (lf 66527500640313) (lf 936831191234347030) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375563287) (lf 9060483150) (lf 6375563287) (lf 6375563287)) (node (lf 4765294659) (lf 1135033558256894006) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1130525564072607792) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 7969930276531855818784) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3473751) (lf 14496235580) (lf 581639)) (node (lf 3959775243) (lf 1144046255808168048) (lf 3959775243) (lf 3959775243)) (node (lf 7583965263) (lf 9150566962934502342742) (lf 7583965263) (lf 7583965263)) (node (lf 1941613) (lf 7305649320498383061004) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 1450129) (lf 1144008871808598060) (lf 1450129) (lf 1450129)) (node (lf 118211661586583) (lf 9372081032898448162936) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 7674521155976508391444) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 6442893317) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 9150620987438333214772) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 1022425977399590938) (lf 6376087639) (lf 6376087639)) (node (lf 1121530463204868280) (lf 114359276273686) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2617548835) (lf 117656670437462) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 963872581281824826) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 124809065988156) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 101166076067876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869320014184452) (lf 3408225) (lf 122058542137406) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 8043591158634331406380) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839151171) (lf 9372081014206750490710) (lf 5839151171) (lf 5839151171)) (node (lf 16980484269) (lf 114358605185036) (lf 16980484269) (lf 16980484269))) (node (node (lf 7674638256168252850316) (lf 94566926106668) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 981883680853508148) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 1022438071088152588) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389566517) (lf 999880487445430292) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 139646903238710) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 125351037091894) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690051153) (lf 1022438072430329888) (lf 53332690051153) (lf 53332690051153)) (node (lf 1139548161054703836) (lf 104463939911706) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517145063587) (lf 1135026961791287386) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286983) (lf 1080966172667281466) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205487591464) (lf 1022438074980466758) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211569) (lf 8560118003799113007142) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 120958090969136) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 139647037456480) (lf 11342766243) (lf 11342766243)) (node (lf 745547) (lf 1080981565829988430) (lf 745547) (lf 745547)) (node (lf 9150666052579047833768) (lf 16846094424) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9597722763) (lf 3457387) (lf 8191345275000580702288) (lf 9597722763)) (node (lf 11879669903) (lf 837764095133827116) (lf 11879669903) (lf 11879669903)) (node (lf 16443449493) (lf 1117018059967332448) (lf 16443449493) (lf 16443449493)) (node (lf 13577312604388730732592) (lf 87970459942926) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182836929063844724740) (lf 837768495663366196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 828761849185206420) (lf 1116991671688085556) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245001371) (lf 124804502355988) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798679) (lf 87970996813846) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813719) (lf 1135009369000722437) (lf 2214813719) (lf 2214813719)) (node (lf 2089151) (lf 125351037239350) (lf 2089151) (lf 2089151)) (node (lf 1859747) (lf 1022424878693253158) (lf 1859747) (lf 1859747)) (node (lf 3227907) (lf 10737909792) (lf 3227907) (lf 3227907)))) (node (node (node (lf 106501) (lf 3342663) (lf 936853181466918972) (lf 106501)) (node (lf 11879653543) (lf 1135033558861054054) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139599) (lf 1080990361923141710) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941707) (lf 6051207673089068548108) (lf 1941707) (lf 1941707))) (node (node (lf 774698310208405636) (lf 3375481) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176731336846) (lf 9371909854331165917228) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 103367511432038939215151174) (lf 9150666049822886068324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958515) (lf 7674737325460087685134) (lf 958515) (lf 958515))) (node (node (lf 83573018345606) (lf 1116991671687872519) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339772813353) (lf 9371927873127721943092) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690034775) (lf 1022435872735952918) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543862660726840) (lf 8117423158830949711894) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228046863) (lf 126452763508814) (lf 4228046863) (lf 4228046863)) (node (lf 13624729795) (lf 1135043453861691446) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 124806918275128) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162383) (lf 114359947362336) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3227993) (lf 15570108476) (lf 1630343)) (node (lf 11611234443) (lf 1135043454599921784) (lf 11611234443) (lf 11611234443)) (node (lf 7584096337) (lf 1117010363385905238) (lf 7584096337) (lf 7584096337)) (node (lf 7584194605) (lf 91268860657676) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 9298185928430976794668) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 1022399588180606988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 7969714097152671875092) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 125353251864630) (lf 10805780631) (lf 10805780631)) (node (lf 16711622825) (lf 9372026952319524274228) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418639) (lf 1044959918455324698) (lf 69825364418639) (lf 69825364418639)) (node (lf 1007707) (lf 122055857782806) (lf 1007707) (lf 1007707))) (node (node (lf 11476967587) (lf 1080981567239487574) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9150548933142830039098) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 138003608223804) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211553) (lf 11006345252) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384583) (lf 3514795) (lf 114362363281476) (lf 1384583)) (node (lf 59927477723173) (lf 9150395803058917769260) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794259) (lf 1135026961187078234) (lf 1794259) (lf 1794259)) (node (lf 7584211023) (lf 122055186694156) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 94566926254124) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834773) (lf 1080962874132054068) (lf 33538661834773) (lf 33538661834773)) (node (lf 136903762043081) (lf 15234859020) (lf 136903762043081) (lf 136903762043081)) (node (lf 2040053) (lf 107762072190996) (lf 2040053) (lf 2040053))) (node (node (lf 981886983751221386) (lf 963872580610506757) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126002723126591642) (lf 139646433083446) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332689952801) (lf 15235022880) (lf 53332689952801) (lf 53332689952801)) (node (lf 1139548161054703836) (lf 118757591285786) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413531813) (lf 125351037239301) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028805) (lf 8486529196882861523002) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 16845946950) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375413) (lf 104464745218086) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 127554489745446) (lf 155653)) (node (lf 8412490009117514285188) (lf 126452897726560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 9150620990736868098106) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803301) (lf 1022439175163199568) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1646725) (lf 3506533) (lf 8191291226307494019142) (lf 1646725)) (node (lf 97318390243469) (lf 963864884029079596) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 8855473103149164445786) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 8117243010447808053262) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 1035922481221517356) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 7896044232040197341236) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1022413881966198798) (lf 1794139) (lf 1794139)) (node (lf 2007269) (lf 120956211920916) (lf 2007269) (lf 2007269))) (node (node (lf 14832328853) (lf 102263507648570) (lf 14832328853) (lf 14832328853)) (node (lf 68723570810925) (lf 1080981565829988406) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738600517712) (lf 124805576097828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 90170691190816) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1138823) (lf 3277117) (lf 12348522552) (lf 1138823)) (node (lf 2751782949) (lf 1117018060839911524) (lf 2751782949) (lf 2751782949)) (node (lf 5033730061) (lf 1117012562409111630) (lf 5033730061) (lf 5033730061)) (node (lf 892971) (lf 1044959923018727518) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3441009) (lf 8560280160873489334360) (lf 11476787339)) (node (lf 16040583345) (lf 9297996777246626889772) (lf 16040583345) (lf 16040583345)) (node (lf 1098999269854691476) (lf 1135033558256894048) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507057856689) (lf 8191147080333092323342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147925139) (lf 981883683739484212) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296204436) (lf 8412679166894570913844) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956382669815962) (lf 1130525562193559572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130775) (lf 7969741119849947774998) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128791) (lf 1144016568389681159) (lf 4228128791) (lf 4228128791)) (node (lf 12416589985) (lf 1035953265466703926) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076771388835266596) (lf 1130525563401519142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 104464342564896) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3408207) (lf 13153894460) (lf 1220741)) (node (lf 15637749925) (lf 1117024657909678192) (lf 15637749925) (lf 15637749925)) (node (lf 52232104501263) (lf 1144046255204073550) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958059) (lf 82472767504396) (lf 1958059) (lf 1958059))) (node (node (lf 9731956875) (lf 3539321) (lf 9731956875) (lf 9731956875)) (node (lf 1369121227708629008) (lf 9298140892434703007788) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 119311441748119) (lf 9150666050922397696102) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 114358739402766) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 102263507337270) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119913) (lf 1144013269855109172) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825498701911) (lf 15234940950) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641107641) (lf 107762206408726) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613441822734) (lf 136347495546887) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 11953940559313576148996) (lf 1026922976333381690) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 1130525564609478712) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 127554087092256) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335877) (lf 3391835) (lf 8117504245614475083838) (lf 335877)) (node (lf 12550758539) (lf 1144052852743716988) (lf 12550758539) (lf 12550758539)) (node (lf 14027391120) (lf 8855473100950141190230) (lf 14027391120) (lf 14027391120)) (node (lf 8389500973) (lf 999876089398919180) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 9298239971626505338924) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1022413881831981068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 90169885884436) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 131950321729590) (lf 12416458905) (lf 12416458905)) (node (lf 33539064487963) (lf 102261024309302) (lf 33539064487963) (lf 33539064487963)) (node (lf 139652943790294) (lf 1022418281220735008) (lf 139652943790294) (lf 139652943790294)) (node (lf 2056379) (lf 90170288537626) (lf 2056379) (lf 2056379))) (node (node (lf 8338730055520019054755) (lf 119855827910746) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 8486484160886587736122) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454227529) (lf 1022425980218163268) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 118758262374436) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548871) (lf 3178809) (lf 11811651632) (lf 548871)) (node (lf 1368103) (lf 136348368306272) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 9298239979323086733370) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 15235416144) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1384601) (lf 3457383) (lf 8191345269503022563398) (lf 1384601)) (node (lf 1062946280693907620) (lf 1080958476085542956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564352197) (lf 9298239996915272777818) (lf 14564352197) (lf 14564352197)) (node (lf 2089199) (lf 6493947546356924235790) (lf 2089199) (lf 2089199))) (node (node (lf 14161207443) (lf 1116987274514333740) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 8486340042399976734772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961290) (lf 1130525561790906382) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817079) (lf 8117261029244364079126) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832377997) (lf 1026922978682372154) (lf 14832377997) (lf 14832377997)) (node (lf 1564735) (lf 119853210615862) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1022439172210409508) (lf 1859683) (lf 1859683)) (node (lf 1148555360443678942) (lf 7674638256163890004000) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1204363) (lf 3178821) (lf 108863999754296) (lf 1204363)) (node (lf 3288670245) (lf 1135032459483644004) (lf 3288670245) (lf 3288670245)) (node (lf 7315628101) (lf 136347495694414) (lf 7315628101) (lf 7315628101)) (node (lf 811083) (lf 16846225512) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 122060555403356) (lf 7453250302387237781643)) (node (lf 16040583335) (lf 1116987273641574444) (lf 16040583335) (lf 16040583335)) (node (lf 1761367) (lf 1144046255204073568) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 9529950222) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1482901) (lf 1026919677798285319) (lf 1482901) (lf 1482901)) (node (lf 31339772698647) (lf 9371909858729212428340) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369947) (lf 1022401787874983958) (lf 8389369947) (lf 8389369947)) (node (lf 2039929) (lf 828744798835245078) (lf 2039929) (lf 2039929))) (node (node (lf 6375858209) (lf 119855693643854) (lf 6375858209) (lf 6375858209)) (node (lf 12752126112) (lf 1144039658134208566) (lf 12752126112) (lf 12752126112)) (node (lf 128108474179749) (lf 124806381404208) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 107762877497376) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3359063) (lf 990906273405468732) (lf 122887)) (node (lf 1400875) (lf 1135039055815114759) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 981902372954128470) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056363) (lf 8117288045344570212364) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 3391869) (lf 2214731791) (lf 2214731791)) (node (lf 1450157) (lf 1080958476085887020) (lf 1450157) (lf 1450157)) (node (lf 119311441649815) (lf 9298276037806919712880) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007267) (lf 120955809267726) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 117656804573238) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 9298185932829023305780) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523620447) (lf 124804905009178) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521802424) (lf 7969930271034297679894) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1297089471455625232) (lf 139646903238734) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026930679425286276) (lf 1135009369000886330) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 124807723647036) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211543) (lf 7010591500505180471332) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3539291) (lf 118760007204926) (lf 335897)) (node (lf 26941055131661) (lf 6862999537914772619308) (lf 26941055131661) (lf 26941055131661)) (node (lf 131955422724240) (lf 9372026971011221946454) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175177901) (lf 107761535320076) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 810742499986800684) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 9372080991117006307372) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 1022425976460066828) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131109) (lf 8560117993903508357140) (lf 8121131109) (lf 8121131109))) (node (node (lf 6107389979) (lf 138547391594550) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 1144016568389681206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17047478486) (lf 1022425977802244128) (lf 17047478486) (lf 17047478486)) (node (lf 14020088513050675216444) (lf 101165404979226) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274378863047984037892) (lf 1080983766396960858) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9371927876426256826426) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 16845930564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 6789194543922755797030) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 114361021104176) (lf 286739)) (node (lf 88859811120682653817520134) (lf 138547391594592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 9372080998813587701818) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 1022439175700070488) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1006739467) (lf 3309929) (lf 8191327260602071187536) (lf 1006739467)) (node (lf 1062946280693858444) (lf 837764093925867564) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832836757) (lf 9372081016405773746266) (lf 14832836757) (lf 14832836757)) (node (lf 13577312605488510992464) (lf 7674566188674247294990) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 1144008872278605868) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 9371783757939645825076) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825607806998102042) (lf 1022407285298987028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800679) (lf 7674566193072293806102) (lf 8523800679) (lf 8523800679))) (node (node (lf 120957017735308) (lf 1080966174210916410) (lf 120957017735308) (lf 120957017735308)) (node (lf 8523341879) (lf 1117012562409111606) (lf 8523341879) (lf 8523341879)) (node (lf 1876195) (lf 1022413883576811558) (lf 1876195) (lf 1876195)) (node (lf 9408965512754617893054) (lf 101165807632416) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3342661) (lf 120958627840056) (lf 1597587)) (node (lf 7046832169) (lf 1117019159478976517) (lf 7046832169) (lf 7046832169)) (node (lf 12249124504285802479628) (lf 1080989262411497550) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1958125) (lf 5903624713299868942348) (lf 1958125) (lf 1958125))) (node (node (lf 9731940491) (lf 3506547) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176731369638) (lf 8412679162496524402732) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 52232775720983) (lf 8855473108646722584676) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085497268139327664) (lf 104463134605326) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5838921751) (lf 1035926879402246196) (lf 5838921751) (lf 5838921751)) (node (lf 93696104703966975552176150) (lf 8855419039062914973748) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980353243) (lf 137998776107030) (lf 16980353243) (lf 16980353243)) (node (lf 13872496543863466164312) (lf 999881586957058070) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079631) (lf 125353251864654) (lf 4228079631) (lf 4228079631)) (node (lf 5570601027) (lf 1117024657037197366) (lf 5570601027) (lf 5570601027)) (node (lf 9003056068993060733092) (lf 1044959919931719728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244301) (lf 8117504229121800667168) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3490135) (lf 999920069864292412) (lf 1171591)) (node (lf 1417387) (lf 1135043453861691397) (lf 1417387) (lf 1417387)) (node (lf 5436465169) (lf 9298140915524447191126) (lf 5436465169) (lf 5436465169)) (node (lf 7584194661) (lf 7674584201973245181964) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 1974449) (lf 8486529189186280128556) (lf 1974449) (lf 1974449)) (node (lf 122609976533143) (lf 124805308178464) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 8191029990041315360788) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 8926265398) (lf 5972959257) (lf 5972959257)) (node (lf 16711622837) (lf 9298194940028278063156) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451407) (lf 1022431474957811738) (lf 69825364451407) (lf 69825364451407)) (node (lf 2056315) (lf 118757322850326) (lf 2056315) (lf 2056315))) (node (node (lf 2886000675) (lf 117656804655190) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 8412679170193105797178) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 124809334456380) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490079) (lf 855774093315112996) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1106053) (lf 3440993) (lf 127556100358206) (lf 1106053)) (node (lf 26941055082509) (lf 810742497369554988) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 1026940568519573594) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 118756651761676) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 94567060324396) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 98962489393204) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564384969) (lf 1022439170599796748) (lf 14564384969) (lf 14564384969)) (node (lf 7852564533) (lf 9932603412) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 139647037456438) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078634) (lf 131948912164918) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690051105) (lf 1022439171941974048) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105000128748) (lf 7969930273233320935450) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 99517413499043) (lf 1135026961925505114) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028807) (lf 1116994970223116346) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 1022439174492110918) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244337) (lf 101166210285606) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 122057602613296) (lf 1138821)) (node (lf 15503532199) (lf 1035953265466703877) (lf 15503532199) (lf 15503532199)) (node (lf 6107553867) (lf 1135024762163740750) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052578913616040) (lf 1044959922884509788) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403029131) (lf 3506539) (lf 8560280156475442823248) (lf 10403029131)) (node (lf 12819243175) (lf 8412553061706957799468) (lf 12819243175) (lf 12819243175)) (node (lf 14832672917) (lf 1135032458745249888) (lf 14832672917) (lf 14832672917)) (node (lf 132507192074449) (lf 90169483231246) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1243022085866012676) (lf 837768490630152199) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1098979476296319140) (lf 1135006070466002996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675210) (lf 1022421578950361108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798647) (lf 90170020102166) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813711) (lf 1135009369605242938) (lf 2214813711) (lf 2214813711)) (node (lf 17114325179) (lf 131948912312374) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 1022425978204897318) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 7674701306558673305632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3375437) (lf 990896377800671292) (lf 172037)) (node (lf 12416524455) (lf 1135033558995271782) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784583) (lf 1117019159478976590) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941675) (lf 6124994649384040972300) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 1071961176328683662) (lf 981879283209945132) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 103367511432038939215151126) (lf 9298240002412830916708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 108861181181966) (lf 974931) (lf 974931))) (node (node (lf 963853893275631750) (lf 1116991672695062580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813337) (lf 1026919677798645812) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690034767) (lf 1022438071759241238) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905775456473) (lf 8191210135125922136086) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375530511) (lf 126452897726542) (lf 6375530511) (lf 6375530511)) (node (lf 14161600707) (lf 1144052852273938486) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1022421581366280248) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244303) (lf 118757993938976) (lf 3244303) (lf 3244303)))) (node (node (node (lf 139271) (lf 3277145) (lf 107764890763326) (lf 139271)) (node (lf 1400995) (lf 1144050653720461432) (lf 1400995) (lf 1400995)) (node (lf 6510223377) (lf 1135024762163822678) (lf 6510223377) (lf 6510223377)) (node (lf 8389501029) (lf 8191147079233580695564) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 9371972904725949218860) (lf 16174686381) (lf 16174686381)) (node (lf 8191327264458147414166) (lf 1022401787203895308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 8191075026037589147668) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 126450682740741) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 9298276004821570879540) (lf 16711622809) (lf 16711622809)) (node (lf 6376054863) (lf 15234973722) (lf 6376054863) (lf 6376054863)) (node (lf 1007675) (lf 127553416003606) (lf 1007675) (lf 1007675))) (node (node (lf 12013838499) (lf 1135024762768031830) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 9298122885732774887482) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454243881) (lf 127558583386172) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244321) (lf 8560145024297365651492) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646727) (lf 3375461) (lf 8191345268403510935620) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 9297969755648862617644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728707) (lf 1144034160576036954) (lf 1728707) (lf 1728707)) (node (lf 8523735143) (lf 127552744914956) (lf 8523735143) (lf 8523735143))) (node (node (lf 5570207763) (lf 94567060471852) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 1116991671687888948) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043033) (lf 16845471756) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114357) (lf 108861583835156) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805797013) (lf 963872580610506759) (lf 10805797013) (lf 10805797013)) (node (lf 9224227823600260169882) (lf 981902372551442486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800657) (lf 16845635616) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089087) (lf 8191345245313766752282) (lf 2089087) (lf 2089087))) (node (node (lf 125905692598437) (lf 125353251864672) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352521) (lf 9150611983537613340730) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 1022435876628267088) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424565) (lf 108862791794726) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3473719) (lf 8560118009296671146032) (lf 90119)) (node (lf 8412526037914533249156) (lf 131950321729632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 9298194943326812946490) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 1130525566220091472) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1253521) (lf 3359079) (lf 114362497499206) (lf 1253521)) (node (lf 130304007577765) (lf 981879282806997036) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 9150621008329054142554) (lf 14698569923) (lf 14698569923)) (node (lf 1974511) (lf 8191029986742780477454) (lf 1974511) (lf 1974511))) (node (node (lf 14161191059) (lf 1035922481355735084) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 8043618184630142189620) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278171) (lf 1022425976594284558) (lf 51133398278171) (lf 51133398278171)) (node (lf 16443547829) (lf 122055723565076) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832328845) (lf 102261024309255) (lf 14832328845) (lf 14832328845)) (node (lf 1423171021246464044) (lf 1117010363385823286) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 12986944728738600517664) (lf 137999715631140) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 115457101795695841518534718) (lf 6789149504627947126816) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204359) (lf 3309885) (lf 104465953177656) (lf 1204359)) (node (lf 3288670247) (lf 1117018059967332359) (lf 3288670247) (lf 3288670247)) (node (lf 6241787973) (lf 1135026961187029070) (lf 6241787973) (lf 6241787973)) (node (lf 909411) (lf 15235530846) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3457393) (lf 120960775323736) (lf 13624270987)) (node (lf 16040468623) (lf 9371783753541599313964) (lf 16040468623) (lf 16040468623)) (node (lf 1098997070428668052) (lf 1144040757645852768) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132507057660081) (lf 96766553096206) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147957909) (lf 98964972765236) (lf 12147957909) (lf 12147957909)) (node (lf 31339772796967) (lf 8855401024664405458996) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1044959918052671508) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 91269531746326) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612439) (lf 1144016568994218042) (lf 6375612439) (lf 6375612439)) (node (lf 104465954111648) (lf 1080989262411497526) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307766132933) (lf 1044959919260631078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178761) (lf 7674728328156437577760) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3440975) (lf 936857579513495612) (lf 1351813)) (node (lf 12416589993) (lf 1117024658043895920) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929465414) (lf 1135043453861691470) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859787) (lf 84671790792716) (lf 1859787) (lf 1859787))) (node (node (lf 79174434898054) (lf 3187075) (lf 79174434898054) (lf 79174434898054)) (node (lf 1369155862660481040) (lf 9371927868729675431980) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 122610110881991) (lf 9298240003512342544486) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395718072385586) (lf 8191327224318187470862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 8926117942) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119897) (lf 8486529193584326639668) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510338135) (lf 16845553686) (lf 6510338135) (lf 6510338135)) (node (lf 136904835801273) (lf 7674737329858134196246) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 136348502523982) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 1035930175722340410) (lf 13490495683) (lf 13490495683)) (node (lf 135805189808295) (lf 1044959920468590648) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293461) (lf 91270471270436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3440987) (lf 8191291221909447508030) (lf 204817)) (node (lf 1417261) (lf 1144052852273938439) (lf 1417261) (lf 1417261)) (node (lf 131955422724240) (lf 9298194958719975735382) (lf 131955422724240) (lf 131955422724240)) (node (lf 892973) (lf 9395732492) (lf 892973) (lf 892973))) (node (node (lf 10805715085) (lf 9060139013) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 9372026947921477763116) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1022418279878557708) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 91269397528596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563942553) (lf 131948911968263) (lf 14563942553) (lf 14563942553)) (node (lf 33539064422427) (lf 1035930175722176566) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967062742) (lf 124805307662368) (lf 14967062742) (lf 14967062742)) (node (lf 2072701) (lf 91269800181786) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1026940570734198874) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 8855419042361449857082) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 1022431477776384068) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 120957285662756) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 104465416306736) (lf 155659)) (node (lf 56628540137507) (lf 136347495694343) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012101) (lf 9372026955618059157562) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 16846028880) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1646745) (lf 3506535) (lf 120959567364166) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1116987273641377836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832787653) (lf 9372026973210245202010) (lf 14832787653) (lf 14832787653)) (node (lf 1974385) (lf 84671925010446) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 1116987274648551468) (lf 12013756563) (lf 12013756563)) (node (lf 93091568007182266614972436) (lf 8855274923874838855732) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584825608357357961242) (lf 15234875406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 84672461881366) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832279693) (lf 1035930177802911802) (lf 14832279693) (lf 14832279693)) (node (lf 4228341815) (lf 1026940568519524406) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 1044959919126413348) (lf 827491) (lf 827491)) (node (lf 1148555360443678910) (lf 8191147090228696973344) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335435) (lf 3195205) (lf 114361557975096) (lf 1335435)) (node (lf 3825541157) (lf 1144039658604183652) (lf 3825541157) (lf 3825541157)) (node (lf 6241689613) (lf 138546787385422) (lf 6241689613) (lf 6241689613)) (node (lf 811051) (lf 5903597691702104670220) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 3391859) (lf 127558113624156) (lf 1155085)) (node (lf 16040386703) (lf 1135001672419491884) (lf 16040386703) (lf 16040386703)) (node (lf 48934106587207) (lf 1135043453861691488) (lf 48934106587207) (lf 48934106587207)) (node (lf 8892402629997261095088) (lf 7674701296663068655630) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 1026919680147488820) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 981883681256456244) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389402717) (lf 1022405086409916438) (lf 8389402717) (lf 8389402717)) (node (lf 66528440295481) (lf 7674674279463350894614) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1812127759) (lf 119855827861582) (lf 1812127759) (lf 1812127759)) (node (lf 104465954111648) (lf 1080990361923141686) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307497435301) (lf 138000520937520) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293449) (lf 7674737335355692335136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3408215) (lf 13959299132) (lf 188423)) (node (lf 3020251171) (lf 1135039056553410672) (lf 3020251171) (lf 3020251171)) (node (lf 1712209) (lf 8412697199984778100822) (lf 1712209) (lf 1712209)) (node (lf 1663147) (lf 87970325725196) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 16174686381) (lf 1116987273641721900) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 9372063014101892137072) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007251) (lf 122055320911886) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 119855693643830) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 9371972909123995729972) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232909938767) (lf 137999044542490) (lf 52232909938767) (lf 52232909938767)) (node (lf 9187586568371679461560) (lf 8117504223624242528278) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1319065) (lf 139647037456462) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1144016568389845050) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 124807857881148) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326231) (lf 7674674287159932289060) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598041) (lf 3318163) (lf 8191345265104976052286) (lf 598041)) (node (lf 33538124898341) (lf 810742496161595436) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 9298276023513268551766) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 8191291194421656813580) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 94566925910060) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 837768490630168628) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 1022431474018287628) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121131061) (lf 101165002326036) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627475) (lf 138546787041287) (lf 12550627475) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 119852807864374) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139652943790294) (lf 1022431475360464928) (lf 139652943790294) (lf 139652943790294)) (node (lf 14020088513050138345532) (lf 999883785980313626) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414891845003001860) (lf 1117012563281772634) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 1026922976333529146) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 1022431477910601798) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375405) (lf 8560081975002093977638) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 118759067680816) (lf 548883)) (node (lf 10847144912192706764806) (lf 138547525812320) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1663051) (lf 981902372551442510) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1044959922616074328) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812045835) (lf 3359083) (lf 8560262142076933308496) (lf 1812045835)) (node (lf 11879669927) (lf 7896044227642150830124) (lf 11879669927) (lf 11879669927)) (node (lf 16443449541) (lf 1035953265466703968) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510992432) (lf 8117288046444081840142) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 98964972421172) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 98962489589812) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 1022408384810631188) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800663) (lf 8117288050842128351254) (lf 8523800663) (lf 8523800663))) (node (node (lf 120956615032972) (lf 1116994971095728186) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564859) (lf 1135026961187029046) (lf 1564859) (lf 1564859)) (node (lf 1892579) (lf 1022418281623388198) (lf 1892579) (lf 1892579)) (node (lf 3162371) (lf 855771894291857440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3162439) (lf 122058139484216) (lf 1597603)) (node (lf 7046897705) (lf 1117019160485757030) (lf 7046897705) (lf 7046897705)) (node (lf 12249124504285399777292) (lf 1117018059967332430) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1941731) (lf 6051198665889813790732) (lf 1941731) (lf 1941731))) (node (node (lf 11610988683) (lf 3539315) (lf 11610988683) (lf 11610988683)) (node (lf 1071953479747289230) (lf 8855401020266358947884) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 48934106488855) (lf 9150621013826612281444) (lf 48934106488855) (lf 48934106488855)) (node (lf 974965) (lf 7674728318260832927758) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 1080962875541815348) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 9150566944242804670516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2072797) (lf 1022425977131155478) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466164280) (lf 10066821142) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375563279) (lf 125353386082382) (lf 6375563279) (lf 6375563279)) (node (lf 13356277955) (lf 1135039055815114806) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 15235153968) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260685) (lf 8191291205416773091360) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3178841) (lf 14764703804) (lf 1237127)) (node (lf 11611234467) (lf 1135043454465704056) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192783) (lf 9371927891819419615318) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389533805) (lf 8191093036038052151308) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 8855464070661142249516) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068439) (lf 1022395190134030348) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 82473304375316) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 6442893319) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280873) (lf 9150666023434607001652) (lf 136901614280873) (lf 136901614280873)) (node (lf 6376087631) (lf 1022435873004388378) (lf 6376087631) (lf 6376087631)) (node (lf 1024123) (lf 8191345243114743496726) (lf 1024123) (lf 1024123))) (node (node (lf 87650737709102135901454371) (lf 1026938371710943318) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98530627489893313900199942) (lf 8486466146488078221370) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 138003473989692) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522847) (lf 936838887815741476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1187975) (lf 3473761) (lf 8191291225207982391364) (lf 1187975)) (node (lf 33538393350157) (lf 8412526040109193527340) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107586579) (lf 1080983764853325914) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 8191345237617185357836) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 963864887183458348) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1026919677798301748) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 1130525561656688652) (lf 16711885015) (lf 16711885015)) (node (lf 16980582645) (lf 8560145015501272629268) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 102263507501114) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998078618) (lf 136347495546934) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018385) (lf 1130525562998865952) (lf 53332690018385) (lf 53332690018385)) (node (lf 139105000128732) (lf 8191291202118238208026) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 125905692565667) (lf 1144034161046044762) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 1135009369001033786) (lf 5436416069) (lf 5436416069)) (node (lf 136904835916005) (lf 1044959921408114758) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260721) (lf 11140562982) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 127555160834096) (lf 1204357)) (node (lf 15503515811) (lf 1035953267547095140) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 1144031961552699470) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 14764761180) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 3285391) (lf 120960238452816) (lf 11476770955)) (node (lf 11879637135) (lf 8486340038001930223660) (lf 11879637135) (lf 11879637135)) (node (lf 16443285653) (lf 1144039658134208608) (lf 16443285653) (lf 16443285653)) (node (lf 132507192074417) (lf 7674593210272011567118) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243022086067363844) (lf 98964972617780) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098979476296319124) (lf 1144013269854961716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675162) (lf 1022425976996937748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 747680005542428694) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128795) (lf 1135009369000722439) (lf 4228128795) (lf 4228128795)) (node (lf 12819308721) (lf 136347495694390) (lf 12819308721) (lf 12819308721)) (node (lf 57731139018789) (lf 1022431475763118118) (lf 57731139018789) (lf 57731139018789)) (node (lf 3449251) (lf 7969849211738563002400) (lf 3449251) (lf 3449251)))) (node (node (node (lf 303109) (lf 3457357) (lf 999903577189630012) (lf 303109)) (node (lf 15637749927) (lf 1144040757645852677) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 1135033558256894030) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958115) (lf 7231799293808627335180) (lf 1958115) (lf 1958115))) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 9372026978707803340900) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974899) (lf 7969930266636251168782) (lf 974899) (lf 974899))) (node (node (lf 117657945956486) (lf 1135006071070359604) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279136309) (lf 1080962874132398132) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701915) (lf 1022439171270885398) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905775456441) (lf 104463671476246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858199) (lf 131950321729614) (lf 6375858199) (lf 6375858199)) (node (lf 14161633475) (lf 963872580610670650) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1022425979412856888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178773) (lf 8191345248612301635616) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204807) (lf 3293529) (lf 8560181067388035842110) (lf 204807)) (node (lf 1532075) (lf 1144050653250650119) (lf 1532075) (lf 1532075)) (node (lf 7583965201) (lf 1144031961552781398) (lf 7583965201) (lf 7583965201)) (node (lf 893029) (lf 96766418878476) (lf 893029) (lf 893029))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 16174686377) (lf 8855473077860397006892) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571222) (lf 1022405085738827788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 87970862596116) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 126452763508790) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 9372062981116543303732) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523604055) (lf 1022407286104293408) (lf 8523604055) (lf 8523604055)) (node (lf 2072827) (lf 8117288053041151606810) (lf 2072827) (lf 2072827))) (node (node (lf 11476983971) (lf 1135024762902249558) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 9371909862027747311674) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 1859644) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457315) (lf 104464611000356) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1187973) (lf 3391845) (lf 120959433146436) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 9371756731943835041836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728659) (lf 8855464095949909688410) (lf 1728659) (lf 1728659)) (node (lf 7449927759) (lf 81373390077966) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 1026915281966759980) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 1135006070465806388) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885001) (lf 1022399588314824718) (lf 16711885001) (lf 16711885001)) (node (lf 16980549861) (lf 114359142055956) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797005) (lf 963872583899070522) (lf 10805797005) (lf 10805797005)) (node (lf 33539064504365) (lf 117654187327542) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555800609) (lf 1022408385884373028) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544902529118) (lf 120956614574106) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229469349) (lf 125353386082400) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 9298185936127558189114) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 990906273875329104) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473717) (lf 114360350015526) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3506487) (lf 101166881374256) (lf 155655)) (node (lf 8412526040113556504708) (lf 131950455947360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012103) (lf 9371981919621785370682) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 1044959922079203408) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1384593) (lf 3408231) (lf 8191327255104513048646) (lf 1384593)) (node (lf 130304007577741) (lf 94564442882092) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 9298194960918998990938) (lf 14698569875) (lf 14698569875)) (node (lf 17114718439) (lf 82472901722126) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 1080958477495304236) (lf 10403111059) (lf 10403111059)) (node (lf 64325524299797) (lf 837768493180338228) (lf 64325524299797) (lf 64325524299797)) (node (lf 52232909905947) (lf 936826794463068174) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007221) (lf 127553281785876) (lf 2007221) (lf 2007221))) (node (node (lf 10805747853) (lf 102263641866298) (lf 10805747853) (lf 10805747853)) (node (lf 1423205656064114740) (lf 1135024762163740726) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 12986944728738600452128) (lf 1022425978070679588) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 140204310257855) (lf 8560036935707285307424) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335431) (lf 3350935) (lf 7674737348549831868472) (lf 1335431)) (node (lf 3825541159) (lf 1117018060974129252) (lf 3825541159) (lf 3825541159)) (node (lf 5436383245) (lf 1144034160575987790) (lf 5436383245) (lf 5436383245)) (node (lf 909387) (lf 16846143582) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 3482023) (lf 122060286967896) (lf 11476885643)) (node (lf 12819193999) (lf 94564443078700) (lf 12819193999) (lf 12819193999)) (node (lf 1098999269451923604) (lf 1117024657037197408) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132506789224625) (lf 828740400788733966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1253525) (lf 98965106982964) (lf 1253525) (lf 1253525)) (node (lf 34638441930791) (lf 9150548929844295155764) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321755) (lf 15234924564) (lf 6510321755) (lf 6510321755)) (node (lf 17114783959) (lf 8191147084731138834454) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128783) (lf 117656670355534) (lf 4228128783) (lf 4228128783)) (node (lf 12752191664) (lf 1117018059967332406) (lf 12752191664) (lf 12752191664)) (node (lf 130307766132901) (lf 15235072038) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211529) (lf 8117450185926272122912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3457359) (lf 999907975236206652) (lf 1613957)) (node (lf 15637815465) (lf 1135039055815114757) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465358) (lf 1144050653250650190) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859755) (lf 7231844329804901122060) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 1369155862660448272) (lf 1026915279752134700) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 135804653084887) (lf 9372026979807314968678) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023669) (lf 118756785979406) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 9060335670) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 8855464075059188760628) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701903) (lf 1022405086678351898) (lf 69825498701903) (lf 69825498701903)) (node (lf 1121531563521933528) (lf 8191246163922941165590) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6509830169) (lf 138547391594574) (lf 6509830169) (lf 6509830169)) (node (lf 15369543875) (lf 1080966172667134010) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 15235219512) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326229) (lf 8191147092427720228900) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3473755) (lf 114361960628286) (lf 335889)) (node (lf 26941055131685) (lf 1144052852877934716) (lf 26941055131685) (lf 26941055131685)) (node (lf 16107839632) (lf 9150666042126304673878) (lf 16107839632) (lf 16107839632)) (node (lf 16175177957) (lf 104463000387596) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 126452897726469) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 9298276000423524368428) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 124803965485068) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 96766955749396) (lf 2007157) (lf 2007157))) (node (node (lf 14564139161) (lf 131950455947318) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 1116994970222805046) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139652943790294) (lf 1022421579755667488) (lf 139652943790294) (lf 139652943790294)) (node (lf 14020088513050675347548) (lf 7674638252865355120666) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528894341157) (lf 1026940570868416602) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789254) (lf 9150566947541339553850) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500738633) (lf 1044959921273897028) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 122056797306916) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3227961) (lf 107763951239216) (lf 286731)) (node (lf 10846928731713944436742) (lf 136348502524000) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564335817) (lf 9298276008120105762874) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803241) (lf 1022438076188426328) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1646761) (lf 3178857) (lf 122059079008326) (lf 1646761)) (node (lf 1062946280693907596) (lf 1135001672419295276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832787605) (lf 9298276025712291807322) (lf 14832787605) (lf 14832787605)) (node (lf 62129722695761) (lf 6125039686479826386958) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161240211) (lf 1135001673023848492) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 9150422829054728552500) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357895706) (lf 16845488142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 6493974572352735019030) (lf 8121147479) (lf 8121147479))) (node (node (lf 87971266199692) (lf 1035930177937129530) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823216705591) (lf 1035947767908483126) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 15235055652) (lf 843875) (lf 843875)) (node (lf 1148555360443547838) (lf 96767761055776) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597579) (lf 3227973) (lf 118759604551736) (lf 1597579)) (node (lf 7046766629) (lf 1144039658738401380) (lf 7046766629) (lf 7046766629)) (node (lf 12249124504285802479684) (lf 139646433230926) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 614443) (lf 7674485122781442850828) (lf 614443) (lf 614443))) (node (node (lf 3020038157) (lf 3424627) (lf 127558247841886) (lf 3020038157)) (node (lf 16040583311) (lf 1144008871808450604) (lf 16040583311) (lf 16040583311)) (node (lf 48934106587159) (lf 1144050653250650208) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367919390896) (lf 8117423154432903200782) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3691192343) (lf 1035926877187244037) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 8412697181293080428596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 1022408384944848918) (lf 16980353243) (lf 16980353243)) (node (lf 66528305946681) (lf 101165136543766) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228079639) (lf 8926265422) (lf 4228079639) (lf 4228079639)) (node (lf 12349472928) (lf 1117019159478976566) (lf 12349472928) (lf 12349472928)) (node (lf 9003074085041039229124) (lf 1022431476434206768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326217) (lf 108862389141536) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3424599) (lf 999917870841004092) (lf 319495)) (node (lf 3959791659) (lf 1144046255673950320) (lf 3959791659) (lf 3959791659)) (node (lf 6510223439) (lf 8855419057754612645974) (lf 6510223439) (lf 6510223439)) (node (lf 9224444023323630321834) (lf 7231862344203410636812) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 1450153) (lf 1135001672419639340) (lf 1450153) (lf 1450153)) (node (lf 122609976631447) (lf 9372081028500401651824) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 127552879132686) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 119855827861558) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 8855473082258443518004) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 1022421579353014298) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531562716496056) (lf 8191291199919214952470) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1319057) (lf 981902375437156438) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 8043744288718243676218) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 124808529051708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359007) (lf 8560118002699601379364) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598057) (lf 3375457) (lf 120959030493246) (lf 598057)) (node (lf 24741897609229) (lf 7896017206044386557996) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 9372062999808240975958) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 8560226075896518934540) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 837764097616855084) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 98961281433652) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 1022435872064864268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389566565) (lf 855765297222090772) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 138547525812278) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124557991190806554) (lf 6443089974) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051161) (lf 1022435873407041568) (lf 53332690051161) (lf 53332690051161)) (node (lf 114852565098911132447113276) (lf 10335256602) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044227608580) (lf 1117012563415990362) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416071) (lf 1035930175722487866) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 1022435875957178438) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 96768163708966) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 8191345257408394657840) (lf 548899)) (node (lf 10847144912192639614982) (lf 139646903238752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 647243) (lf 117654187327566) (lf 647243) (lf 647243)) (node (lf 9150634525732254580904) (lf 15235481688) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812062219) (lf 3391851) (lf 118761215164496) (lf 1812062219)) (node (lf 12819243179) (lf 8043618180232095678508) (lf 12819243179) (lf 12819243179)) (node (lf 14564237461) (lf 1080989262411497568) (lf 14564237461) (lf 14564237461)) (node (lf 13577312605488510795824) (lf 8191075022739054264334) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243006692703223812) (lf 98965106638900) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134702591025317) (lf 1080962874132250676) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733373595) (lf 1022418280415428628) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800631) (lf 8191075027137100775446) (lf 8523800631) (lf 8523800631))) (node (node (lf 120957017686156) (lf 1116994971229945914) (lf 120957017686156) (lf 120957017686156)) (node (lf 17114325179) (lf 1144034160575987766) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 124805710315558) (lf 1859779) (lf 1859779)) (node (lf 3195139) (lf 999887084515196960) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 127555697705016) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1135033558256893957) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285802430476) (lf 1135032458745249870) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2056429) (lf 81373255860236) (lf 2056429) (lf 2056429))) (node (node (lf 11611021453) (lf 3252619) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176731369614) (lf 9298122878036193493036) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 52232641372183) (lf 9298194966416557129828) (lf 52232641372183) (lf 52232641372183)) (node (lf 958547) (lf 107761669537806) (lf 958547) (lf 958547))) (node (node (lf 118207768879251) (lf 1116991672560844852) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 9298140896832749518900) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1022431474689376278) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466033208) (lf 7674701301061115166742) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375858203) (lf 126450682937349) (lf 6375858203) (lf 6375858203)) (node (lf 13624713411) (lf 1144046255204073526) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 16845766704) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8560226086891635212320) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3211609) (lf 14898937916) (lf 1368199)) (node (lf 12550774955) (lf 1135043453861691399) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412305) (lf 1080981565830070358) (lf 53331750412305) (lf 53331750412305)) (node (lf 925805) (lf 90169349013516) (lf 925805) (lf 925805))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833321) (lf 9150611975841031946284) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116066455) (lf 1022398488668962828) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 84672327663636) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 9060483126) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280857) (lf 9298239976024551850036) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523604059) (lf 1130525562596212762) (lf 8523604059) (lf 8523604059)) (node (lf 1040507) (lf 120956346138646) (lf 1040507) (lf 1040507))) (node (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 8855401027962940342330) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 124809468690492) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178785) (lf 999889283538452516) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253511) (lf 3490145) (lf 8560226106682844512324) (lf 1253511)) (node (lf 33538124849165) (lf 8855247897879028072492) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761491) (lf 1117012562409160794) (lf 1761491) (lf 1761491)) (node (lf 8523751535) (lf 120955675049996) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 981879285692973100) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834789) (lf 1035926877187260468) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384921) (lf 1044959917515800588) (lf 14564384921) (lf 14564384921)) (node (lf 16712114405) (lf 104463537258516) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073868947) (lf 102263641718842) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126004372998013082) (lf 138546787237942) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018337) (lf 1044959918857977888) (lf 53332690018337) (lf 53332690018337)) (node (lf 139105000063196) (lf 114359544709146) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 125906229436579) (lf 1144034161180262490) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 1144016568389992506) (lf 5973286981) (lf 5973286981)) (node (lf 128108608659657) (lf 15235334214) (lf 128108608659657) (lf 128108608659657)) (node (lf 3309873) (lf 8560145025396877279270) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 855785088431390776) (lf 1335429)) (node (lf 1035920284480454790) (lf 1035953267681312868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 119853210615886) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 15235514460) (lf 893027) (lf 893027))) (node (node (lf 13624254603) (lf 3375473) (lf 122059750096976) (lf 13624254603)) (node (lf 16040468647) (lf 8855274919476792344620) (lf 16040468647) (lf 16040468647)) (node (lf 1098999269854691524) (lf 1080990361923141728) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507191877809) (lf 91268994875406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925139) (lf 98961281417223) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 8043744285419708792884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029609626) (lf 1022431474555158548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114800375) (lf 7231871356900223533078) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375612443) (lf 1135009369739460666) (lf 6375612443) (lf 6375612443)) (node (lf 12819308705) (lf 138546787385398) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280644) (lf 1022435873809694758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3482023) (lf 8117423164328507850784) (lf 3482023) (lf 3482023)))) (node (node (node (lf 565253) (lf 3490125) (lf 1044939574134423612) (lf 565253)) (node (lf 11879653541) (lf 1144040758115811430) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 1117024657037197390) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056431) (lf 7674521151578461880332) (lf 2056431) (lf 2056431))) (node (node (lf 5301723147) (lf 3449251) (lf 5301723147) (lf 5301723147)) (node (lf 62125695672361) (lf 8855419034664868462636) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038389123694614) (lf 9372063007504822370404) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811091) (lf 8117504219226196017166) (lf 811091) (lf 811091))) (node (node (lf 117657878806662) (lf 1135006071204577332) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279136297) (lf 1116991671688233012) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510338139) (lf 1130525562327777302) (lf 6510338139) (lf 6510338139)) (node (lf 136905775325369) (lf 7674728322658879438870) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375858191) (lf 131950455947342) (lf 6375858191) (lf 6375858191)) (node (lf 8338874188302428700867) (lf 981886979388588090) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1022431476971077688) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195157) (lf 120957017227296) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335879) (lf 3342681) (lf 108864402407486) (lf 335879)) (node (lf 1400971) (lf 1144050653854679160) (lf 1400971) (lf 1400971)) (node (lf 62128917192777) (lf 8855464093750886432854) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315693613) (lf 101164465455116) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 16174686353) (lf 9298194935630231552044) (lf 16174686353) (lf 16174686353)) (node (lf 9076770979996205891734) (lf 1022407284762116108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 7010501419716539875348) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 126452897726518) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 9372080995515052818484) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 1022408385615937568) (lf 8523604047) (lf 8523604047)) (node (lf 2089211) (lf 8191075029336124031002) (lf 2089211) (lf 2089211))) (node (node (lf 12013854883) (lf 1144031962022789206) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 981886979791339578) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 2056252) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 108862657576996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3424613) (lf 122058944790596) (lf 1253509)) (node (lf 97318390292645) (lf 837764092583657516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 9150612001129799385178) (lf 14698602707) (lf 14698602707)) (node (lf 8523735119) (lf 5903633721598635327502) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 1026915282100977708) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 1144013269854765108) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711884953) (lf 1022401787338113038) (lf 16711884953) (lf 16711884953)) (node (lf 2072821) (lf 118757188632596) (lf 2072821) (lf 2072821))) (node (node (lf 14832378011) (lf 981886982408585274) (lf 14832378011) (lf 14832378011)) (node (lf 68723570860085) (lf 1026938369496236086) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555735073) (lf 1022413883442593828) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544902529086) (lf 122056126218266) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229502117) (lf 126450683084805) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159881) (lf 9371972912422530613306) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915977) (lf 1022438075651555408) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 118758396592166) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p36341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d223cec79d0d16459c5ae479d8f3a1a2c5ae479da2a22bec1c9875722b208dc11e915716921634339820b0f0a23743ce888904361a145a88b5522de16f28adc8bf11114566105915903ae458459a821d0d0a1a2c58c8b5d0aa6456a8a9d1530b7945be2e885d322ae2d228b6c6430c660a2a8adcb5516a21c4c2c786730efa23743ce88890b7a174c5a4870322b545ae321863f06e5433e86786308b7f0f4c2df51699116229c42851678e2e2bea8b0d1610d122d428b2c2e706cd458e0ae8138a2c3458438d8afaa2b718f4319915aa2c316dc8ac81d70c7a18cc34291611692459430c840d0e0616d28b0d16116b61a145aa86550b1e45640eb86730416174c37785bd110a1e8c43d889f1192168432a87550ce6190c31987690d2a09c415e9162a2cb45640eb863d0c661c0c2d851578c7a18cc8ab5163851629e28b0c63f0c66457e37f852f0ee145765ae877d8eae1df28adc5b121ba16d28acc93b2295454e3ab9152a2af1bf42d851558a1610cc43088d91075454e444879d11ba1df28a8c55f1631453e430914d91b223228a5c689043d45263449118a28f0d2c03891459022450e44e87aaa2830ed41f1513f808e027c05c4323808a08dc0eb820486330c643678322a27b1efc46387d8820b11fc28e4103820a040c372406380ce018c04a80b0a2770ba41b951398dae1b8c26c44c18982131c372513783ae080a898c059226144d61c090e0a267164c2cb83caa25f44b4327876102f13ede11c823705153ea68978fa907ea3eda898c3b907c144be1fe83f91f4944b63b182570c9d44ae0b384132251449e02b9126a253015c11d80908003003c000822d03d1449e10f803507c944962018468a24701642038090a2433f0c3488fb8a23f0e747c7511d8b2a1d7c39286e4a2370e7c1d1900c8fbf231c3ef511780ae445a88cc23700ae075c10f5117843e007c0484835918a20d288ac75f0e3e4442889c755102a20743d187a1119221a4286850f0d6e18843b751118d160e643c6510f8eba19b437e8772a21b0d641ad8090a2171d5c38b83930f0944262088090a20f441c3b788c90f46205445583670c5a1b12883c61f0c461b141b39105915e22fc40c510391b22052880c75705ce1c5c1b790ed0efd43fe85f858288cf1e6c46d446188c2022423350fd889e105c21950b3a166148a87dc44f0b0d43663b190d886d71634379865f06d543e631d8372a1ef0ba419050f58b2616ba879c12b0321331e3ab867f08361df435d850a95bb0d4c18e4363998e0d8c56e8cc2a1e31bd486fc75d0a661dd2869c5350ee92b7656e8cc50a6a318a861c16b06dd42fe862886ea17b04cc0e04c638dea30e63ae877495bb152c3ab8c6318020e4461c87a3119242f446d879b102e437c35c86e70de21bbc5a78cb315ba14b485f4add82562b7285fc76d0c460d9a56ec38115ba07fc1a9832298730e443ab8c3898c7152c3ab8c63217e23243d18c3991ae30e285fc75721e21d5c85f90d302d243cc35a86b70f02236c0ba879b1906218c28650bf8ec60de4326825715ba430c2928529217e320a879c75702d2434c3b3861d0c421e0c46d81750f36320c431850ea1e30ba45a786f121bf14b486f50ef8de2198c1c18768a1a714a486950e98eae43ba870c75721d21e8c46490e1102e1e6c46d90ef8f021e0c35a861d0ed143861b486b921c143b646d90eb919a205a874c757102a235c1b486bd0f0142f63ab8c3998721e0a1b1d0bd198a0d8c3758cb30cda1b9c87250d58a6a1de21b1ccc706c6318e1c98bac86c70d8c60090bd198a1d746318b4f05d21c04874863b06e60de486a90d2a1d342f466290e58eba1dca631ccc70a961c2c3ab878111ae1e8c45c90bd198a318c39b833d1759434e0ba8c8298c7235c3d1887b0eba13942738c630dfe11dc29a8779093e19443368671078232cc56e858d06d7079c2d14363998e152c385875707221e0446d879b102e42f4662875d06c643940b4836b06d2093c1728add169e19c438087790a4a434a872ccc70a961c2c3ab83910f02236c3cd8817217a331487490e506d143a63ae816b190614cc37f87790c7242fe23c852086c7331c2a5870b0eae0e443c088db0f3622b485e8cc50eba42fc0b4836302d6320c29986ff0ef218e43368521196611b42c686c4a1cf113c2c150bf998e152c385875707221e0446d879b102e42f4662875d21d2434c8738b4f06fa2b7433890bea1a7236c3cd88630a66434c64150e78e021d74663875721cd43a6663854b0e161d5c1c8878111b61e6c40b90bd198a1d7429286ff21cf1de43388add049e0dbc872c2e7175942f629690bca1c30dac3118768a17b331c385854b0eae438446487a311ae42f2871c76306e543863748cc70eae437e3308766a1bb103430c50db8eae218443187a30f36232446d87670c3a1df286cc25706ed435e19e8736a1ab331c2a5870b0eae0e2c3c088db0f36218c29384190a1e05ac1ca8c00a1a7106428750d18c62236c867c8cd112d433637486610ed1432e173836ca1930bbc10f50c78eb205ac1b550c591b2235a861c6630ece1b9c37886e9169e330c860c35302560c7285fc6ff0ef142f63be8c398cfe30e285dc7a111c142e60ba90b78a421b8c1bc50b58a4242ce2428487006d42c6297851a8c27150420b83d308891846308808f0c25) (ReplayFast.packedGroup 6 0x19a433686370c661e2c39286110aa242ba8b0c0ef01212186414881e8eff1dfc29b91e114f219ac3ad91e322c2234446488cb114e2364466884710c221c48b38b35083205ac28751678a6e2d5459f84611632113c2c384170cf24274223851503363dda3bfd1e114f2479c5ae91e522c2232446c88d70efe1af48b3479d85960aca3bfc66b16aa19dc3ad879d0efd479629591e508f22cd28b3d1e716ba0e448b391e114f219ac5aa91e716ba19dc3ad91e90efd47ae16582b6a3d3478453c866f16921bbc2c6875b11ae237446c88bf119222bc8b086c508da47928f3c6370c660e643c8488b914e222a8f2c6390c6e1494295851b166947868f088d9119245848f1c52d167d47861c0881523c145963ad838f22c947861278afb23bf1d6c173838d06cd477620b8b18a373114458c51af91ae20543ab877f0d7a0d9a8c9c39106cd461e88188c8a2c31d6c32887670eda1bbc1c08b490cde29e28a8c46f0a72142a87cc75b02d614fc2874863919a21c2420c17523611e6e46c88408b7f163c2df4177963219fc0bb88630f36236c87c50b98e2619ec3be50b78c8a1b7c29050b582660cd249dc3d30b75099e43b918682ef42d40b4817716b61d5c8a88175166a4584295850e82ef1d8c12e90b902ee1d8c36790d482ef097449d86330c6a18e433486710cda2d5453c8b4902ee42dc59a8419216a05c413382bb0566462e07080c484cf05a42c681770cee09743ab915106e22bec88588db04ce1e6c2e885d310c646e285bc76302ea14cc85b47738cd21dca8c0c40d012143e68a89180912f218c44b9192a16b42d43bd8569235d42d649d89370a620de63b190b506f242dc17782f123151dd63b187750eee1b3c87c51dba28601c285ac7630c9a098413190b4a3b31f6c407c8b7101d475e44b88cd1085217642e881390da204a8eac46f0975474e36b8372a3a319dc3be51cf8d0a1aba8e6c8990c61472e341878aa3931a1415951c78e4e1e2a8e2c3d3211d45be3b186e305de0bc48b78522a3871e6c46551c188a21a5a8bac759083219848ba47a38f4623243b451bf84ba193a8d0d1a1109d46f636786e3094546ee3b1825d07361a2c1b986d70f2546e62898b5108de17243948b26a36f139425151b591b221828c3c7590a1e143431391868f071d5c3c150d38dfe434a8d9c67f0f0546be8a88395235e41c28d8c39506ef1d8c12e8376a35f0e2c8d751ad8e2e1e0243bc75511ae236c3d1879b1192218c8d647a18f4221da8d7c76304ba0dcc36b8afb07262d743458792a28b01c48a2834ca35b143c28686210d6e1d9a8d5c107027d46a633b910aa34f456458c51a58ec60dda8ccc66323321df28d1c47b08fa00da8a8d151164e156c58c51518a6e1d8c8d18b3508fe454432081750a4545468a88b5d0e4e14dc270c76309c1468e2aa8b1889c30e5c3c944db89c21b5426d51a1917e23728cfc7570ece46768ab919b8eae1c4c33d877ea333455c3b65197847a08dc2d85195a1a21df28c9c50b0d7e18c28c8c43322aa20ec35f918f8f462254318518d8b261b3c8649119047a16c2434c7a110d146263b18378a2b3198429587798aa61d5c2c5876711921e8c43088d7198d162e2a9841b0cfe1d5c35a86b70efa1e7c28542ab919a218a0bbcb190ef22d6c32a82ab0b160c8c0eb8937046e08048ac82570cee24ec0bb82f115f61c5c8c48b352317107c8b751898caa19dc2a991770ef905de20a87570ec624ec49b83790abe46040bb9175166905de054817722df107401b47799632195c3bc50b9872a0dca3bcc9370b16075c11b83230402095c15591590dfa19bc3b187790a4a105433b875715f61c5c85c837707160a6c3bf828f11ae02b43d1883b22a7114421950b98a4a10543ab81690a2e2cd42a9850f0efa1e7e23388628b17097458c86770eae1e7c53c84510cae105c2c58b350aa642e43d1889f11921a5c15e915316b645d4295877d0d6a1d9a8a9c671051542e63ab88d723121e0c0b4838b21b1162e58c855f0cae1e7c53c86770eae1d8c155820b0b16454c8ac912d169219c45ad86ef2302235c3d188c921721d9a8a9c657163211443cf8a790cee18e48c088d70f46227c34b82bd05151e7e3cf8b1884cf236c3cd88970cb218c443188d70f46227c43d87630d2a099c2d083950d6e45ba2c5c6770b16164c2ca8b4916a21c4c2e99152a2b7456c46e51898eae218446b8513230f1aec3be51858b2e166401b479f85561e7a8c1c7150ab21df241ec8a710791e7e2af84510cb219dc3cf8697113e1e8c46b9181a2ce1df23cfc41708a219dc15e8395056e02ec2238afb108e1c5c3cf88df0ef945fe34a917d91962334450517ba18a227a8bcc8d9113d42e629290b8a2ef10643ab917591b61e6c43188d70f46232429587670d6e142a8b9c67722e31d5c3bf516f8a2605a41bd51598b2619bc89642ab85561a2c5ae839315f51e761c78afa85571e745ad86610555455e8a688d6855718cc31e9159047a08dc3ce8b5b22ae1a2c5ae91670eaa08e433986430c8218fc3bf88d70f4623243b487670a4a0a2c53c8381161e0aac371916f166a05d4290516f8a522cfa155c6330c7a18fc3219159047a08dc3ce8b5b0eaa455c339868b16ba459c3bf88d70f4623243b48239051629e41c08b0f05560dca8b0c41b1631455e37386ef0b62)) (q (ReplayFast.packedGroup 6 0x45046fc83f109e2216642c88b71b231f6c0e54d7589ea1d843af8d749b0b13ec6bac56313cf389c3af89e71a7f34fc29c853b0a7a307269fcd3f185e153462e4d3f8a9e154c60b49e78ec21d7c4f38c7b1a17307c2ac8c4a93cf1d843af8467122331542a08c2688cf150c2a38c14875b24142fc860f1b5a18fc16986af08ce1b44364874b0c7e192c3af8761102e0eb436d876313ce0ad410f8035005a00c41f181790ad2458c48849e78da21b243a587610ebe1a3439580e3055202440a084fb02ca05742b391911b8636c469f8d751b4608c406b832b058e0d2c40787f292232444271919092231d843af85691a1634fc0d68d56902f014c02b82b4875b1b44364874b1bc20e2c40b8911012205941d64911871603b41d644678c7e0b4c3578dad08ce205c1c5864b0c7e0adc071910c902f1d7c3b18a67133e0e3c4b74467920a1d1416985f90c1e1744496859b1b5a192c1a98467102e443401382050515205e31f86af0c9603a414744678b3608242338763133e24446c2893e88cf166c104858d0ebe1d4c36d86d113ce0f9c6c88467025a47bc40b8b5f232a2d4a8f7cadf232a2baa6c8c7610ebe364440b8ac315d6154c55648179b0a205a6c8c7610ebe2d7c59b85531635279e36d86d113ce04b4233853709b24642233c3370ebe1d4c3b191ef0cbe205c6c28b5f16a61c4c2334d8586fa079c6c248178ec62c440f38d9088cf47cc127875f0ea6119c198880110122334414881711c60d9c1be8b5f0cf61e12233c7610ebe1d4c5ca8bbb173e19ec3c285270832119a8f9c2e505ce2bf28f7caa315be2a3c575871705ce19ec3c2833111ba47b645f880293cf1d843af86db0da2279a8f4c6f323cf22fc457c8af0d89279e26f919113cd1ee646287b8a3231d843af9191192631242a68c70a32b1c4c33d84df09ba14dc1e6878522b616ea8b4c719097245a42dd47b1918e1ec28c8d1910a9e46528c8cc530ab23092520c16501d60242482c92d1b5a1b64368863f0d921aac354874923da091407789051482024489480590b92479c51d4905920a290602280471c5636442ce8dea92670e041bf88e8920b03bc36486d10e9209148f6875f0db218fc3b180912252009c02c85c906a60b6c1ce919123ce263c520893312be24140f3837f071e3f4a8f3ce2b1b5216e46fc492d9b5a1b64368863f0d9247bc49686030d561aa42d787490b62091407780470122009c8c8c24506a60b6c100492d9b5a18fc8f3892d048a183c3554dad8da218fc364860d0d52103c3a3492da3ce47bc6d691f70ec6377c16f892c9b5b479c8f7864b0c7e1d8c35786ab0bf236b46ef892d01d20a3c1a9919123d22c228c8c37f23e524b61a9892d221a26241bf8928925b262c1bf892c9b5b11343b0875f0ea6192c3b18cc119022ff45148a2b196e02441a9867b01d22d2c1478c9b186e2b64104853d0836149c332824f06fa36148c882731b5947e60768090a3cf47bc36886c90e92183c30691e6a3ef28a45159178a3eb07141d751e79b92377c8f391f706fa0dfc17f8ad923ea34a28f3c63f0ec6262c4c491e723f202428fbc6dd0c9618fc36491f3063a010c8fb8a2b012245e48fcc6af01da0eba8fbc381008647d447f809122f2073c1d751f58c960b6c1d78187051d47ce4968b4b12520e04048917914ea47c605b828ea3df1b7436887630d9247b43018ddf06b61d2c6e4816502c20c7469482ff16962c241d7838105b629d28f6c6d10d921d1c0b38748a3d30e0c54d49e78ac6389a4f2c9e713ca02428f3c98b131245e28f2c7df0f4d1eae3d58117113a1f0a8a1c0712286216a3f0c8b70fc1478e5168a2f012147860718090a3bb059c04851d385a60eb28cac553183545e616f82dd0121457e16684a98d0a0ada250c4a10d9a12a28aec3bb076a127a40fc81f105221aa86ac75f0e4a1a1c3c650b58eb60e3c8d650b18e3a42d258cc76122bd22663ae86ff21a91dfe3bf8b0f02ee2d7431d86370c660e5c44bd1d30f19213e45f884e8eff477444b8b350efe2d6c31c8637113214dc49b48998efe2d6c3348b550cda2d2458c84510cf219442c6867114f2093c3ad8631112a236444f86930ba62d442e88899114e237c31a863323720f342e387090e4a457249bc4792161225e49b8b1888cf119c44b4937a2f22c9c49b85370efe2d6c20c867114f2093c3368b490b1a19a45aa875b0ca218d4319867908a246e431883cd112a236444f86930ba2174c5a887290b8d45e63bf8b5b083219c453c824f0cda2d242c6866916aa1d6c328919516ba478458c867908a218c434991791129478649b85370efe2d6c20c867114f2093c3368b490b1a19a45aa875b0ca218d431985d10ba62d4439285c7079a2c648dcc67908a218c48eb8444a2cf21e442449378efe2d6c20c867114f2093c3368b490b1a19a45aa875b0ca218dc31991670ba62d4449b8b27232a2d74392878a926f1dfc5ad866916aa19b45a491670ba62d442e886370c6a18cc49b91c70e522d742e485c706460f7c1ee8b190796154c83f859d1fcd459e3bf8b5b083219c453c824f0cda2d242c6866916aa1d6c32886370c66459c59391c716ba19dc318889511b2227c8dc8692a2cf1dfc5ad84190ce229e4127866d169216343348b550eb619448ca916716b9465633b854f0e2a46528b3c77f16b6) (q (ReplayFast.packedGroup 6 0xb7a8afc25322bd1dce3ae8772a3971d7c8e551c78ebe471a8a5c0572295434e3ae90d2a32f164c8cb514180b245028d5c0552355460e33f9182820b1d84082513b8ec644ea89bc237226d44463af9110843f015c10f43e580b20f921f4c05907d10f8e02c83e287c301641f043e780b20f9a3c7c75f0f1d1e363af878c8f231d7c3c8478b8ebe1e2a3c9c75f0f25080e0228202a193015c864451f8ec2147a28ec7610a390dee3b1837a8a471d84291451b8ec2146a290c7610a4124de3b0893683c716640f143bf8b2e0efa2e7c5950b9d04ee02a813a827f015409f413d80aa04f2062c053018902e602080b88273015409c45b18b2616c22d9c5930b6517362ca85cc8b9716542e545c98b2a17222e3c5950b8d08060228200841301141044205808a0812103c045040d0f2e02383ca86eb1d8c1ba50ef8eaa43ba2dac5930b691dde3ae87768ee31d743b8493180a624c2477c75511dd110602284408b5f199c2d7520f8cd6483a85bc761216d44ce0239132a18f0e0486351d7a3ae18c2863c16b2226431a72bc27504e2395a906c3d321211e563ca8018a4133e3c7b4819b1d490296052864e822b01c408a87bf0f4d3d967b28f8903363a7a8ffd0030d223ff28cec4e71ea542ee80e90150e62401a51fc6e50222250a240c481090600da51ccf99209a160482849438c8e191405591849267065c0c8809b0171212685d88489263038c48a43b987720f8a48cc6cb0da61d1a48ac0a50189240e32f81e704f523be3ac875719252206440805909b523a620b844f088d235e37c84ff0e95232e46585470a86306a465cc2d0ab2316a3a8c7ed0ea1225639186f909ea1d2a440c72309b613741dd83e2902b11dc25247ed8a8e14f46124751985a154c63c474f8e9e1b1c3a847a38df211e4372444180f2009c10243738df213f43a3407385be02040228073008628e44b985f906e6110490489328883010c022920908811da63aa87a288830b7c040807312e617e41b991151472011c2d787690cc611044c4892912b22874516824f0de20e3c477444180fa020403f89730bf2020c88b807305a61a141b985d1222a240c159824b0c9a110444087ed122a0e3c46547ed8dde1634331875503ce0b9447485a10fda0e3c43f88d912ba22fc40a88ab0e26233c1b686c50ede05a4282846d0a4a14844a648818dde1634331875512e2250451f82e30e36079c2d087ed10fe236445f88151156233c86586c50ede05a4282846d0a4a14844fa44418dde163433186850eaa24644c689a11286079c389867b05c616843f68975110223644538885112a235c3fe892d0b7a18c41848441064e1e12481c6ef0cc625cc2fc85d10d0a44543aa838b12061bbc2c68663123226344d0894303ce19ec2d0897510f6157c46c88d72215232e33187550dde232c481c24f11d2250449888ef8cf64532474c24f03ce0b948ff87ec9197011446589188ed30b7c040807312e617e41b9920f1472011c2d7890311fa196c47486f1222a244c47787550ed20e448ce437385a61a1412e8395056643241b948cb83ce3f72431c863119524ce0208045241a24cc48c838311dd45363aa914ca28f05348a352278b1a21ec3fc85a10612174419b8748a44b1bbc32d92238eaa1da290bc595242d200e38e8133117e200c19847ed8b1a21ec3f685a104f6174415e86aaa4431ff43f7c8a70fdd487e7ec8ef30606408a90ec33706311dae3aa876aa42f17e439091fca35f11bc2a7850ca29b1da48a691ae908f229c423520b8a9e1df28c9c51502f11e8e3d18814947325cc2fc8a390ba2011c2d78a2900860114342920f121e0b4c88a8a63243a482c33d87130eae197c2c686f30b4221ec46c8815110a485c2de820b0566092c12e899b05ca0df48c9521d808601140f3920aa4370bcc372521988f2129a90bc39512d6266c127837d22c9485602180452411484e18492119102229c3fe520f80820114906c2cd04a60a32905c93d24130d4c18c52078c861aba457c8bf08da22ba882d1050d8948162ce8e28a407088c6d25191a32201c2900c6830f1947fe46c881506cd47f634085c8a3cb010c02384a5094e139429285829b5b27c46c2c4790a62129a4b9c68505a61aaa2d7c5930b5d222644488bf108916be37b86030b5d0b7e16f8dad12e601f42314d4589ea136267dc8a7110125ce16f8041008e253e7068deb084e33ea496c67b0b751ea645b87a900e1241603891e503d11d4e43f88bf119d0eb60ad809085bf24b448283ad0ea6253c31f86af1b5a1d843af86d10d920b7c8bc910d1b0a1d2a3e4c8c50f91253e32d805300b2253c3a2897323fa3512456c8cd115a1b128fece0d1bf210f46874d458db6015402c86d109be26a470c84b51bf125ce02a8d44929f01543b0875f129e35144b9832b1b9125ce02b8da8929f253c4a3897312ae35d629487788ea724146d687531ae947ee1bf838111d535d636886c91aea1d2c35391fb22191eae3d58070a3f7192c31f8816a3ef215c3dfc8c70f7d1d4e6d6892d120a0eb46ba86a70bf217443958075018e03a407680e30ea547be1bf8a989b6329f41bf8aa48ea71bbc32d858d0ea636dc70c8d7b19f6343c0a980390126012c6d8876711a2229c44085a10b3e08ac13983f700e202c48c8c7b10f4d36c670c81530db61b24292857d093e) (ReplayFast.packedGroup 6 0x46be1b98bb5250249142b4437386e62ecc5cd92891706139c2ee808d027a2eb45b9856507a614b48d7528d918a1ccc43cc879117146be4b1928b175a19f45d986e90a6e25947a99251214a0f24381851521ea3de40d691ae92cb10142078964a517023c04680892246104c844528986e62ecc3748bad173614dc9228bb721724a1e46d91c324950dce5d68b9b250e2e0c2ee808f011a02244b18b730ad60f4c38f83730822448c4b252878bba258c93dc72309f2023c04680890df211dc1b99123081a49ea942c75707220b943c288ad11b54a0e17b85a08fbb21a43ee52818dfe437a932c4010cda499293fc6f909fa1d2a93dc4a509be498e07f8138a4ab470c45d5107820e43c60ad813891031c8c440815b0272120c01983e28bbb2e6c92185dd111b2e6c5b98461089e427a2eec5370bba2eb45cd9107176e42e446d91c324aa22342b3927b21e22ed292acbad2172236c8e188dd10fe1c4c19b8bb3248e2e949318b91249a4952931d17524c5491e37585d50e69223629b8bad2172236c8e1888d248e2e4293ec2572311491e5b98b9b06a60d6457c927b176a1bd492384610cda19c42278ba5151608240f38fe0a4f70d4c57c926f8de2492a446c723175a42e41ac9175176a1bd4446510797362eb49228b83222a2ecc2738b7307ce441c1e980850a0242228b4c2490c31223693791688897106c2378887111a0aac8b388530a26112c0d684bea4f30adc15c825b043d49de4278864a4eb1fdc3d35273a4d6143a938c2e506d149be33684f50c2a1d1a936c7a70fee0b1a935d14f0edd48de12e90e2a38b11e4298851a8bbb17748e28085220f2e0c5cd8bad16e60f9c23483d312cb113c8424961834616122eecb9b248647140a0808b175a25844b284ab22aa2ecc30c9237206a42bc88382350bba05940b0815d1f823c147ac81c901ea49a609a92678f921e6291bcbad238a45545d992451736490c5db90b911b6470c46f8cfb0ad211fc27b924d176a1bfc887852f246e2c62932c6fd21e94556391808b09f61d3c8aa874aa4c7443c5da52618142462a92dc0a1018949060768464a46f127c3288ba507821bac2ea859ea4570b441678090a38b2eb45cd9243245647145d992372482496c5db90b911b6470c887924d1769471691591c51735497e29384191155497623c851aa38b490c44a91c4a4b71a2c8e351c596e62eb45c183e723894966293922ca4af0e643458790a4ab2ed4929c6fd0cda491a928cbb3175a2e9430885d52151491e2998770a4572e6c5d68b73248e2edc2b4856b112a2ecc9288bb5163219b45d2861108c248aa928cbb31736490c85c924f91b6470c926c6e9249714b4924c6610ecd491e5b98b9b175a49145c183e707a644545d9850109ce4222922c7272221184e2278612a48715245b9524197662eb45d286110baa42ba91fc6e9247b1984295922f2477453c3b35239908e219a91bcb9b17662e0c28084e7214d48d60cd8586a467131428052318f42160a917c46f0a5648b620c850aa457175422790a0a35f19443b391af11a148a6227909ca44f3a640d18e86a39b091c30a51b98836142a8d7c84711d10b5616c82d5012146b60838138a333106428751958f4e1fdc164518d8cc214b48cf448389b613642418138a2ef11fc28d51698dea43928aac6f70c2945462738732a23f091c30c5107a06a1cc48535101876a0f92865c5d50e651e563ca8798a18f1bcc91350c38eae4652859c4172371331e3ac915492771d548cc492d8eaa441a46cc24f218d23362c79168918f1d8485948c58e3224ea44bc75f112d22fe32a9176917b154c66348b78eb6430a45ac38f2201184e33e86128f471d843d148b38b1e24b2458c757235d22ae3ac9150914f015c8c648a58eae46b244ec40f08c522461cf911e8b3f16342cf45bb8b1e16ea0f5c03d03d507b601e81ec83d300f40f443c3807e0f0a058c039016104d60268134823300ec08c40c180960302108c04f0421084e0278212841f013c1074217809e085a08ec03b023907be01e81ee842b013c10a411b8076046a08bc03b022d22163ad90ca87af01441eb43d980a20f621eac05107a91e063ab87808b7b163c2de487d919a21f23d6c8d90f5921e646c88849097236442547ff91b21ffa3e7c8d90f9d20c644e88308fc722743f147b5913a1ed2417c89d11211fd644e87f4803322dc00c4829916e20ba3e0c8b70f81202641488088fab20a43ea485390f2214a41fc879107d1f4e43c87d29137229c8e641d5914e0752449c8a7114921fe45f88bc8ff722fc3fd4833917e21fa413c8271065217e413885e9073209c41c486d90da224a412c86d10491fde43687f68fd321b43f447e590da1f923cbc8c70f2d20b6463882c8f2b23143ca47e7918a1f9a362c8b50d891f7645986c48f5f22c436247ad91561b12318c89b0c6107563ee81d480e31ebc03847a78f5a01c23d2c7a700e11e663d2807080331e6400c47978f2e00628d9c75723650d9e3ad836686df1d6c1b743698eb60da21b6c75b06d91d9e3aa87668edf1d543b7476d8eaa1db2866c75521991e163ab87848a1f1d6428745138eb2144a285c7590a1514363ac850c8a231d6428845a18b1a16822d1c58d0b450ee602c83b8922b014c48a516380aa458a900c75f2401462e029918aa3fb16548fe42df8eba)))) (q (q (ReplayFast.packedGroup 6 0x13b29f5c40d27891f3641c87cca7d31a1c3c953e78b02429a9f2c61927c7022c28053e181de11aa9efc0850a014f760748468a7b71b1c36a84a2a7b3209c3e353d782ca14029eac691215d4f4e3a28618a7a30634148517f8caa45fa9e7c3f30f514f3631c864d05154f2e3808770a793092420987450c354f1e0a780f5096a04d224ac48b092a1b929e2c5a507954e5606e9394a78716ac1e553c1821a1b929dfc0f5022d1cee39d86170e5214029dec1db04094eee2d5861a8fcb01b4034806f03d21f943e287b72773046400680b0a76301b4034800f00264ec29dbc4cb02754ed63a2835ca7671ecc05853b181624da408b53af81ee045a9d6c4d307c14eae23585f307954ea63df8116a74f1f943e253a585da00da9d1c09301814e8604c80dd01894e7e8b8939da1da0d9a9cdc23f040945fe8bf8766a7331c1c095831d0642090410153978a5214f497c5181808e46029cac09901714e4e43f8734a7231c3c273853909714e3e38391a309494e3630e91708d7b1af41b34f8b819a032c7c5538b81b2033c748538987f6381a9c3cdef1b3e16e470a53858c3a1d9a9c1c48109b94e06389919b22b622ca880c40122014dfe43f88dca6fb07440f4537b8506080a9bcc3930e2e4c929bbc783217e161a38dc5310e354dd6331876ca6e7056409e537182321efc3e5471b8e3615a29b7c7fb06151c6e972871b0a2a4db61cb936b86ea469436b86430f194da63da87c2a6c3476c9b053678ce6193a9b2c70b0f014d8e4709348a5c70e6c971536190b613ba9afc6610ed94d76083813aa6b70b8c198535991c2234c9abc7830f02187435a8766a6ab04cc1985353889e2f1a9a8c70b26494d3e38386e4a68321ac434886111c24d029a6c67121c94d2e0f386f30b414d261c988a4a68f0b8c8f353458c5e0dba9a1d0eb116d4d061c887830f0218a435e836ea67f1af43c2533d8ce22262972c39722d745ac97290e4a6771c0487253398c461dba99bc253051d4cd612982b6a66705ac1b6533183ce0c22270c68b09c14cbe0ff8320962f113c58b532d82564b5a981c2e7071a4c0a995c79f0a1d4ca63f9880f06994c9e9378b32a64b1d9c8ab8780a1831be417490c0a6470e4c38b91750f014c8639486e4a63f1c1487a531d8832492c46491b50a1e4c6e0b491b0a5ff1bc433192fe9103225427a927b11014c6604c8036a62f1a2c3c553158cc61d9a989c7210b9d4bce1ca92f2a6230b2c1d5530f878210d2986c67f22154c2e0ff8318a4d7198493546fb8df60d4c3a553098de2436c133530782ae04e2982c2e923111c6e38d8568a60721ac434886111c222dc314910aa60307fc2d852ff87061dba97ec2e906e94bee1c68c0ca5f321dc3c0527b810649ea97bc7070256129293bc711026611bc273925f24ee12ea97ac38d05ce05ac1b7862f21f14bce12e913aa5e3093c1c091dea3ab21fc39b4c8384a60b2c1474bad827e46ac084837491b31eb4464471b8a4a0dcc1cc90d511b231d46458c830e362eb464486610dd21d9c46788d310fe1e848888727189e139c39b8585066e07141d44ab585ce42c246cc39921aa14941b98bad25e223646548cc51996106438d911121f21c9c4328c69109e04cc27391d491b305ac1b9838d0a4a2364888872706e63dc40bf91ab07563cf4165813315694bc697892e318154bc69718c09222248fc3938bd6975b43543af871f0df21e34321863d0aca225423b84f506a61b943a38bad080e0f8c8a08033006a12941798183234947d619b91f495bb1bec56e52ef8c9a0a3a976c1330e3a4752975c2e706d14ba60ae813ca5cf106c61f52e58c6618ec44b516b8d8e1b3c8b5878ca5c71a2c12e8896a5c31c1c09584a2a5bf128c25092dd8e060f2a96dc47709454b668a7850ea5af1c1c18e52d584c2438a969c08508d54b46174831ca59f113c84c52cd82b204e295ec54b0cfe46cc22792bd11d14b2e3df87a4a59307fc963c66f0b694b1631185a2a587093c172836ca583129c0b2840b0a014afe12b90e2a57b069c2c352bb85d21b9295cc70b0dd2188295bc8db23861d9a95ac65b0dde1d9a959c25722754ac6130924384c6468a5c1c1f3051522363908b8286e70dcc5cd9243111924de49b863916314abe39286870f154ab61ca92368c43436c28586210c4e1d9c8ab877ca343468425d52ab90e221bc8e190c50ece18743be52a9a18a142c952c6270ef9437e2e88746976f17441e685c6970717d494f437396e60dcc5db90df170614dc9528b9aa54f095c0ba9188a54b1b9c33f86f917661c2c943877c88a702f420b8453088d4a8e23c849ea543455c911529f8d12171a94ec17506f10dce86f837317071bfc5da437386e615845c18b9b0a6e437c37c8bb309ce1b9c94b8b72a5370ed41f052998dd24a5e296924b089e48c691888d2a52b066425d50df86e62e6c5b990df176a1184949c52d089e14c484e52918d0e1c9420284130b8d4a3e34387250b9e171c945c23d0c354a2623b849ea4cb3ee47d7843d1d310dce2b4837324a30e6486a51af91a61d9a5d6c6e509be042487849658556142a1b9cb9b24860dcc44645dd8cda1bf43b84373973646bc5c18373176a17745d68b730ad60f4c9448bb309ce25944b1928b21124994928528996e62e6c37a871f08c2113c8428405080e1d1a940c6eb0b3d) (ReplayFast.packedGroup 6 0x17645a34de59bca379c1fa8e06a407522c9018d8ca9370c149be549982a6052c69054978c8e16542cc8fb79f6e087aa4ac04500820a42a49d1db0e6220441a6549181a2523e04a80b0a737164c2cc939aa90352045a8548da91a346417e8d12a91b0bfc1818d82a91708bc1148d7c9bcb0ff41fc8de4920b07444825485a90a1e92a44c0d101b233b2a43c7a90f4a1ecc9dcc7bf277152163df811c862b0c5451254839c0e160470a4d939b2636cc1128da49b2708cc1148d92a8eb1014a3a4d739c2635bc6b985751ad9384e7098dfb0aee380a709c5810af2384a68fcd210b02347a9ffc65327fd52062e98b54a8ff2d1c2ea8b4ea8fb03248ed4a258b2616645124c9fa8fa32542f08c9ea8fb17542ec8c969ad316746b4547b8da61b7c2ca859707c6137a6e3ce291c2e1cc46e35479a8f216042bf8e0ea8f337fc2be8dfaa8ef18bc28854758b2a165c26283e4a8d31ec405853f59c2e382c2c08d78a76f10241e542d785ae09243555301865634b293ac40927b91e5e3cb87f0a4c749d4161514386460aca893c0e908c534f630686a89a171f9c3cc4a5d8abe305a512c2410409270e379859d061124e63bd8d3f1a1521766f98e13096a34f242dc20b056920be435886106d11d0e20886a727c117160b9816f006d134633b870b22e11276382930080bf013402f8e868933450c276412986962174277405f9a1e3434028804f1d763a7c26885c30b8a126402f87470e92132c3a1405f9a1a343c0278e9f00a23aec26885c50932501402f89c31d8d017e24e859b0252013c74f93f51d52343468780511d7613442e28499280a170c76785b700c2017c39885ef105e216ca3b946902751276094804f1d3e4fd475480511d7613442e18ecf06463a6c24e8ec70e6224e4495c2fd1d5512760278e9f1a1a343c0288ebb09a2171424c9405138512660288ebb009e3a7c26885c31d9e17140948d0f1a1a1b3c37c870327ea0c8c7548e9b093a3b1c24a84991d6e24ac73e44d78cde43d2268c04f1d3e014475d8d0f1a1a135c10f803103be28942689127027528960288ebb009e3a7c26b821f0062270c76391191d3604a437c870327ea3aa424e8ecf080e185a24ec7030df228943988eb7127212741818e7c938705749db44d7809e3a7c88c8e9b00a23aec047808b09ae3b1c26583e5006604ea26bc04f1d3e08ec754823d1d9e022c09484e50e621d3c49c830324c639f2094c0511d76343468781290e0e135ca028139009e3a7c6868d0f00a23aec383812909a2077c265808b1386087a094c04f1d3e014475d812914ba056c0ae91271d523b1c2e187311d9d04a617a800700ba297409494691cfa215c3df811894bb51d4383804f1d3e014475d8d0f1a1a2972a34c05d00c205640ae8e991d8e51a4278547780a23aec02e80610956132c2778ec6a8eb04ac0288ebb080a10040468707094a11dca39c47d027551c60768462944b1cc42ce8a24a8d720c442d492b860616744954a5d827600cca0285c507c9134626884d70dc9270e0288ebb09a63b346868d0f09ae5014763804f1d3e170ca3592af1d9e270c39890f11d51270e52e855f138551bea02813ea24f02340459126a8db08ec10f546b8b8617143a3546980a23aec2c085771d863b3420193ad09a600cc09d808508c5507e0eb8200a72308e412385cca5ab11bc9c842ef85de4b528b7c5b5048643d2804c6eb283d398e07680ef0755231e7318fd704e64022436c86d0f89098e371916e84c319341308263118d47568ea88dca8cf4434048860f0e9d519616d86aaa8c71c5c8b8540fa81e22e2a30c2410411517e2ca8729269f11dc9a7545d8e2a11bc359526ba45e14ac935545ba5421df2359c5290c411ac635986330d6123162c788c4a8b31bd43b9545782b204eaa2ad14f0a21514e3b392550e655146171871d0f5948d622a841b0cf21954294876711a223244698847236a1e8422392350a1d1e4e2b08792a89f04cc7a8528d8cf2163c2ec928ca89b056c09e544b91a2224c349516f8a46107c8b7520b8e2a482a6c8c7a91b215126337828ea88f105c22254458bc21ccaa21c2fd0b41510646e887f0e654e9612a8259274950fe43088e322e150f606982c301621ec43f848798e6621e42dd543ba2e218a41b348a390fe228aa1cc7290b8d50de34191c6a86b4dfc8b8543384860822a18c40d079550be8f6812d066150b643488d30ed923361e988cca85719dc32b942988b21a4aa13c24f06cd50262e882bd0d294ffe33b870b0bc250248b852438dc64ffc9219188a84b10741e550bd872642f2a08d41111bd508e20a851a914307fc337828a90fb21f44505393a7262372a10c4770a01507e2f0859ea83b21f445d541b88f204ac2535419a18a45c245fc6770a7a22fc3be541785da047c18e541588f214c4970541382560c62a08c8930d29503e862877ca81b1bc41bf9222a81745ec3be53018cde4c02a04d17b0d250d8e1b18c9e80e7183c0398090a80f0c0c0f4474382b61d0c39f813b280b042c08486e4a8071a24159540181ea0462989c6152626186a9ffc2ef04c246229fec11927f70d1c9fcc8130f8908462dc8210a7ef19bc2d853f582b608ec1ae47eb90721faa2e0c5c107c54fce0688039009a03d43d553f182c6037c8c0469b8d421a6c32753ef80de01ac03393ed90b2)) (q (ReplayFast.packedGroup 6 0x1ffc45c558d8bea562e39085c8ab13065c0738932ab0f17440f285b087bf01641ef8036ab0b496c158558382ba04ea8c5c2b323160aea89cd1392b03458c271557f805e03128cbd1970b6243742da557d84c2098c1bd520b8b6a45bc1004965a41611bc2a7896511b555ee8c7889eaaf30b6c33586aeaaef3f7413b8e66970709545c15575a89a04f40ab831caae718a48b855718cb61bbc2d0451faade171428e851f090e107c01b556f890a107428d52d9883214ac96c92b483c707cc0f1527d85d249f2ab6c6530bc233ec4499009084a1a4a08fc41d083e171401b811f032155ae911918723bd55a62f09567a7261342ab2c66924021b1c87255638492186aa08c6770ca613442f09410aac31c7c3c6554b919218a4aa5555f84a619ac327555da446455c9a4555b8de61784a645273883214ac93955598eee30e431986c70f1955561be9554aaaf4dfc26852a1a54245c2a13c2e506fa509aaaac2e5049e0d9c40d88190fde1fec37981e712060c2415e8337074d532619e87110e6943460a594c88253055409440738c1a01ca861c58f218519263ab90d08153192405452b78caa4adaaa7c6552a9d4ea60a793a8a92f18d4a4b53fd829a4ff2946c71925194eae20493aa8e77102c39d444b8aaa112a859c6572165331e20c8cc6a87f1c5ca1f546b87e251aa843c70b210d1f562ae87d4a7e705149f953e588264f9291ac549246949de29f9276a2ab02348aa519b85ce466aa31c67728c5130e0ae84c2a63f052498f553187fe54c2a97c14d2a5d54ae204952aa3f301548fc54bd829a52f2a4dc22329350b5e33582d6aaa7052c08b53f184924fc2108c2290421501e1169406a7a709249e9471b8a6e1c6a981c54b2691491e2ab93028b231c3492341d58b220752a9fc15d2a7d54e61219538a78b10449e2538f82ca5372091c123271d534e12094d2a9c3055ca7053bb84864eea9dac249276953d611e94f4a6fb088c9be50098ca64022a46c6352919170620385c0918b19f446255518212458a9d6c40327594e8e06493a2a6f708fc9bd4f8b819e3e2a9c5c0db27154c362af930c91671c4c459405f8096017a9f4c72527d14b2638292c88773100c1dc42df8c6e0b7a8a0c401228144de0229136a87f0e3ca1f9164a337093c1c78366a1a3163c868919a8153043c0548178a56f4adca31552385da548aaa7d2a128c555361669336a3971c7c8e5554ba2060d9a44bc397112d4e7e30e8623273d552636a8520a3bb09148ee5547879600bc05c5545847e0802aa1c4110d4e5506123861aa8d705241d884b5078651ac277553f899a04ea261c4c3027554f638185b2a63f12d407e81348b9b1ca42e642ad84024c7c10140c18dee16c2008c0110181029612f82ad014954ee071925aaa7316ac102553781ee053c08b553582aa1ea2a99c66b0d5954c60aa873109e154be181811caa5b1a34232528fa51e18429d8c06d00d24ec2a95c04701d20244a94c0290795549e0b280ed2301549607480b8a213091c88440a78152029c327552385d600daa90c0350405547e0718462a3f305648fc52bb8ec64aea896d27d225a54760b8816d2309546e20b842eaa33165c2ca86df0da61364a8bc40307c54f7e9ef9515983a155462a53df8ab6154461342b981124f7a158c2b90c860ac2380cc390eee1bd4380877ea17b147c290847f0ad51f5685e87d511c6442aa89c8d119f6168aa88d1d1217e1622a87c0df24b5543623f85610a35424e32a940ca10f1ba4a2d4ec59d8a424c21e9086aa171a042e3550990de43148c153bf82864efaa83c4d302754f061328206821f043c9e05505807e0fd48ed5503880a0242a80c0511b2153fe3468460a9fb0c0c1a654fb8f8a0a4e409834c85130a2431d8292a71f00ac012801d00624e3a9e1c40d27851f3609a87cd07b153e60b294c0a75313bc9d48856a76b059c9da54f7843e452c2e354f58b86087a26bc20109ae0812a79c3ef07a953c61248090a9df14c4a76c4790a4153ae06f80c4a9d3180c33386aaa9cf103c89354e5880a0f82a71c7d90395538607f813aa9bf11e428e54dd881e14029e7c051279d51a60699468a9b700740128090a9b3076c17954d78036008c0484317862e0c4437253b98f624ee2a34c14d046209d417f834b27fa20340069468a7f34fe408e5471881e51c2a6ac3b707954ec60378273276207ac3f087e30f661f0c058800d022d534e1888204a9a3092430b54cf98e614ac64d54cd82964eba04fc09d013e193aa65c4c92985532601d81cb0fb21f6c3df87a9000e045aa0fc237283d531e045813c8f5700ec3d554c58076053c1fd87aaa98705749ae54c18082039404842a58dd2488a14cc299054a193aa5fc0e9013e02e2a5ec0f706060462a5dc085011a118aa5cc08b011a170c30c53bb881a4eea3f4c15d099204ea3d3c7a710260d1a109c7e9042551ce07b91f7829e045c8fb84ec899f133ca3954b7820e458aa5ac22303a207b2a59c47709ea1be4252529b88024a6a884c0ef221152c601f83f723b552be68a85b91a3952b625a8d40a95738542bb8e22a95302848c254a79aaa16046a9548d8c8e529a6dcd48d1b0236e41828d169a13032c68454a785224e6c14754a59a22053c6b754a38ce2528636590e4a93f0bfc0a68118a93b103c9f0548b8b2616546f3cb451692) (q (ReplayFast.packedGroup 6 0x2b3c335962511be33ec16d8c9b0d0a094c147828b016e07942d085d10baa1ab46518463081e100ca0a83230b955896b129170adbb0f2c25356dba1a60e3c38882e704ca31e42988c2d0cfe45c446d90eb2d76073cb605573a82a58e4253840b28494d0e37485078cc2141a30fd34311b5141e29593252492187c28388c9218a440cab956d9882a58e2b6bc3812d4122be43f88aeac7b0b9cb1e56d58832149c87c56d38a7a42d446d82ab21d64bd2b64c8db21d60aac29392f4915f163437588af2d915b4609592e1094e102c0c88195039e551ab67c6ed29915b3635f85092d971d6c127865911355b2680494452d8f0f04b62c4e5093d51163759444ad87151c8d956c18a6211e4567824f284e0dbc5a081690e0e04ac2908195227e129ab5bc40b094d1e7e33f96930f3e5adc46f56bb849e509c1b796bb168147c616a91f0ad7f02441ae80b703fe0a22b5ec24f284e0dbc5ab96bb82d243ca3cfd6930aa61e7ab5ccaad284e2c6ab5bc6bf2c755ad60998c528b431bac32e85a0a48f491c28756b38556143a99dc67126755ac637f8772ad5f094c14556ad89ce160ab55c54b21695aa61e78794ad4f2184471881d10d211bc2a787850c4e144ab52c4dd0e524502b51c68505695a8638886e92cf15a7e29e9258ad3b1cdc08991b6ad3711649ff5699ac76206ab4bc7a121cf151c87356958cd225cab49c67f0aa61e12b48c67f0ab21e12b3cc2e7071e4e7c91196792cf55a3e12982b4ad1b18e432086aaad171ca434485c8850b021c042835c84ff09fc142864eaae755cc1b75689875e0a6c1d456878d02172ab42c2bd075d435e86b8a7aad0718e432694950c820b2c9e6881703e6047aa24c25728915a0636b85c6acff0cf49ad567dab2a237ab3dd39f254159e6464862922064592990c595264159de9868aa6a8731a24a1c56598e2259648b856758d021ca42f985c690b7216c2de567385ce0dbaad5c8db23864922a3bc2e70eb205acad395ab28ed59c6084813eacdf19ac3555419a8320d9ab15c67f261a58ec46f52f187024bc4a0cd1870edd4e36340962a8c3f4e3430f862528321d9ab36c6710eed59ae32082b4acd30ad4105832eaccf0634144487d8bc221f2b32c55f1851553e33b954eab3f1a1c392959eacc71fec1845661953243bc583565f8a664a728f5c68b23d5597632a8766acb7102423448d98b1a236495a56598cee19fc614536fa6de233ab2bd0c52306307ab2ac2cb2c7d594e1299612ac5b58b4268532188fe4c82b1cc38f05ce146c290853702d258e43c056518a6658c2b27c24f287d0b5e120916d05ad59362288bc0976f105c3498bb70889592e9868bc0ac932324862918316dd591e1c98b62a67343ac8e1933906cd5916158823d24f158ae333962aac87104423156418cee4adab1fc253114151dea3b836eac7b093c45b563b8eb6093cacac4172b2958e6876836e8c5718bc3159105116d4e363aa88ad23ce236c467938cab4f0e34173816b2b4d58de38591d0ac6b16543088e28ac670e44a1351cf85a6473a94ac55d252958c6334877690f7440c43d562f8f261904a86562d91b643aca13528585ca31e43a8839102d6569c28986270c564a12b15c5f30d5558a6568838316851e3e2b2878eac4f0b4c15856258cfe30b2b11c66f06455886321828eac3f199c87a561d8cfe198c843538da71a1d9ab0dc173083e148ab0ccbc12c2f19fc2af877cac2b19ac147561385960a3c9d09334a31f163c8c752b98aae4ae2b08c5e11929583e0928318ac1b06440cb809b02f1582e053818eac1305e40c75607a742063ab02cc2d08a232a2b01d3a10569580682890590e62408aaffc64d083a107ca4a8036abfb2cf42288b14abf71584a1b55f98e4e1b92afbc6690ee157d623f85610a4557ce0ba8533231257c63268520abdf01140218320abdb114460b47938e4e1e4aaf5c67b0c9157a64699248abcf05ac2ab93410a191b063ad90eb0d81121e85b84870a4129762ae8a5ca833506446455e5881613623cfc79f2371578eaf1855f0aae307aaf1cc7b0aaa30baaf0ceab03523e62aafc6852abd46fe3af868b237d56e639385610f1d471e2b091c68d831b044564487890a121cadc864eabb70ba4aed55df9d5e3ce40d08f9eabbb0af40f28288abb70e6c91b55d98d0e171aaebc8c10e65575602380450b692ac655885cd1591574e0ba825d260957469ca818eab9f191437255cdaa461b92360c62d0d820d9aae5c5d1066e1d32905c6f724154d5638e9354ab9317441e090f489af0f0426b55c78e42171aae2c6cf0dae1d32ae1c05700b2173aae0c17524f956fe92d82b6886f00fc01c8436ab7b03dc08c55bb8bb21c3439a55a98b1e56a290dc033006a486aadcc25f04b600daadbc41f083a548c01b81f3063556d62c7867d113556ce23f86e4a31f19f48c755b18cf256b2ad7c6530bc21a4aad6c4510d2521f6804887d0d2556ae40c85110c56479aad4c71923cd078e17581e2ab4f1d6c432886b23ce2184316836eab4b19bcad1c1f50515078e12a81e2ab4301140208288ab3f082c2e4559d806605e2acdc10f02f14cbe382932ea68f1c449a351fd8e5247f2accc4170869565e07380b8ab2b199444d43b7876e1082ac9ce951e2a06ec7de51c18cf24702740c1a91d0109861308263231156464498696ab1f) (ReplayFast.packedGroup 6 0x237c41e88931636105c05681f503f61c0c5588b570cae135a257c11f095e47d490ec71105ce1d6c2988479282a04ac38384a708160f2ca6a956f2c7214dc311921d216947d625782cb023e1d8422e80a521a61c442988479282a04ac38384e5094e102c2a594d5226642d4aaf88dd197621fc22c951123ea1cda257c2cb04a6117405290d3071e2d2cb4d8b570cd61a14145828f0646580a08fc45d014a434c395811f0d6e1bac376934713e227cc6408b37025612740ff92c90632103425753478a7a42d49a2c8db05564962257c34f06a20b54b5f4131889e511a08fc45d014a434c64a84af0cde094c165828b03ca595408f845d014a434c1c7871105ce237446d88e10ff647b443f82ab21d61e84ab68751268a2cdc19e94c906620cbc39b830d029204c411484e90f56072422d8586895f117405290d3192a0b2c22e90d3023e02949a38c810b1a0e3c38882e70eb6237c46e88e119f647b443f91e70f4212bc3a88b37025654cc198832f0e6a1644b5a820b0ba25a2c6435533866e0c640f285a10ba21cc42ea85e10b06321c645844d0d1254ca257c711067a5324198832f0e6e16442e884af0416321cb458c52a68f5b4c052411fa1a61174052811f268e27cc33787032baa149438882e704a60b2cb2a828f05162cdc05a81e503ea0cf48d184d111ba32563f690b489a31fec43f969d0619047e9a3845d21a61c441c780a51902047c645866b05b627cc4f8852506be094c64a84d0a68f149c0525345a5ea02929a1c761282a13042b5530faa46171420f8520a43b1c1c095858d11be237467d887f23ce11b497084a709ca0f0490e45cb85b619bc2e552c5815a4c3a90ec5a30e6e079490e4c9584a60a3c14580b7016a07e40f991a32c49117637480a5071e1c4422e4c7382d20652564c53129bd22be33582db0b97094c268c28f051602dc558445d8cc214b42a59324823f134446e887f27fe15eca2240a5a1a60e3c38882e70eb6047c34684d111ba236c3fd91ed10fe470cab680a5067a1bb4aad962d29920cc439b85d10bda17ac0a49093159e326c33787030b6243d40f283c9061a03d43d591f7018e1174257846b1c124d1a052c38f023e134446d90eb21a60b9c2e580a5159e22bc63c96c10a62073cb5d48afa1a602941c7811f09a2236c87585cb2c7a2b3a052c5cb023e0e3c26888dd10fe237c67d871105ce1d6c37496d72c8223ec47c8a730a4a1c1c09588af158e164c2958abb0ec211e4a0a84a709ca0f1c39987370ba2176419b8ac9063a0c6434486d705d6548c2d685c90b8a097c20f809f014a02aa2e5d0d3023e0e3c26888df19f6237438882e70eb631cc5a085cb18f21c1c43f812b0a62505445784e5193612740ff85d106320cdc39c45cba1a631cc5a08a1105ce1c441c7811f09a223748f6956d0b96595464d4c73871e047c374954f26864b14b2085250caa32541b2838f09a2237c33b868d0e224d140958c73093a07fc2e88319066e559a639c12b0e0e31cc23c9572a68b1d6c59684792c72118420a95fd1c12226a64ac38f023e1ba4173871109a2237496296410a4a195446d90eb10fe237c449883d0cee1d6c1b7824b0c5a18bc8f3846d0e5656dc383934525c204ac27284a705961cdc399840b066e17442ec83cb075e32541da943927ad56de3468b3b0cde1c0c16595fd051e02b4a04534385ce1c441c79342aadb013c0268334a8131a4cae48430a68b1274a0488a0a58b1ba4b20900989a2237c33b956c8b970e3c26888dd10fe237c67d871105ce1d6c2c686eb282255a49ff9009288a479c06d8341067e0fdc237849889af114434984310ba2135a08fc38f0e220b9c2e586e9023e4b142838c74a58b172cb50811f06fe2cf409587072dae2b2c5028a070dd20e3c38884790a62505425384e52cb20f0446f88dd19f621fc39b8733066e1744a0b83192b6e12740f29639258a325a08fc5cb0dd20e3c38882e70a0e047a942d3450a25047e2e596a106fe1ba41c7877b0e220d7c08f82db0cd656849428b2d13c61984129963f05160a3c0fc81f3016e02d48d196250a4a578c992562582561c1c97084a7081602441e581cd00665832942c11f05b619ac3b084790a621a14129828b051e02dc9d08ab1056a1c1c09594152c7e4464253840b284a1654aaf4ab184a61a1433593a1056a446419185f30e0643d4a9983c908c5047e2e596a106fe5b5c37487110e562aec47d88f914e611e429887070256505425384e5081659dc46f88dd19f621fc39987370ba20cdc18c831d03ca0bac28f811f039e07349eb8091095613140fe823715621754563411f88f21c1c298812b094e0f0447c88fb0322047c2e29639078e188c2d18ac68b97434c2e58ca88c3f1bac388833d2992164419783310ba2331410581332d1631a22e5d0d3071e1c44173875b0b96140c30f82db0cd6589412988df11ba0a3c1458cfb0ff647b443f81e52db6326cb1f8b41067a1bb4a64830d06621cdc1ff80f523ee11bc94256db8d0a163437585a123ce17442ea846f0d5a328c62d943907ba449a30fd0d30b960e3c1738acf049e187cb12c5030ea242d22e5d0d3071e1c44b6d8c79159e1d8416d866b2c4a237443f85cb0b26557c381853108f22854388864d279a22840fa8b412bfe0cf43768121236f46dc39b45cba1a65b6c63c8711071e))))) (q (q (q (ReplayFast.packedGroup 6 0xdee178837a822b053c07b8114ac4b1d6492f846f0fb9580e29b95e989ce4a5aaecc8cf2445572609595bb8e0e0c82adbd2ff0706079cb3188ceab5f04ac968c70725a155ce43495e88ea755c43a992b4aadb0f0408984a6aacf1534935555b8a4a129a9d2c12b259251dc99783c7274954ce07a87aaaa37094c16688a0aa23164cb1a545d8a7a51729a5c7152d214c863b093208987197c9a5410b8216130a9f8c05327e14f4e20993d2a9a7076ca6952f1869e4bc2a64c5d10baa171c66454778cde04ac96481ff05224cbc1e380b52a45511e16596aea853106429384328c5b17543168590a427197c9a581e72425507632f85d5269650742c853cd82961eaa9a3c68322220e641698973239e1c94b2284112a3d02fe20b84510cf2111c22280bd017e5aa29a1c6330c760aea985c7252bb14bc6121831885af0b6c16b52d386fa2baa942c08d25a548a611f83aea43b17642ea8b46a3eb0e341b751d78cf231228e0c66d2ba944fe33192f0a1f706a476150d7889e546a70ec549252d384632988a38bc251144518ab09c03116484e4c9583ea4f32630c8710b052ac633c84550d2522be20b91d690b7082c19a4823871a51da3f6c65723811e7e33c84552b5d19261ff84988c5b50742d045098ea61d9a26bc12b261512be1da83ca88bb43ac1559284823f19ac3429464814b434c052845d095e32543ad82e711ba135c2c687110dd6479c08f865f071e236c875824f06de237c3248509113619fc3164649823e093c3ad84d70b1a237c257845d21a6187c61244d791b6047c12782ab11be12bc22e80a521a61cac3ad84d70956150c273925f0ef6158c612861f089e3844700840f0572118a26bc11f05ce0e3c46d90eb049e12bc22e90d309ae22dc62944d7871e047c257845d014a434c38884d71902149c3cf8c3689af0b9c1c788db21d6047c127836f095e117405290d30eb61fb426b862d0cca236c15588df108e19fc30f844f082e192435f844524b20f34b3a8c868c5b12bc869845d023e0b9c1c788db21d6093c45b8c2489af1fb412788db0556237c3ad846109ae309462092590cee5b3208fc11f08ba434c05284af2d922b0a2e5c4550d2d135e30f844f1c11134622c86570d2d12be05296ab11be0b9c388838f11ba47b426b875b0b1a1bac8f384af0b3621fc08f845d014a434c268824f0b96487453d45cb8dd61c4419e94c9065e1cdc2c885d10416139c56f91fd156d134646f88db21d6135c46e875b05ce163438886eb23ce1974375859b023e1174869838f0e2214c490e84d10cfe5ae2257c11f08ba434c3ad84af15c6093c31644d78e22029426b88df108e047c22e90d30b960b4c411824b049e14c44578ab110b5208e26b85cb0e22029408f845d21a60b9c1c788db21d60dbc0b482d30d0a237c298847929be318485b96390a6e18e4326841f083a205c42d942710462d2c38396d09047236c875942711be1dec3ad87032baa17cc41196b916a619fc2c7959490b71a14445884715b22ab42f9867f11d22b7c05d885a9047548c9a145cb8e22029446f8893023e117486985cb0c4618a4127942915c51c1633b86928b970b9c1c788db21d60dbc0b488df0a62208c2308c410e0a48a226bc5d1023e117405290d30e22135c2e5852518c3237c4238479115e58e431c8972915f0b4c3428761049618a41278817121e2b642c986670e061ab432790f50b621074a5f8aad0792151c47484630176073c15a8193223208742e245cb89ae0b4c34285d111c21e8446d90eb023e02941c782e70b960dbc0b488ae9563151c55648af8a6211e4a6f85210a6e18e4356844d297e161c0e281928b970b4c34285d111c21e8446e91ed11be211c08f845d014a434c1c7871105ce092c314824f15b2199c3568aad089a151c474858301761cc4b3444d791b643ac46f811f08ba0294869838f0e220b9c26b836f02d2172c29288230e0913463ad846d0d7e134444d48238cee11e426884611046116470448238eb6195c44d47058a4a2b8c65d942716ae1c1409584792d7a06542538521039e44fa2e5d0d3014a117408f84d711be1c442e5468f84ea50f22e5c75b0a6211e42688e1d0b9518b635f8ae31882187e33f95948b97118484e85cb0cee1a3c44d45cb95c658ac62044d791ba21fc46f8893107a1c44173875b0c4618a4316862f04a2093c5718ad90bda116434b943d086610c429283c10e06135c23c84a723ce04ac3768a7a89af1c4423686b7094e127c09584e521ad12be052838f2d350e262a390fa823f099422e80a521a60e3c38882e7023e1d8425786e70dd61bb426b8a2b169628a4a0a812b0a6211e427284a70816152ca1290b52c72148446f88db0c4618a40b4817302de224c8758369230a557c1c48cbb1046116434b95110fea1a4c11981c90585135e38890d308ba0e3c25786e70dda19bc12982cb2caa0a2c1478b1b03f607d4056867f082e172c8b88b5711be195c41e889309ad134631796d8895f047c05282e7095e187c26888dd2d55134616582530cde0a2c0f2833d0e2214c423c870309a1187e05296ab095e237443f90d3014a117417a833d071e0b9c38891ed065e082ca6485d10e6e139c558955b115e187a558cc612d1622bc65b95bb197512be165825308ba434c1c78711095e19bcb2a828b051e2c6c05b867f22e2) (ReplayFast.packedGroup 6 0x45c97f847528a928361318a0d159939861cb92e5195a02fc1318acd1cc228361c195db167d1afe2ab86be941304ac383803723464e64453c3c7094d1afe8698cad017e45d48d98c2a8b7f19f42df40bf817e4bcc59f40bf914e30ac12e879d04ba0e2c34580bf0576462c05091a4817f44b46568ca7173a1bc41318acd0706198c10592b30dae138429b80bf0ac231dc8d8824d82d249ca05fc263159a1b5c87788cf109e47b446888931116211c270853705c619e4331875518b21c7409985bf0666328419c833b017e0f3498585d12b5902fe1318acd141a282425f86bf08e211cc05f824d21654ace1c59236a3e3153c38a8620a25b4b94453ccaf112f0e4c5ce479d8d06225a131c395173a098c657839321b205d463b8557076f15a4838426384c632643378257072e4afc1db88a70ee31a2c3ce43b7872e19bc12b86872c25098e5078a0b0ee231dc131965f1959098e3b88c7702ea1dc463b8b9d225a32bc1c987170cba0edc59f86f304ae283c505918904c60de429b852526491dc61ca912d195e155c5ce8257257e4694367816923e232b433887712d7621a49b151f184ae46940b492d8a25b095c1cb92e5234a32b40b4817518ee4b64288c55518550ede17483b7254e31da1dbc3b7194e4acc1c5927d02d21c1c20c912d0c6a19c43378cad193214ac37792b5119246d4288846d08de4aec62c8727173a5904657512d941e282c896927d02e205b4174870704ae56bc095832103e607e401b91a3094e4b841e2816723e20242896d2b324fa095cad78185073a0a3a1dec09b006d0ede95983b7072e32ba1dbc685141e19ac50595c118ee4acc1c5927d02d20ba43b1817102da44b48c28557185631dc20c87070cfe10841db83bd0dca1c243c288db055604acaad850ead7b1c5c5ce56bb8a4a4662ad9c7612b655ae61738b9caa974e7cb3d954b24455ad61c68b9c92231c1c0228043063d017669f891080331f0400c805d02311fce7548f2f03423e4a0f4c22b05861fcc3f087a9001207a2b54c04f120958560b593330d861432affc46f02d6144a457c58d0cba22bc47448798e1e0f4c33e8878a6db05d49b651518e1e4542aeec6792bb95536335954ca8cb19aca3254c98d525324355451b8ad6146aa64c0ef08c549562ea85e1199e332434094c8984f152461342a5a4aa0a92a22c70b288922ce2ea88b296db2db40528bbeaaaf2fa40528b94a88b555ca2248798baa21e2af4c5470a7a2efaaeec5e12b59568e13e80d304f556061169570aad72f2c0528b76a55346d49545477976a02946055423873a1ac2982c1752be24c128ecc151039647641a3537f8fea0b0a685c70b2c6e4dfca2242159a1608529c9c3910d794dc646d91c326cf14b495a46bd8f061e0431486bca4030e5c900533f8cd645b4357530f81ea050c9b852778eae19fc20b889b1036237c99f8366a20b1b34363958109b1412e3ab82e7220a4592603c779187d301633b87829807093c1c0956a980315449174bf98e2e59e25f7c39924011a8e351864e97c71a2c3c64bd58e1a19542ec9452978b19fc2a9877c96cb0e441c98b6696171c2c9c99636953b0954ad1498f880a0f924c6c3992b711966391874c885f10bc37f8c050df2300c36396b5180e4c5c37f8c0517de1be460186e724ee2f8c29b856117aa57a45e2442f8cb22a741298b651802196454e933d180a19545f7927717c614c423c84590a5a412c601898d17f21bbc95a88d111a6508c2178cfb11261e840c0898f0d2e0af414782890c72079428d85a30a6e0f04b628582931f19dc88a8c06931b2fbc99e8c050a5a116432a927717c614c43b0898d131e164c337947716161bc492588d1284610bc449812103024c3a825cbef267a301429684590caa49dc5f185310ec2263c92688d1284610bc67d8893025604840c0948d20962fe4337930f85220a3c0fa82bd2bfe4d9c34b504b8caa1784ab895dd0d311966b548b6518022fbc22c865924ee2f8c2988479131a263c296904b161604ac2539423249a4ad46018bf915ba0f1c175930ea09714b4298838308c2412a217c8d30f42234441e847929be148429b84150b065b1c217542391a61e84468883d08f2128c25384e50782160c21785372845580e16d961496cb49dc5f19651180a2fbc34282d30a5a1984b01838b0732301c5b2854b0e2e4c94b5a86ef180653a45fc56b58e162fbc92688c9218a585c5e2560397de49dc5f19651180a1a1429696b518061ba492688d11192234c42390c50f425ae4603879324ae2f54b018bc4ad732fbc95e8bc4ad6b2fbc93b8be32ca23014298852d20de4454603839316c95abe936823104661cd2b3bc49f0312129293bd2772ced48ee33085270d761ad491d9258ad57149c9acd17526b21e0443486bb2d3d49de88a8c03248a49dab54d0d3180949de5f78bd524ee2d92acdc8630b0d4e5e27a8564814f029cacd51afa6d24efa43bc87704ce4e5c3c188690d6a18748d756a182663d5ab4ec0a102f15a6e2af91b2ad2310f47a85677980e434c6029159178959d67cc819b2cd34e8475554f1882253c2b31cecd03423d62b2cc5430e2a4742b22c4550caa160c4318766ac7f153c91e563d8e161df22d8c7030b6158e62728588ac6b11dc27a84dc920b088c482562d827a04e43919404ac5711dc37c84f5093d)) (q (ReplayFast.packedGroup 6 0x1634127861e8f2757d432087928c63095c644868b238e319c5d982e7071a30fc318820b2162201444585bf0f7518c661f8257191218c405d8b5502d214c412b8c8907321a2c3c682bb0daa57c25aac68b17660b9c1c6875b0732435415d8cc30496094c2c7867d06de2b84aca881a8c6318c41278ae1187e095c64480bf267a14c42308ccb115f113c296909c8c6330fc318867d0f774944661463184ae322434591c718ce02fc2a28c3f0eb6118420b844f11d222bc8b38cb9221e332c29686610a6237f4318461f8c3e30fa12bd0d3017e095c29d8c3e84af332c3dd8b55180e2b8461586f1017e14a463b837f1812095c1cb91a502d24b9c2878c9990d2234c62c4c77817e14a464c8c0904ae0e5c8d2816925ce31dc2874c998de202fc29482e502d6444c999862324e5301e3dd8b55199602fc2948663180e1bc405f852925fe233c3ac91110e4e1c945d98c6719860b8c23795a88f77332c5228a430f7632646048c2b05d20e5c1ba816d02e20bbc01b913b0c8e18ec383812b2b5e4e6495890f7069e0f1c95d911d055a4bdc39393e498573334615917517e5326666587bb15c232641c68bb299330e0412780bf0a524d7c46491b522060d9c36191b9187d1eee3dd816924fa05ac6044c07980e33323ddcccb148a290c9d292d91971004603887a910721eec00883d698ef453c9af4c598a56492255ac38d156930ae1c98bb297e746cc61f4b9d8a9e11bcb53845d06de2cfe46d86290f092b3620183e4941f0e648e94a0d85ca1bc4a0c47778d72488a2dfc7190b7d1c0638387610c8a107cae645078ec2573c29140bf8eee31dc05f8bf31cc2141c65685332cda17745668c990cbe283438082e50de6509c0f3881b103233ec3fd85a3061e0f0408986ff24311c063bb8c770a0e32b42998700941b0df438045078eee31dc29885068a431c4c3c245078a0e148405f8bf3141a2b341c0877718ee05bc3458b9d238e316409f81331e6928365068b3f1856282c507877718ee14840b78173230a1d84657955f194e118485984512a1a31648d5944f173914863bb8c77141e282c6508a0d167e1c1c2908caf8e0e107c20e86410c9a18e4b4182cb2c262e0c1cf9417006d283628382f507322832650c77729da31da290cacd017e2fcc1c0824f0cc644b43bb8c77017e2fcc5078a0b08fe04142908c2b0a6e158420e841f195e548c1c8932124ee163c650512d817e2fcc56683810eee31dc23c912c9807198c601512d8eee31dc05f8bf3049e283c505851d0a42107420f8c2b0ad6548c88e8b9d1942477c2c7867d2d31220e876934a8eef30ac2888cad0eee10643368c990b1a02fc5f98671159a093c3348ca7110621a433c963b103605ac2aa85130d865ad41b74777985602fc5f98511195a220c434816b0aaa5aec3bb4ea791921db23b4c76906d914462958419110621a405f8bf302d6144428748978b2a164c30b45078cc202fc5f98ea706fe0e0459f8acd225a3a9c05f8bf306fe2cfc0958c990dde32bc8598ca7173a1c5c1738381159a225c383850718ee1d8423c94150a62129c205913329aa557a753ccaf112e3a9a7edccfb09853a9e6578ea72166329c65780bf17e645347ed88c9218a5af48b84fdb817e2fcc1278acd281a3f6a8a6d14d25661ae49ce52b3a2e21ad48a650b3995e2e7433b8655017e2fcc3ad82e7071e1c5c8b888df11ba236c67d90eb2386424c59f87071dea2b348598c77225a32642c686ef256a479c292846d282a04ac16584a70782102c2d1859f079607942e885d3076a0c848b69681194144b65078a0b274942ce05f8bf30cee1c5c1c7917111b643ac77a8acd2386424c8598b3e9deb0e048cd4883817e2fcc4708ef5194e2e744418caf207f0e3ca314883910631dc8698cad017e2fcc81f8381159a0dfc59f88d32167283c505852b256a4e9464c48839106434c65680bf17e640fc1bf8b3f141e282c2988707282a04ac23c83210632129c17583510816147c2b08500910702fc5f990d3195a40fc1bf8b3f0e0e0e045668ef5194e1954469888303ca07fc64c86ef256a168c29283c10a56506c63b503fa07e2b348698cad1dea329c46980bf17e648948498c992caa2cfa81fc81d207e02fc5f9824f2d6a0d9a81fc0bf2d722fca81dc65524453fde38b943a9fb72cfca8d922519313cae1298f2a9f2b1ae41b64ef598563f6c05f8bf31f2a2b3412782d30eb6199420b8ef50c6232642c7938d19413f6e33f867d195e49446504f958d0a55e408f841104a619ac1698f2ba24e0a3a77ac58d0cba105c3184ea78cfe30aa506ca0d1cc302fcb5a8bf2941b2cfc05f8bf3141a398465695592aca443c86a8ca71932184465085d32aaa40fc7fb8acd064619c49a68fdb0d8e0c143c68ef50c864f42730c0bf17e62cfc1bf9040941b082c5068acd0ee3094c3b84a0d967e02fc5f9837d208102fe05f91b0941309241ae46bf8486080a05fc0bf02ea31da23acf3503423aaa131cea703423caa05fc6bf195e4b946568397017e098c295816d02e211d4730817d030a02e49ca8f9f010a3abc0d081391e7111d635f8caf072e4b94656852b05de282c507816d02e202fc1318acd08ea40ec1c18b3f05d2282223ac263159a02bc35f8caf072e4b94656852b083205a405f817f030628347ca8eef0296072c3ec87bf023a) (q (ReplayFast.packedGroup 6 0x5407d80f910720f5cad494f29c07164c2cb9430815702ac6f44df39c1e12d469d40ab8c8a02ec067804b008e191c37085930c6a16642cb86cb223a32b4248817f031202ac8c483cb0a6a01ec047840d006e03cc689948d2a120a3a689c6e10b2616542cc82032732344c6f98d89298a087c9014df39c0637446ed822f2989344e66b8d191a2609dc6f98aad06fe2a4aa84c3a3063944760c5911caa0702ec6f48525195a35e288ec187194d380e1828df396022c6c1c08a6c994f1b7c2c985970d96329c1e54cad8b26165c1e5807b195a048488e4d358b2a4502661ce291986382a4a5c32b1295119e233893890bb380c21e8df28a131bbc32d8508896f382c71285751c2d12c642e84b7096212cc69a44b79bde12dc69c54c982b24d721dec055020e0ef2a57ca4309bd52a621f84431bd9528636986df00aa016426f546d993e02fa98cc0532631327e2c98595193d515607f87e8959b16542cb8acc877b16642cb8041077950ee04a80d30161084604980b0823303dc08c4017842216e400b83d898c309243a28c60a837013c11487a4a8331b84365831d27354f461f591b91bc904660a58118a73b09dc9be53218de61bc456c4d038196035c681511d80864472973d2e70c6a25cc8e7823d18c14b9e36986cb24fa4b9c3a445d38baa174c12b4cfda64206640cd8cfca713014c02b82baa2fb1a548be903aa6c70cb469840738c7a18d435780ed00e5328636985930b2a1b2c6508748a6bf16542cc8239043d4b969728d62922324444a0534d823a4cce02883f325954c8669681ad1a014c2e04a943ca60f0b9c980c24f28314b9e2ca8599047a087a969cdb118264b4c5af4d2f9a5e35042dc8d34a5cb4c046af52cf8c6a528242bd38709e2215c3df8119295e3492959d2b31ad54afe95f83ff07fa37ea95fd3891c294aee2c98597276d4ace6af85b91aed37de6fb8e28a533196c3779513256949f62ca859928d9378e6f1859d1b0d37de6d385b91bed49de2ce8d88a44338a46f4859d1b1d48666b48d76a25b191c370912ca3c32eec57f837f16d521ee261887b284d474e20991b8a397092463051b9848e225a65cc5930b3232e28c6cd6104e235926d8cdb107060e045894dcb99ce372c2138dcea30b38446585167a41e244a152c2a50e6934ae6958cff0342351a8a7c6d30d961d2a6ccc6a7075d35f66be859d1b3144ee330852d0ed944e628a8568a2671394252512daa3a46226b4cd691ab944760c3817b12851c6638c9624a1ef149c64950cb85ca509c127819d06d942ce18193fca1171b84365831ca10714e491e4e61807a08b46c84e118a5614b463d4ccb8b32165c66545098a12167a6fec1531b2136d6172837f061133366c78db504e633e2665c5c5216d330e3488db4997308fc1014caf85ca1bcc12781e7120648841844cad8dbe1b2c653c40b094532863a584132399322608394a898ef104c30a4c67881e11a2630c411112d30fe31d86430d5530ae20791e098133efc85285812139301e8098fe104e639c25eac57f0afa425a4d2d36f0edd25fe27a87468c1f18343078090926f4264764843d211522f6761844321091bd684f908f087a3b3220dc9870dea01d403d841b134a22f4604899312fe25dc23484550a76427a20dcbd5133e1bd420d8527126e25fa20dcbd5133e1bd42728c0712fe14f4615841b12ed30ae8738976980f1bd403a807b0a5e25dc2318547259d2f5637a805900ae014c02a84e5180e25fc60489a5185611fc27187290e4610bc4cb86e90a5a46345ea838b2c4e264a615cc0712fe30244d284e512fa14b44bb950921cd302637a807500b201ec5d988bd085e264c4bb846908aa30244be854107a6420a604c72708fe2d5245ec07700f6472c280872708ee2d5220dc41b00b20154438886f055643148dc88ab117a11b44be89a50e4e138a603c4e512ee14ec2278bf38a52233463046f58dea25da466c2ab2386496435b8c588deb261c29b84e5180e1bd44cf88cd0d6e1ad427a844f12fa30242c1887310de213c86284b923060f4c5f94c098a5a261a37ad10f0de9301e37a89870a6e13944cb910f2532267a5f9c9a5176610ba37ac07b00ea118c37a470d8e1a432a4c5c67f2c791bd64c586f5133e1bbc466c9870a6e139494b46f59316261c03c807b17e626945d9842f180e1bd44c9861508aa174c85046f58dea2ecc21785370cd257dc34186a90ba219f427284f50a5e25f44bf846f1199301e272898713162ecc217807900f6265c30b870d1c22264c334868329912fce3bd898b0ad615a45f984f5132d2fce29b84e51a1659444c94bb38d0e1c94ae147bb8bf2571a3c9d25f17ca59645f546318f2618c43dd4b5580aa01642714b19937e26f401b47bb8f76152cb324ae18c621e4c3dd855d0abe30623ddc53714a2293c3dd4a458dae44e23c9c631181a157c5e3463195c20e5c522863102ea1e4a318c6310a92156c62b46318c62151460c46318a6e28145038630948b2914adc8bd695c32f1c2a48bf0948b156c5e34a4381fe4c1a30fc0592a05095e30f8c0904ae32245228a4315c21c6c94e4ae18c3e302412b8c89148a290c3ddc17504c118c60ba957c8c3f18c466680bf0a960e445f9861f04ae32246658531187e02fc23088ae8c3f237c12b8c890a5e18c4666875b163217743388cb915c2) (ReplayFast.packedGroup 6 0x32c66a829d19c227e467585b919ae014c6448c3c99af000c2c98595008a28742ce8cde987b03445a78cdb169e034448280cb19aa0a840ce8ce8969f032c9d08d0c944b000c1e08de30b7235f2508c71705ce2e724fcc5950b2e545a07cc41101f10f561d883d4920b34249d08d0290fb035c0e540039bd23544001485787de476a04bc3f323b5005608e87bf29c5000e6f48e03120a000c00a8e15045249f46cf40158006241443e8003002a08a442b89051bd24aec04b8a111b3a16044fc4a11a4fa24124fcc06b00ce08842c9859924fa34546709203144a080c17a82651421005642b800300d6019c11089051bd24aec04b85930b32520c6928015144a080c17a826513f233dc508d3b929c527e6482800310fb00542c9859926f649f46c948578006241418a8015a4fa480a001cde9169e126c0018c3d1bde005404b8de9257637ec06c8e152932348401d93cf1a3900560018de9169e4aec95f80970b2a384c42b8cef002a4404269849b1a724fcc68f4015920a0cdc42b8cd7000633bc6f492bb257e33946f780971bd22d3c95d8dfb01b2164c2cb83cb09360234a4c8d1f00e24fcc6c088390f5634e4a53801526ba12ac22794f290af025c6f48b4f2576000c6fd80d9120a4afc2c985970936526468f83cb080233946c08185294d000e6f492bb012e07149fa8002877b137c2b24003969e37a495d92bf187a21f42c98597079601ec24d8905077a025c0a980470b2a14d489690d11a3234dc0018a11130227e44ff837f0baa49f442b4d3799ca37f243ecde92576025c06c80d710fa52246d78d3585964e5268ec7db0396025a66bc03b007a00e468e8cd699cb49f46564c3d9a6a37a21decde90b2a450404b81531bd22d3c95d9483077a33dc70380d9257e37d402880390f4a1efc482849b0932349425585d32aa6056c079813a877b37d402880971bd22d3c95d8e0701b2520c0a992bf0936349401d83bc920b37a45a792bb257e025c2c98597120a34dc61e8ce51c2a381c67b948301b2126c69283cb007610046fa8051077b12643d285d30f7e0ef4a668d5899cb37a45a78d37187a025c48292bb257e164c2cb849b1aa637046df8ce51a2e160406c803b079610046de805109321e9425a87bf1a6253341de8d489aa72d3c6f4849b1a6e30f436986cb0e9a025c48292bb257e164c2cb8531079610046a98d871bf6348467780d9030a1eac07b8d549b0f149437085930d961cc405f85770b02347c6768ded030a529c6e7831d01ee0bfc5a48b35275219742568cc69aa737a42c985970d960f2c20092bb0da61d3404b80511bde37b42c08d529b0303dc3d54d378c8e164c31a85950b32088469b8235045e08a46c08d951f6e080a69bc2210b2a16646e28227043e369261ecc3d012e03446f48b4f25764afc69b849b21a2349269bcde9257634dc61e809701a200e448292bf1a6a54046de4d37987a1b4c365874d1bd22d3c69b8d530936348269bcc3d012e1b4c365874d120a37a495d92bf1a6a34dc6a9c731017d34de69b8dee987b025c4828de925764afc2ca8e132906354c68f8c3d1b8208d469b8def2202134c9f98d389a6f08d404b80d10072164c2cc8051279e1e943d987bf2aa60474a97800d05ea36249e080b0987b025c6f48b4f2576520c6a98d1f1c26034401c8905257e16046df8731046a30f428a8d371bda0144038885f09de12ac2b24d37812e37a42ca910109a64fcc69b4c3d812e37a495d80d10b2a529c61e80f700a21eaa6a9cde909362d3a115c233045608c46c683151b89347666f831519c9344e25a84ec969f37a42c98597286237a495d8b4e9a13035c0688ce299a7066466d4b4f812e51e431e8635169d32b6028804f1b35327e6f98df0969f246405f86a9193e38a2482c15302a2370243ec0d91a11174e70a94ad1be912de6ca93631b75026604c80a1032902ae2ca948b10fa174c2f08b4e812f025c6bc8de91aa237a47018d131a1a02ac25b487d8b2a5204a4540ab81be496c36980ab222215a225bc6350c7a1aa448c8e29096e51b21ebc63d0b2618d42ca861123721aba055c531216d025e6f480ab012e0f5a42ec65310f9025e6f480bb1a2632b42ca91412952217436f85930b2e1b2c6a884a302fe14c40c583cb011e15a448280970192033c67649058da618f41d0878c812f16642c986350c8e0a3c10185952282087c482843d1aa636746d78dcf19da025c112868e920b012c6758def1a3a366c6c38cd31b9a00e41fd814f060a09dc4824d518b26165c20583ca9a274aec6f44ca78a8e24e21ebc595228235ac21e83d6815737a42ca80ab194e45046b54ca79bd2164c2cb93b71bd2380c05d8cad1a26062c6534bc3986e2aa41c08bc29a2702ec69a8d1d19a6033c02580470b26165c67580930796329c03d808f081637bc0a7817f1286354489680f30a6a4ebc68987c304ca34463da80b099a7165461ed1411bd902ae6f480ab187932b60c48cac987b4aec7054c31828654ca07cc5930b2a03e2353c3f12a690f5e2c98597276e35b207cc6a7239902ae0558de9079a380c2c985950b32165c1e5808f01f20f5c61840f98b26165c6f483cd2a0602ac6b883cb011e126c68885350922380c6bb8d6f19a6033c02585950b3203e461e83d7843e4aca07cc14f00760fbc37792b52532233c11794c500e2)))) (q (q (ReplayFast.packedGroup 6 0x1a6692688c9218a09344d985a18a8e262a270c5470cfe516a152c6e9060a0c0c152446580fe010c02380831341093612689df14b6119437e80810106138430d8a4f1a06168417a8a5b00fe010c022808112e20d7419e8fcf1dd60c1481045a18102277c04184e108ca1bf430d8941049a296c51686eb149e195c681807d008224444608cfb1126168450b846b0ce21164737891304e61a624a0c24d13be272c52d4465849a010c023846512821c1c5318d8513e9298e232824d09c2293c4ef8a5b14c61ba46818c59119e21fc48889cb8e2225c2488c9410e0e010c02387330e6a139419b84a50dc62442232c24d09c2293c4ef8a5b14c61ba4681846513ea3164467887f1395340e03f807d008a011c04080830ba21784a9e91e2939709344ef8d0314b5119612684e1149e277c52d8a630dd2011402384652cba233c43f89cb2a7a1744681d6cf12e1272e52d8a630dd2293c232965d11a2224c32b8a2d2bba272a670c4592141119623c8a4f14b601f40218041008e02040418525094e1c0c516861b139611942f0845120ee282e2168e6e89c3093427087070dfe25045318ce1141614ac4fa49a18942508425344e1849a268453189df073701fc02180470106138423b839a89c3010c02384e0934309345f98a2d141627d42958ce11282459c4ef8a5b0dd625c4979913f1341338612689df14b62fcc51686eb22ce25c4171833d2b6d2fce02280470e062d3e33385b4941709342888a0b14c5144623c8043008e1bfc2884a0b849a285c4ef8a0b089e272a505ca5b142e493446987a1142e14b45a7876b8086011c2c184e50ed5277e02180470df2361412689f5142e011c02194b313be149c92f886911a648544a08b8512264bfc8698a62932b16348f4488584ea3f1a3ced20f14411dae29884a08a2314bc25344e18a6a129a1cdc5010a6a1282131c6510cb61954aea8a20849b09346709110849b010c020801d0036011c29888850f3a09340c781790736576c91b86cf0dc6129413184e5237614dc1cd92370dae576c2928b8524021dac38d86e92c8a24741c188f084c724945c2838311f109363ce88850a6226541cd95db246e1b5c270853704c6278449291152362198428886ed0499098e29888850f3a26541cd92370dae010c02386e30d9e129427282630ed7138429b9115240227b412b845917e5098e2928531110a1e744ca839b246e1b5c27085370086011c37186cf094a139403f801d0272576c03e801b01021cac374835d0ed64804469871b018a1e84b22858519ae098a4cac0430082007400d960891db06740cd8eac8f3b14c429a89f10832284c29f8399110a14940218041003a006c0c7816902f2143c12e92370f3a46ec8da86cf0dc61c6c437845923c9221629a85310a4a05fc5c291b111da266c48789f1142605ac127853f0832143c4358861110a0df449e87072bde25ac17091f4910b22144b548ed8a4a14c429a9115170a05fc8d889950dd223b44c188f9227e254a476c53111da14dc2a2853f262e1c9c4e748ed8a4a14c429a9115170a05fc8d88995249a234c3d088c9220646d40e285871a06342450592f5070223b2684c44f12e9340e22789aa941743e43179614932b26545058a55121627b40b5824f0cc60e0429f91131f2a49ca67bc1b5035a3c5a675ce97036239fa674c6e3094d3386021804719b71b1c36a84a6905f1b8c252450d82d620bc2864cd992b21bf44b54cd7928a270419e891c99ab25ac49e833d14a9334e33193009913322447a45598ab2269c2a189ae8ab3151c2ac89d08aa7154c4f085471355154e29e8553135d332e8f1855913653226489854311f130f64e7855913552e1616595a0969f2d3c2af854b135d2d3e4e58549142d2b362ab855113bd1bf637e91c0944b0e44172837f2cf519c61298671292920de02b80530c9a190415d47cd8aae157c4d644af880212ba2e9c039009651f225bd407274e52f21dec69107fa49b2094c5e10cee196c38591d111be421c585806799f6510a032c7310251004e0098065120a061c6bc40658026000c1e086df0d9601940c284a680cb004c48286df0dc204440328067077a004a258c00307821b2c36f84a6877b1b7c0c5800307821b2c253421380060f0436f86cb0949019e67e8d4680cb01042cc85972631004e482800307821b7c3658cf901a6322400996771ac1004e67c80c9120a0ef4009935f074634b46808d5f065a0a846b34013877a33e4064890500260a741d18d0080270ef461e80f919122d3c566890500ca01a4033800309620e8c6b78d5f256635ac1d884b507b21f3441b8013042512c61de8905074634b21decc3d01f232245a78acd19f2032448280c70da61654365874d26be12dc2e983bd1a7235046988d2f0961174e36986cb0e9a332c6b143bda6be1b4c07c86cb0e9a2d3c56683bd1b8e164c2ca8ba7175e2e1451285d2999716546b78d77256612c63988bae877b50649af86d301f21b2c3a68b4f159a16546e38baf170a4e1c25a84b1077a341225bd35f25ca12dc6a1832b1b4d12de9af83a1096d2d3e36986df169e137a61ecc3d19f1322667c80d51c1651c44828d78987b03547054b4f880651ea1dec05300861b4c36f818908c6332c20783bc920b03440658b4f291233544828cd92a76334a482c0d1169e2414a4480f919ee) (ReplayFast.packedGroup 6 0x28a4a9e85af0b6a17442fa8a490c6618ec328866f222e0f9433b890f0082266c1ca82b3057a0afa020c677207e593c46f889300821a5200fc01b0df2108400f83090846093433b801b0df2011c02194b30ef60114a9e85b50bea19bc47a839b11ee11e44858c8911f2238422c87a123c90c2600d8045008e19a42d785b50cde241a00fc421003e19c446d824d061219fc023801b008652cc022890b136617d4a9e4309849a1c5c023801b008652cc3bd807f00fa0204041877d0f3a093438b9171071e1df4023801b008652cc2d78ae1061119c600d824d008e43ac8e18ef521de24442d78670803f198c03f801d008e006c02194b3027610841268021008a020c33b801f123a0e04338953d0bea17441f28041057f23c434a4041808601040228047057e0b0413882751c9e38e471a8e51124b0fb4491c04d1861247612686770cc6006c37c807f00fa011402380810106593c338953d0bea16d42e891170c6618ec48e86930d2a0af4159839508b2260a48ec0470036010ca5988f1913e4314485401f849a19dc33182650e2e011c00d804329661dec03f807d008a020404182f521de0e0c37888d128b659e4aa788930716007c478953d0f3923c612686770ba21a5415e88f0803f006c00f80470c760974905898891e3006c126877b00fe01f400f80470102020c478920b0f3923c600d824d0ef601fc03e801f0102020c31982b3043e17d43cecccb13a91dae39085598bf21d1a210c79d00360934021804729661be4210894912a6150c2ac84a1094e13942368479129a1dac4b193450d311dae12689490a861c5400d86850ed61eec4ae90b911ba213c25c83d312891dae010808307c115662108525256a14d44b54421808e006c02194b3049a15644e884210a4a4ad4509851113c210644b286770cf6281447e8a008843011c00d8043296615644e8824d0e2e1be425084a709ca11b423c83090842213446d84b912161df41e686890f7619dc50244218556011c021801b0df2129c23c89e1049a52cc184846d008210642104559849a1c5c00d86f90eae156446d876b21a6006c37c8043008e36b4023801b008652cc4ed82ab24bd1dae2c68043008e1bbc95a85250a52129c23686e308f222b4af782e31245156612680470036010ca59855912161a2412687170036011c02194b30042020c85a877d23a219fc3b590d311e224464c88a4925e643bc49a48fd8bf25a523cec24d0f3a1c5c00d86f9008e010ca5988c9218a242c47e89110cee1df46c283089223093446490c513b2460c4de490b849a156412687170efa42e433f89b891fb011c04180210036010ca59868511e30f843dd479d8036011c02194b31192431412689492306251234cd65912a519c649492f3131119a63ce88fc88cb1c5c82542b7856e452c1584423970a23f2210cc730a250e6e20c852b12c90c263bd8acd1879006e1cd801a84df0cf4171830884970134934401b84de108c12585e10842093403e808308c6006c33488f10d32483c338401b8846108400d824d0e0e1194292890b249a232486285a1128a4bcc05289749217010c02389f1138e11e42a39133122123c6126807f008a02043348699121e271c0f3844f06ba33547e646998bc2093492688d1119e232467d87fb218a16843b5838306d6251466b82e3138519a648e893d0cbb493c2d0424b8842006c12684230e1609bc2cd865d049616844d588f10a22271c29689710ea61c1c0f3891c8cbb01f40408083241e186c2358041008e39ec84084272141154e0f3875284971bac46e824b10fe45442a988f7139e11dc4854553849611e4288890b121d108600d89e104de108c2888a1308f209344d784210bc228144a9920f014a23e44c1855311b6470c95a90ef0a4a4c144924553849a1c2cb0b4421849a1444509870b2c2e092e3758043008e237446d887f23861ccc95a84e50a4a128200dc26f0cba108c375824d0e1616343ab801b0042140c20c8699128213942a98421135e342c33f898b22b2281446f88dd14261a14334889b10fe1d7412587330c9e17542ca8a00928309344d78043008e128429284190cfe45644b28a131342274234cc4190846093429e85270d32250427284e7134e19fc227898b11be236c470884705561e84223850f03360e224d3c043008e271c4d389a18dfe20524a0c24d084614f434c852712220e6c4e34911a1ce42fc4c5490b91be237467d887f0dd6010c02384c30e66139425287070dfe24f2338c67114911dae4de920f11e11a66126853d22ea4564126853d26922512211c0bf0846113c4e04423849a09bc05f839b14aa108c4f686990a8e270234cc52d256a234c3d0876a884745644e0426f922209343ab807d008201140238083084602fc51187030b6a2fcc328866f04ae11ac137890a88472444126807d008201140238083084627ec37e87030b6a2fcc50984650cde281423586e90a4a23e433b917f057a301c22889ae88470934488807d008a011c04186990dfa1c0c2da8bf30ca219bc235875700820114023894112e22924137c67708b239c47f090791c121a4c211826f2af525c63858043008e1ba492688cf119221fc8da873322a21394252846d08f211dcb4f89ce9283243c483924d0cee244e22c944a9223174402380452a7a27ec51186998d3228a41cdc6ff0735)) (q (ReplayFast.packedGroup 6 0x26462138e40931339941398fd8930f1d7cafc498380364ac4371924321c605a41c592f892ff163437982e3115925d636f86d50db61b34a3749718036103c8b0496ba44e06e40d38f18803300ec00c45cd80a2173200ec66300391a9e02886a692c70dfc506495d8e2a2e724acc6e31489254e01e96a890f31bac43c494d8a7a5aaa4a4c6f12b6d228637788a08d2b114434a46698a4e19a24a2c37d195d24f62a892ec8c8b1bac322493582865002494c0f7293d0f561f683d48ee30e643b847eb87321faa47dc707282d236623b895291431d5446c485d8e2a4a5242bc7072ae9210e37992128c8b1c2cab440a98c8a02a2359c53d0d651fae12991ea8bbb006c20982471481173606c8856837f17347d18fc1037e3a622e6c5cd20e2069c76645cd835606a4759442ba38643ac172940d0c460d9a1d6cf571d9606847df42e982d64d0487c42178e52570a0e9c47709ea228a021c04303a6085c6318a66842f010c50c82e91399074e02189cd1432074c1748a6683a7010c52f89cd143224d403a802300f201ec0e98a5108aa19e42ee933d0172494c517861b0bc2282c42e41d3aca224d2021c5cd075a151c33f80430eae24d402c80570052014c03d844f082e0f2c2ee88a111d23b0475c8e9d1a0e3ad442188470ad610ac1d883ed219e237c25581d3261a42e41ec87eb042d228622780551ea2113c2ee852d0a8e19fc0d081b92366237c47088470f4204c42c484e5096a228447d8e71085a41e247dc075004624a2450c94513b9177602985dc875b010c2e6893500ea008c014807b136a152c45088df11c233ec3d083ad13920f2c47d8929a67a02e247dc9b5004e01e447d84790dfe129c99e812b040623cc49081e706d610b42128e5291f700940118027005223ec22c9651163123ee02980551e9a3afc0d085868cdb392c7d984271f4d0eb69b888a0808717341d680430cda248437892871143152c9a489468cdb17341d682e980a614b43364043875a19842e6852d05d224d402980430cdb113c2eec5dd1d7d010e2a58977072219b40b490bd0c9a2284479838100861db2450c1ff114204ac18c83a3032119b689a965511e5177602c909d087a4232174c2e90b9a0eb42c9893500aa14b433085dd0a9619b42b589a91eaa04cc4a3466d8e0e56cc4a387090e460e4c99286e9138917761d685cd0a5a24d42a389290ad611fc98243ad926a0eb4ae985cd075a19b44e48547126a01644cf896f014a29644468a3b0bba11fc4a945dd9392016402a856b13ba04cc1e98f46875b23ec2ee8a590dee173449e8593126a009c03c8949149a180c1d686b105b608024a4c5470ec20094013805300aa115484f8f511d8615ac0dc847f0e46419c372839505e523ee47d893d8bba272247dc5cd0b42237443f91ed0a8e1c2c395893500ee016402a807911f624fc376893d08fe252426f872912de0d7451d8393067a5b3c1718737065e16e4813857b2051252637684e50e6e0cf44b7493d8e5601dc02c805300f615ac4ee850109ce3b1247dd2531269173649a89b1127a15ac23f894913fa254c05f870b2c2e236c8e189590b9a177450a466d8cda4f2a2e6c4e50e16585c46e887f11be11fc33f805900ae1ba44a687370ba21734501858f12ba249c982849d130e58ec47d495d867a255a4acc47f12a602fc02c805509be1b5c4ab80a5130e5054af992a7124e285487788fa92a7016402a84f50e46137a4a4c55f005201ec2cd83cb128a139427a80bf0dd6342c5038949129b1c2ca2096169293016402b85d10baa5a1c501494588fe016402a92a30d8e137a4a0ce3d08523cfa49ec55f00b2014c37a4937834e068c74249358ad224d450c89f7139a14ec2938928926b15a402c80530f9a24d437a90ab0a4e26b249ac7cd0ad2016402986f5136124a602c8053126d247692f92390c2524468ab9658896f074425b431f8e0e0c7a487c4c925d1242e0ad8139027a1354a02490784ea50ea47ec01b221923e600d94f091ef0ec41f683c291eb00e4064879891e311dc3918d4491131d8c174945e8b7702240438618888b1c3c33c83d30bb216ec444844491471be425147bb807600e4719479d8ca61c3c27388a28dfb19e4449884708a22eda34cc5d12b3d1a5620b8679088919c639186f912fd19a622c925f0a7246d443796ac86db0b2c99a82b1229245b213dc37d049e0b940f386f30cbe234446788c919f61fbc3fd910306d609ecad18db5061e0db41fc8231029a3602288c2e3067a098a18dc70706350c8638382ed0641108e22c964c8843006c04891dd048e1d221f2c01b01de44248ee8748875b199c30180c0863b006c02a83ac83b71c1c1ce8319063a08fc0ed820286131bc4b2e42bfa84e079c88190c684c71bcc998424d9f92397413b900a810714b470040818d021eea03fc381229901f61718994808f455cb2e40458cee0e4c95b40439192010688190c50a964e4a010c8df11261c1200fc6770d2900761c78381260d006e00d807f00fa010c023808101061084a59801f003a1bf428889d513ca27ec20c86fd0036093429389650cee19ec51088fd1439007e00d86f9008e010ca59824d008a256466c89492a7a16bc2e8896304c619dc34c88df11261a4c22c8952803b01fc00e80470036010ca59813b0df21084126807d004201140408083003e) (q (ReplayFast.packedGroup 6 0x23bc246847708da0bdc17c87170e2a22c45bd42f98de2149435982f90a86011c92588cf119243143be862523ce0b8c5c885af1719011e023965885f31bc43598c4d249616bc4648c4f218a47446538c1485ef1564378890108ee11b42988525256a232486282f72cb20be43598a1a85f324042ac8525256a232486282f72cb246d423b846d0a621c5cb4f8b7a85ef15642928901256a23248da861d0a6214d4477848908ee123c36a846d0d9a0bdc38b87130e2a0be43a385f917010be6b4f8c4e85ef149495a88c9218a166c37886b311420b8c4888a1b0a8642e43be8673171e1724191856705f20bdc17d8ef085f33b8417c8fd69223149445092b511a233ec467865b0de217443a9891105f63bca480c61d0ab2189c298848d08ee11b448080be92234a0c4ca49018a4a24044888b2d23e20e6c3778677167616bc59e49118de247c49249657119124066259159182d1876313848f0dc6187456e80be8c3b1564313848f0dc62b7430e48b18a7a48ea30ec48d08ee123c371846d0a62149430e82570cee2174add88b10dde240496481f7122231444f78ac10a86269c49d838117ce05c44e049118a62187412b852508da11dc42e88be920322fc63f48b18d6659744888c5090bb1ad438a8c510c4314f491d86208c3b123423b86e308da14c4292861d18a22e4c38a885d18fe228417392ad17cd217623b8c510d9a587c2e885f3190a2404611461d8daa11b4366853d247618848ba86ef21721df4339861d1306217485a842f10962fea42ecba710962eba30ed5c314691566298853508ee1b34236862710ba18742ac48ab85ca265230ec5430a7a314a2acc5310a6a1b3423686d508ee1224313885d0ab222ac92c886911c2187445891a92cb22e1a458c393176922ae6298c8f19161c5432b845923a2237c46e889323da1c142e8874d066e0d4c59b8b9502660e4c9ad45598a6214d4366846d08ee23bc313885d0ab221a4b4f8c53191e22ac46d85350a6212342d78c8108ee314c38a846d172a25fc59b84890daa1bea2acc48908ee1b54366853511c21564455c715254a22aa2acc8e1217231b42ac8c64915742e424486d50d9a14d429888ab191e156464348ab8e2a1e041c590b90dc611b436685350a4a22ac432884f116212e491b95e7085d22c68c18c4490bb149405f8c5b18f21c54458841914322194434884f11c2259485c8677194612e4654484b8be6587a313c5310a6a212c236847712c222c4292862711ba236c470884f05561e8450c84e721ce2172458c5430a9e31e242eca1909ce1614612885d116128669168c788c4f460c61691830a4a309438585430efa189c3c084e72552142c43788650b0a213c0d184ba92c31c2c6298c5b2d3e21a44708bc51835212e298847714322874292884b0dd256aa425c6e90e1611b429289610a86212c3be88c9270925868c18531183d212e42586e90e16139c2a184bb255625843c04a1d9896493446490c514374c0c5bd4a198a4a11b495c4a17ad6e128a00cc4f5017d002607b90b2800f002c0048007000a00649d94a1381ea527a506c03901a6476a505c04d263e0fc49334a0582920fc4689442b86fe10aa500c05703ae147a4ffc2352b01030633780c0877b08cc1de49f78e2e1c8c27a889508ee19c419b85d1066204b486147838a7a23843c0853d11c21e0c33f87170a7a238460289ff13ee2dca4ffc8e111a614f4294935693f7100ca8f49f791c214f43c189f711c214f433f88a516ed27deb18861d8a6a149429e88e111a627dc8d987810f061ad430e876716ed27de29e88e1114912e639080810bf20f343a384e50971148633d852093d3027c05c49b78cb627ea4adcfe91fbe16e47e2492f8e3e1d2a480c8c522b6460a473c55d026646843bcc55d221510d63a283ae861b0c348698a36861b0c344808663136e00e401e89ff11a223243f790c511ce27a43bc827d086a093c35a86f1085e2f1449795db14791de6186890107020e0c21792f3125d10d647389e913fe23443f7830d1202198c4db8039007a09f4127842f086a256caed8779147910d64ff803d119e1fec01d8435125d239e4ff88d10fde0c34480866311ce00e401e853113ee09f412789cb085d27fe18689010cc628044f489f70eda14b44ff4a01861a24043318a01085e0e04295876c94030c3448090ef125e256c98a86e9218228ca4adc52913fd10d618782e312b50c364ff89b7007200f401f830d085e105c330852d086a4a6441e8a1b11a25954a06892e861b0b2c01e803b25e60e5491b91b1125e0db4170950f0de20e9419b830d0ff6233c92549fd807200fcacc49fb8dde168a4fbc8e7070210bc4fac531139527c60698225232250ea4f6d49b060a1f8c3e1893493cb089419582ff27f9006e00d8c2a93c3006c896460f8036183a380c01b0e01187e00d861e93bf006cabe49db80364e92130c01b04c1121e00d848687bf006c1ef49d98036562228fc01b0a3d275600d91f893a3006ca9149cf803647724e5c01b2539171600d85c4938f006c88449c38036519a4e0c01b248526f600d93828903006c24049b9803648aa499c01b126526ce00d8a3e9287006c4a142d580360b524d7c01b148126ae00d917886f3006c1bc49a78036468a4d0c01b2251267e00d912a9337006c8914037803600da048c01b0121) (ReplayFast.packedGroup 6 0x4ea251bc6892b1928ce1b9833d04ad28be0cd8cf683bf077c10f4a2d9f4a10b47244a2985ca0b9c57f4a23a1da466a510c7170e261c545c04a1d8b023dda4cac2e51329286e0708090943318cc2e749f59f2640bc2c0902c93df16aca1949df878250c4001921a93831744a15499585c62d8a4c1d0ed180925961e6888c847b015c11e809092c343fc60242bf85ca0df415f492d849e59ca2a7c54f0a7a150c58f454f965a153c59048c796862ce429c8b2a910b231c442827104ee396a442c8851ca924469f3909e920318ec31982b511ff0e7415d485d8722217245fc26324220daa458c39314f9228613b859d8b3a099a43bc7232c6921ae211935317e1218e7b48f770d223e0242ecba1071a2fda428c5790aee425a425c63b0c664e22411c717065d1f362a4854518391e162a58a5c8e731f349ef405d9a7e0172233c67f0f0a4d2c290871717010176233805d18f518765b582e316250a9e15389310c9d143e20c85270a1d14be1c583aa84cf2b1c1338abd0e722a6c47f89f4871323843d0838884cf149c133838b0c3a2b6c869852f15b11dd63c188692d3d1dce378837f17f11ce6133838b0c3a2b6c563873915aa19dc38088db23862a2438b80a515ae434c56c909314ea04ac37c835315ba0c6436b82eb0d7e1d3427284f51566239c35b924a8e73187456d8739158e099c1c5877511b6516456c842b14ea0d4c3b947758c3a2b6c9818a888ee71c1c095932d06321b5c17586bf0e911ce656b80a515111c062a58c048dff3f4c80f83031ddd1ace1c8854b02d621da334c41d083e00da313c2eb0405099e13390d315b1099e133852d158d099e54482671536187456d838f20de434c56c8ac70c3a2b6c2978531157914be29e935884cf2b1c1338ad90a5a099c56c861d15b62a2438b88ff0a5e2af431389df25fa14dc53a932124962324862877d0cfe2aa2297c26715b22a2498d861d15b614f438b930925e629d2133c2670df2187456d8a890e2e51648728ad50eea18ec292852f234a2af40b4853d08324cac8e846279512187456d83930a9641bc28a907084cf2a2430e8adb15ae029454d8ac70c4e2af4293853d04ce2b6437f877321ca2b5431d84192c6e469446d81692d65099e544861d15b6149c29e87170dd2436c13381690c3a2b6c05291b11535189e5638a890c3a2b6c56b83932606236c8e18aa9249a113c56c90672ca21182310d1ab1e7907ae0e8822303d64e9c9df461da48a1884559861d24ae2aa41e98a8902662b1c38e853709ce12f442888470c2518961188d908c434944569461da22a2b5a2e4c41d0e0115662c388630ed914d60bf8f8e891f1b9424f848d8782000a244c203069e48a21cdc33d0e221cda183d59111bd0bee47e889485f344dc4259118808f0c1c24482fb008e11dc298839b18f62fdc17c8b430de20dfc69f926a85f3011c2448bf717420b9c2988c7b05f60be429a88ef091a11dc24786e308da2b7405f86e91a7e48bc93588650702479c568858d259232721cdc30709120bec023853107361bc42ac908317d51566298804705f60c1c1cd86f10cc20be4236852505ca0dfc496876f119246d492f838d172d0e6e183866109120bec17c80470a62123424786e30a4a0e6c30e855915ba172464845598cc2122417d82f9008e123424786df0daa1b6c23686cd0a62149459c8aff16262d6429c925f05ce116443391b50ab22284663889310de36c45a680ad0b0e19bc0e290f5031e174405386730d2518763108add0b5e2ce457f8b13169a0b9c30e46218cc232445ae85c99822497c43488d30b9118762c686ef2c49172695a876d197e0e049978ae88737493437484e7119e232443f91b50e6e497c19b932d16710c1e17d82f9008e123424786d50dc61b3429a8531192632c492f8865109e21fc1838b5f15ba334496b92d50cd2139c19b83cd199e0e6c39c4307808e14d417c82fb196214c4649925f0912304c435886108ee123c2928bbb1962324c29c846d0ace25d4411838d02d604cc97583071da51566330942d24bd12e609985451eb1122637192ac8737174492a961f19810bee02385310a6a11dc2368c5518ba31c417d8b2b0de2326429f925885f711dc023853118aa14d46388c5d091e11b417d88c9236a34fc92c42fb88ee1b8c9268add18dd0be602384770a6a14c417c8c5518ba31c491d82f908ee011c298951485f31c74023853517761ad402384770a620be463d8d3f24790be602385310e3a2e5c29c923a85ef1b8c56e404788ee14c42ac861d12020bdc023871511622c7a023c2f70ab2240430e86270912123423b86d508da1b34298852505f20bec58f854307362cbc37792b5008e233c4648b33109e431485c84b916610e6e33085af1666596422c88df1126437c382432394e20e0458242fb8a4a14c4366846d08ee123431385590c3a240417b82f90d661bbc45f82fb164a16bc59142fb88da14942ac89010a7a1acc37785310d9a11dc24686270c3a0bdc17c86e3073622fc8ba88cd0cf61e04426838b05f62d1c25c8b4485f716bc91b8b0d216a2be217ccb27166a18841cd88bf0dde19ec12b8b4910962d4217bc5591202189c298853511de11dc371846d0a4a1bc417b885d0c4231442a1866124964c9446788c9071643143be862523ce0b9491b8be685ef156448085310a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29248ff4c17a9fe42825f5c2f5025653fc7838119057a218c07b811b0f8e217c00380e5031600140b192e109421b8cadd824108022fac85090ad215242447ad857b029e0fec6894beb800e062c2f1d2e108ee11f4a2b440180b210040484119800a001c0b194ff025605fc0be81190d2208cc77e8e71209a034c13a91ad1ea2248c55e83eb07e6178c049908527623b0c02c8fe101be090404841199cf6428421490ac800f04ac0038119031d2d460cc8f50823353fc89082bd000e218c095800502321a4477e8e0d1c1608cc06b870716a2067c7a8890b213d046689082bd10c638a43838199033e38ac7ad890b215d001ea7f9121023204ac5f58c170d2204ac77e814b1ce208cc06b82f5032e4134248827520f2001c1fc8a44982f0bd460b4beba9fe448408c812b0e0e0bd40c28c1b183a1a4477e909d17d615cc842909f080a13141dd4c1da14215fc8564c1ba242306c348887d1df9306e890887d1e0d30560ef8c07a23256ea08cd4ff02560bd408c8c072242305c34882331dfa425c1ff8c14982f44847838ce110f930560a5811d0f8600ec06b892323b63cc471f8275000d301e002811917e704ac5c9d107031d12363838123091a501208cd4ff000a0af4095870705ea2e4c89088630232301c5f9411981ae1a441198efd212e00ec0a5811907fe1efc6c0941b00be47fc0ce82a920cd301e8908f071c5221f40cf89111c56242a5f9c1991eb52e4ea7f812b05ea061497084a108ee4a6c5c9869122423bf48428beb807608cc06b814b26992e4ea7f812b05ea3c1c890887d172615fc2c090a29727426c2be90948b3b015c5c9427384e616725e2c0f502692ede1f9892287774a6c1f083bb094d2ebe7ad81a11d9d2e7613a809315792e4e4e8803703ae56ea5c0ced5034239f20f1c1e3016a269a5b9c0ed18ce2d5609580ed2cb61282597c0ed02c6319c09592e109421b8c23d84092b760f2c120849d0da3535ca924005800a1b4434894ff2059025e028809690fb052c08e913d10f90f0e371932c802b052c00a400b8d220af4738904d120e218a002c6d104661a4415e812b0e0e0bd4346932d0dc62e4c3ae80050016031c1d789e70b8e2d54597400b85ea053408e87c510260d342f587310bc21f0c41887bf00760a4c8ed941b00160f0c1d789e70b8e3c8c2488f1e800b1b4417a823317261d7499686e30d220af409587070d1a285c00280c708d20ebc4f385c7165f3d441958ffc800b1b445c08b93265a1b8c0958707094e0bd4119814d023a1f14409834d0bd61f0c3da87bf00761a44346829323b6506c0288005165e2dcc93a89e70b8e38ec78e827501612cbe9968b2f13ce171c7904b2f965e3eb25c9c6d10d220af4346932d0dc604ac38383af1dfa2e3e0e78b5588d6596c5aa4b8587fe524a149c11d12461f142f5829297030714b424b7382561c1c0cb9275094d2db69ee927516ab103c2524b2f80b22cba5a8c2bd0d1a248c1f593dd10c6066489046d18da25a12597c12b032e2cbc0c84b4989a604fa597c6e302561c1c0c2809b094e0ed44e846d18b8e1b4258fc12b0e0e062c50b94f925c1171e02b812b039e0734996831922321b5c3719149046e171c048861f08024bda368d0370da20af458f82f5165e1d741959002965f04ac78349e782b2231e47d81388ebb05349fd811c8da3073447d81391eb51b2633786f721e9153e2a788c689c7057428042d5965e279c6ef82d509c6041c5b981388c7f073c048457196da308a16acb4916a206242b88b730c7e2d245a8818b0ae22dcc36d86d116aa1d7c36e87630eba4b5c5c280eb05aa0244969823f0472152c7f38cf51b86355c6918da304ee12da31fc64b0c7e0e8c5c745718db61b442b884012bc915c63648a5a89c72d245a885710da21b6c27184dd16e606240c58b81170a192c202863f171f073c1cf89a105652e163258637051e1d7c36e87630eba4b5c969854b1c4d2e0636886db09c613742028b7316aa26e25bdc32928d115c65a48b7b1bb215c46ea4b7b82fe376469981b11a992d465a88e2096ef14a45b44b738db61b440ac816509b92d462b88e26969338142a58e050ec21d7c598c53f184d2cbe7068d7b0af2389a592c2832b2d2c8e027804b1d1d2c7e58f8b23046608947f84b23963e3fac1149004963f089c11a82311fd92be67f98225200d2b8611482351f092b6e7c382271f212b6617f83051f952b5e3278519014d2b569ec88f695a7054473048e7845a53f2412d5bd06c21f1441283848e2b1c54473493d89ce24f2566c72909bd0d061a0833102921cda517cac7145e06640cf8e84958f2b1c5178cea958f3a2478481bb1ebd2af68d780b0956705343d54aa9831230e24c4c989155239dc2128e6a9553109c214907c931341e4738842d213910fe37a843f08763aea126c24d1cae262254dce7d1dae06b476a4a898782435a3bbc381049e198c3bb836685d314fc293841905d128460b58a1094eb058c07688f894cf094c531c5930cde193a03fc24f00fd297e88190c505ce0e3c7fb4a5d849e0e04a1f4a5b88ee13cc252401b80a6006a52ac40927c107660ec8200949f1b3c371849e9493057411d861f043e452ca9f85c6948b00eca434a418b5654849e14a3f81be55fc1f040178fce20d400b429f853e10342d5913729aa09fa51ec4b501ea) (ReplayFast.packedGroup 6 0x11e408cc9750166159c08c46d180220734072811502fa027c30a83a310c60e7c97e80050122106c1d1900b06c2446a30ac12b0e0e4cb43718a170bd7535c05c411582561c1c0478115069e1b8c18c84a703fa551a28dc51b0bd603540678e2c8bd739240648e928a37034406c80cb1c5d004628d8010802f0fcc00b45e39ec23a640d68f188a37021c0958932802304ac0088196891706840d28ea285ef3b0c0d08f5083ef441c16a410b857224ca044c05301ba0242008d3950112001424582d50256064404d8089013e07dc245835106a60bd4073839d0c3e042c00882f70a3516d60658ec28a373c6474c81b91f450bde4b5906f0afe419a008c05f017e146c01d82f71e323a647e18fb91f5e050c2f585ed0bb210f406780108a372e0476e410b821625c226bcf8b27163a82262c5d92c21122e09583e3a96e064217bc14b023a1efc3ec81cb12d6036483341f782561c1c18c932d0dc60bac2538203078e20944994115869e4cb2005c4090015030e7488f0f03763e32044d2e10dc604ac2508197032256ec04d810b01860224499410b82560452061c47b134e07dc1e5409f82561c1c346809f03a6030c0858197032a0bdc3a2841309fe56bc26b8319265a23ec12186e3094e18540e794d7012205e45d994250a350bde09582f725c1042e0958707016e042c3a2841309fe135c18c932d04861b8c04884a7005250c2085c12b25c21284371847b278656ea061c0c3013d03c63779566818704ac383835315ba0c6437182eb094e16ac35f409f8d1a030c085809f2792059c96489db091601d407843c388261402061c3c30d1a0d4408584132842042c9e993c906a209240958707094e4eec06181cf01e1030e09595bb13b2030a1e1c68d013d0efe32a86e922f90b567528f8f03423ca208ccf691e5206c480d409f82561c1c99683190dc62c7a002c3c306a60012005c0e90da1001e20683b5095e17d41f14005800a0f0c00384770016104c0b385008017001c23c84770daa0f0c0058047013e02ce1cf878e813f001c005804702561a3400280b30c221b8cadd85a7078645a403d81f7134e1a2c04f40b38166001a04fc6df0db6027cb0540b3808e4abc23c84770ac9002e002868d0215001e00283c304921c1c34680b302c6002c36b8311039e266c078800727924f4c248899f143216d2003c3c300160c4415e80b30d1a00140b18249039e03c40c582890e0e04ac5c7853113360bb409c86d725ee137c20693f12302001c02e8567049a1bd447940f1849204ac38392e1094e285c9e493d3078e4eac8c080070085002e05983c3000a04ac383868d0016062c5c795bb2776129420993d327ae253ca2f40c382561c1c2538197078e030a005c68d02560014383800b094d030e36b80c300ea0462061c40d2302535cae1916d017102ce00283c30492434c15e812b0e0e1a342f184e508264f249e981670d12292429285310922140496487291112085c04882d505da0bac18885b50756444431c838b077e02cc061818f049a2404078816929ea11344ac8537098a160c4b0887115d6233456244c595762a1c5688a990832491a1dfc2eb05da27441ef83be85ab059c20985010d1a4f242cd93d305ea517c6f58d291af6052c08e87c3106221f447b8df9098a118416a4a49800a0f0c12485e30826225c34693c902561c1c25385a51492307c0cb45e3800a0f0c124812b0d1a4bdc701840d21ba558c34485a518461b742f18c1f2c15308e97b8a49800a1a349dd95c887870f0c524482580ea27422f1c5e30c22209486e45e38d12178a60fc6d70dba186c30c83c70d12305c04f89d0983b051c76a4beb80ba306a524cbeb112a4cb4524868d000a04ac18c82430dae104c15e8707075e445431f8c170c2a16ac25385310316159c02e8b8f183741fc84f84271cf1305e34495c297d704ac18c868d000a090c52484130c324cb436b82bd0d12570c31f4b519eee2d447dc463f875e059431f4b1fa776129a524c70714921d2c36b932c94930f0c346800502564bdc9dd8318904b01e41e389d08bc71b5c20695c313a20ed41e3928b0b9d0b0e0a693f906990b0699482c2823302cc4e8411580ea24ca085c12b25c21284371800ba77656ea003c61917660242002c2bd02560bd4a7f811910c6001400386911dfa03dc08d87c30f6a002a003c2f51cf63c1c07b811b0f861ed44839058800b53fc08c82bd10c60014003816302560bd40c580e517d61a441198efd209a00ec07b811b0f861f8c0858f51028604542f182410c3e421416080968bc7413477e87072b7630747f0411597d61a4409594ff1dfa042c7a88143009a00ec003904d0466046415e8863000a0bd484b83ff022a0b061608825073e419a085c2f517d61a4409594ff1dfa046415e886301ee046c3e187e3000e062c072800500aa178c524824102162c7a524d04d1dfa56ec1908a491fc12fae00380e5031653fc08c82bd10c600140b1812b05ea3c1c07b811b0f861f8c5f58c172142036c8568f5b183e090430f909107de10944919081044a102c60d4c1fa0b23c1c38395bb1fd2307637182712936285c60dc9a123fd305e5f582f5025653fc7838119057a218c07b811b0f861f8c00380e50316001402a8c17215a306c12094f9081610948404c1ba0b23c1cadd83211fd2292617582712936)) (q (ReplayFast.packedGroup 6 0x4e41a793f101e60bb4a6d84011dce407472e90151b6e404c08d945f0792404401d849d01aa053c999436185ea0d82091c4b3013a1d7c0918159027a04e4393848c86c3405477390131f1e03641b041238966024c008853102462fcc1e241238022061409144b3814e0274008800502561a3423084b3031605fc26b804725ee146c80a8ee71e52404c72e8f6907f6035404a8923157a0884132824d1482116480e85ed017d146e39590151dce3ca480983fb01ea28f49d4901109564a6a26bc005014e00443468461096605fc26b8f291ed206bc88d44d7814e0e641d344b3814e02740088531000a04ac80a8f8f1dce3ca480983fb0b0203d48fb84ab0966159480d448389063da21e2c12b2b5e23ec28d4123812604acb0340938d1a11841e284d702b200440bf818b014e0274002812b05ea073c4f38139069e00c407982ed0246536c1e48ee71cba4e6408d86d104ca1f0c3da80928ac72b7436b86fa89af00441e2817f014e0014244cea51ed206b47944093a91e02c40498e8a878b1a3423083c489073e3c0cc8f28878b029c04e800502560bd426b90151f1e404c77383618b020052149c96b1d663e8c0d08f3c837f214448840a7814e0e8c1a88245013a0044298812b0d1a0b2c97981db25ee29540df8053272a078c0c783c5079202844e882932731076e36a9111008d06fe16880a7073a0e8c1a8812b048a0274008853103b6063c1b086d525ee100424191ad037e15a426d4483814e0d8436a86d70da60e7400885310e0e261c34585650f210d8605383a305a20e741a88245013a00442989111008e4bdc20081bf0ad2120a0edc2d10596029c1a88245013a17acacb802d03b61b5c36a939907924bda0edc2cb0022029c122835105a217ac03d818525e60e741d18353013a444402392f7080246041e4929f03b61a3443584c51f0241cc1b09058837f158c0df427f881a12bc98941158c76096c12982ac814f0274008853102561c1c17a868d014e062c0bf80eb0c2a4cb418c86d70dc64bdc5c781cd0742279c200874b09be4eec08a419581aa032476140a7ab5e027400885310256422c99683190dba1b5c37182eb25ee06540c783a906321c1c05482a304fe029c2d684888b3b00eca4241958dba039c141937b0b5a27a415183a8823b08d45c2409d8d1a1184002809d2026047404e8011092200140ca451bad3a063a08ed3a1013a0014809809d002212440028195013a0044002818b030a482204ec68d293a04ac04e811d074634d4930818e83b73ee476181a720cd027608e835106a61a3404e841327a60f0c3948c17137102760ed812b00ae027408e839d06a200442488531137213cc2ce911121aa1b5c60344c588b2131405f41db823a0e8c095809d031e004424885310e0e0b2c979890121ea076c9cc82bb805a0a4e018817883b704ac30a811d074602740c782d125e60d4400884910a621b5c176911102f2535c2b484f317d5027608e835101ce0044298809d134213cc1ce83a30aca06fa04ec11d06a204ac30a839d0022061429880e70596565c2f5809d09e60aec345805d0ace3dfc76681b320e104760958615002214c417a932d0dae047402981db031605fc1d089e70bba26bc2798115a22201742b3909f00ba159c08a9035215e3d6478280d5029a08d414941db85420ea208ed32d0dae00442488531023a062c0ed85dd08261a348888c17223e13d439c851a8b3b15945f5451b8ad6306a0edc11d025618541d08011265a0bac18c84910b8e0b2c9a182ac823b4cb417586d70dba004429895af02560c6447d908b09220bd41d486db031e047418c908b0e0e0b2c15185e503b504768b1968905ea047428d8e371dfa109c77c451ba2c6146c00a845905ed047628d87bb1dba176c08e87bf0b391b6e1d49689030a0a0c9bd80e70546458c4f485a70bc62a6c2da803b0bb6047400a87bf05ee2ebc7b2845f283516d606c85b48b3b3ea4591859d0f4917962d380a68bb705340a581431e2116765708ada893b17b42f285db1969084673882111d8507de21380b101263ada0f1c0531435065672e80b3884e403a04fc7bd0f7211449d14011800a04ac346809f0022127405992e103c61b8c0cb932d07462d5436d40b38d1a02cc207924103ed02ce095801103f2027c24e80050e0e07dc0e681cf032a209437186d508ee11e499680b30ace017480d4195839e073409581f9093a1c1c1d183a10b3a56bc99688fb032a1b5c3718749142e1404a6b89af02f258bc02141f7802204ac04f849d032e02dc0fc886303e6167438381f710fa285c044888982ce0eba0fbc12b0022027c24e8197016e07e42ce8191000a07dc1d741f983f20d3c18c487d80a602644d3459d82560a0c43141e3816a04ac97084a108f611f42ce83cb00f6078a431c7072b760c643718167104b129c50b952901210d2619583488233046485083f3210904661fe83ef212104567338e43035e3912008c0110d1a2dcc0088115000a209408c80051cb9209609587070746185499686d70dc644449708a17008626ba36dc1191cb91b4606480d51d41185611f824506310466809842920310456008809f0d1a05f407281cd022a185408c8b2f0da104661d180050256505497093db08ee0462368c01101ca073408a8615074604ac0be80050e0e1b4450b84f30daa) (q (ReplayFast.packedGroup 6 0x1c2ca07873498131bac39a4bd5a8624edc35648ab8eb622aa4c1c2e5130515be2b78c0888fb11f45ea43578df24a8a1aac35706a93196307874697ab3efc8528577215514762b5851c8adf2f547dd857b1f7111f62b7847c98c703a44f445738b16517223ecfc10afa429a23dd25f10d21e0a0f9d2e1025643cc371847d08f6065cadd809b03e515be2b785731f752e065c08bf498ab113c5e54c539d2e06e478b4c518c7219043574c4da8da5442625c0030782363c6d38db9244252d261ecc9d17da02945cc4b81970232c25cdccab17e202945cd4c39800610b42128cec986332a42958c7487af18f431a83d70d51309e40c87fb184e206a615c8dd0ff6237c613ccfb03ce30961b5956d061d308e84790af0b72400260fc16b18f11da66588b430ed22b4260dcbf5153258745e047778f02236c87591c31836307c215877714e5307e5a09427159d306eb308bf4982f104c20786ac8ed31ba433182e5049e1da2603cc07034606847574c079e72069c7414bf381ae034472d4beb991e555c6494bc5881e547a5d7c413081e1ac25c7c00307f20fb46fa4b858e161bb4981833d23a92e060528b9e96e714fc2a48c208ab31984296844f0ab10d561aa8090857f197c15f427b91a209ec7ed4b559bee287a070c05301c12d161948eec96630a8c14d85ce965f13cc27b94d694c7564c5318f5503423b22562c45915892c8e5918b2f035e06cc7434b2f9d1a06e47864b239d663cf40d68f70963f0ec41f683d895ef20d41ec41bb8376122e245966295c306bc7be4adba0de3d5c0dc8eca94531ba48bf4a11871e2842473c14d11cd1f362a587cc8c3b28a430e46b38a521aca558c655156129060a18bc48e5311ec394460b84862902060c60b01812b1e32b940887cb103c1f241e9807a07a21dec0db077928963788a2482531bb409449a58de22692243c761090d2b162288c2e953b3e2479281a11d3d260e1c8898294c706940d48e8293b7276c8334a55abc6152c598498393060da251ec6f70c161d22517cf05206a0c0c7f34a2da13e4f5480d4a1b9436426473a842720f519b60528b8c803f45cc8bd801e85030a043364a1b943639a42128e6c943710a42169074943318cc31d82b285030a0451646dd83f61b72179c1a11ea90786a6c82f303c20a2a4b0c23f0f1119a633494ec818307ec06049338076451a45ecbdf0a562fd2444d40b0d2d1e2631382088deb1bd4499819f034a3c2a37acf5d1e2a06c47de409d813a3d8478c81b11f81027604e8199033e3d62343d38f1311131624b8988850f06240c18286891b0604210448b83520694743443f887e22f437a408b8116495a0ddcf191f8206ec74c4475845a089c7e24371947a3fea061c0c309163a047934313829605447764287958e28bc04ecf0d034a3dfa045c09d0116060404584970d1a44544b0809d03062622140c429084a391a087c4751f3102a618982432779022e50c93a1013a28640c284b10d1a027488a82870826286404d875f0116565c88f82812a824354343872514c61c0c28c80a9091a0dc424a408ba22a027450c809b01160ae405c408ba22a0a1c04e8a190d1a026c258875f12d6022c9f287030cde1c940878a9d0df50a1e04e8a19030a4454258896b0572027450c809b29961d7c3468961063e05f450d87870f122b142b2851902de0a1c262929111121402143c09b05020a1a262ca55175e131417b4ac589621c0c0878ac49437286404e817d14352b1636e81f50df52af65d78fc294332864346911512c202749eb817f1537102c4c44a559f8613147dc4a49819603447184a3d86563d2250dd4cb0525286604e85650a2a065a143c287225d0bde17b8fb8942b3e4c78c832b1f1108e686a823893e7050c0a68f2e93cb33f469549e3828a054479749db8d2241ca3c7c32d065640922f1cf3d1e4a0c9c797409d813a14c42b2409d813a0644a70878e813b1a3488a896127ae102c04e83a10bc6336c1aec1871311027688a887d02ca02741cc835d074d1e3e3c7819293b3267c29389f29343149c561499f942a14ac4f149879d863ddc0d68f5092d701ec03b850092c3103c94285008f1f4e8421045e38f1a1e3c32094ec8843178c2108e8d03423c32210c19b03323a1a070c0e108411436237850c929f180404849339ef606647aa491181ea2792480cf1503723a5218fc09b0171077e88c81df063d189e96b8627063123d64e892d683e707cc01b48cdaade00ba453c16706b921f604793e283c7091c0f1486382a24512148c6350c8e0a42428c4792ade5b72412c281050e193a3ddc6350c8e0a3a3c8c63925dd1ce631996208df7269c37d43e7880a0f9a394c703114d1bee38188a7006d1b7638193f68db7255c22a89468da31a3490e85e1168917b6573837f1541176e32a944b0bb517960a58d808bb71bc481d45c7850a496a2b1c68d08b257f2045c4130c364a3c04584b2805f00bcace451b83463d5226bc0030512338c6d58db3114235fa259c40524651276047835c891b565c59292c688031b3c67443c588fa11e4b0643618b2e486a161c40f27b908e63459278829f08b418182c2824708c408dc2ff0585029e47a87b92745024e2dc8af68023015c11c8090800b1a3417a812b000a004404e80a7012612cc2308123008e4bdc1b0818b01be05644f3856326e6) (ReplayFast.packedGroup 6 0x34de36c848f0426060c0018ce71a7e339c1098315052218d436590e50c8e1b848c493f51a6e000c01f890506a649f466c8d971a72360c02782231b21339e10986d9031a123a139c0030b26339c6c182731bb5354e03d807508c533764828d6101a633726a8d51900b9353661c8cf09a93134c09e4d4780060f0431a859904820ab26a2c9051ada036c6b04d4380a62792697cd2f0005350636c8183091d34fe6b6842719b934f66c782231b4d34e66b281531ba134160018dcf084e339a025c0510096341269bc00307ea0fdc6fd4d35a9325292678c0031bfe109c6784c77848631da4ebc5b913ad34ce9108ccd04cd209631e86351049347631e86351a3a1aaa44bc07b00f2225a68ed1cb0d5d3466a0180a329d51a8e23c92c119d91a7634e86a28bc7178c1948d1899c3051c0a88f18982f1a0c67048258992209257cc9a70945260e4c18af8904b305c271424b904a347412547f78fee3de23c7cff90f1e3cf2698d05520a215ec826449d811a1272697c3ed07ee37ba3a0c74120d534b643e88a68c97192c1474d2b8e1650d439b4d238452025a60ec9f31839348611682351fd1347e01d803f1df134768128d19865a3fca68ad5111b7202aa689ca4912ba393252dc4770806102426c86c714b520960a388249a1b18ec9034c5198a2590cb464d0b89be12bc24f4ce98e4613d46744d0988ee129a324c57d0c91340e2e885089a0311dc26f49bd846249b2366c4db00b226f226ec6c70d9a1372412c329049516ee41285c30b7533f60a681511db117fe2ff958a89f713ec27c8090929f29f4539853d14e117fe2ff894e99ef02fc5a18af3014a2c1a0f0c10303c12b6656c8edf05fa3ba267ac3fb09312c5e58b95fc99db11e42514b178ac62c5a675d47f04ad30ae2278c2084fb079c32f827c87130e248c14c19889e116460c43e98de630aa1f3c3e707d10e6e376839a8d9318241e486c899d31be43a643e9a2ba0fa2670c6670d5d328e34495c698ff2aac0528a808c03096c651421b84361804ac547338dd21cca336c66d18fd306e57e80a516b52236ab58c448beb17d460d888c995f105c32b9152992b1c0cb0f4c898dae1d2a563c45116dd1bf632b86fc918b105c56345bf85a616fc462820b0ba228644b9448f8da6123a631c68518630b4ca744c1fa44a488c3318266877f17641df4c1ba5361b22603c6f10dde2cea5f9c71d05ce479a50ec6852af10b0611882c0940b13fc27e89b8814f012c053451b8e0e4b5c36b87488953146c25449db93b640324f4c03b259624a24c1c22704623fba3b1c7632059257652480c91d31216611880cd1565209620394b90479123e36586e10dbe123a3bccd47036634020dfc1bf0ef11fde50e8f608f6f299c12991428ec739c48098efd209a1d8c7bb4513846250f20dfc1bf0a251de60df8fba8eef090c3c4476981a6241c13a87b70fee0b12303c6070c0a0242352c7691efd0a6649886a505311da680d8e791e0a415c81a876392524da44834741a0ce15ec837473d881a08f237ac3f107fe417234fc7410e7a1b9228dc63b0c861ab2054c2890cde02a2289cfc10aea3ee2159c69f18c507ce073882513d1023e83881a31eb100be869802f011e272c02e408f805e46c4017856b011e3ef41ca906d175a146a047c08f025600bc04794e10302272c2b58c8903e60aca1e2c38315a10ace0b4918519c20f1415983831f2e3ccc0d1839520790ace1e28c5b18f211bc20c851310d223841ca825d173e0acc65486770ef10ace16986850566507c44243c5959e09662958aba840b3ac479d81a11f4107ce017808f03021d8c1ca82cb255a0e9414487910e72299ca69408f805e46f4956402f99121e1401781910ad607cc0478f6d1f2e53840cc8f3283e700bc879408f805e06442b5808f29c21bd2047cc890ad600bca6f88bd19c20dfc60f808e805f00bc383812b078900be644802f0ed215ac02e8cd920a6461445e8ce105ca414c45e8169072243844ae402f83e61da402e81690ad63224017820520a630c48c288bd13063382102c05d02d242ac047d185117a3384172839106fe2572017c2bb005e0b6c33582590d9a1c0c657916d0e7208140c0808f25bd1da63b4856b19125054230878520ae427c43595fd06fe58123b4c1690ad6322423c8c070f0a505466c904f1f2e054c3b487032546128c94d83c903025384093904713562fcc799885914091da692e87852ade1ddc3b480be8f0b1e1462e855b185d1dde320863906ae53549db8d3c8ed333643b48cd90eee306a603d25d0c8218e4ab782db0f22147c0c08c9517aa1282480cc071202577a671c0a51715217642e964717ed1da63b48bf68eef0e443bb495d98f2257462d4ce1968214ac5964cd999c233641c191ee99c32d04583838114e53366567837d17e91dde385877699af0a0c4b04c638d4a0b6c63149a18a5a268266ac6d5093d096612c83c5878a128a657c66b005e2f54250825983020404147825902f107860f086e4994f329c6574ccb88f2228a010c021180932d6548838d154932be97d8372994f0e4c1b94a9f953e0e0c5864c85994e32142bd857d1f3504760aa811c83e307c418d4ca7990a41842bf8f9c9947087415a4c9987220e4c5b44c9185b60eba644c56b08f9321683490630b023e7a639c6e926a131be31d82b498db)))) (q (q (ReplayFast.packedGroup 6 0x32e417a82652772506c93e8da685bb506451842c9800600fc6bc8e291b4e312c4828ce707f21f7ca0d42139c4a35e42bb8e168157057c0c280ab0592039c10993952b2e00ac16e8b2f2b062792164c28d0b2616649bd84348157057c16d86cb0dbe012c5b680aa851b01cc8e9821282bf012c31e86df0c6a1b2c0af822b0d5610d41618b6d0f7508ae03985930b2a2094308419d8c8e18d4146863d0da61e2c7128db9199a253a0afc63d0c6a1abc055c073189a389470585791af1012e0af82c9009606240c583a328320a4407c88fe8097057c164804b031a03e418d8a30809706740af941921160b2407c822b01f250646dc908b13f22e3c02580730c7a061435693a10156519448c9596833b057c16480f918661b4c0af863d073a1e34164819301f227e45c7804b033a44e40c7419d8c7a03e42c9859926f6061421a946525ce4e54901819d1af10b260af80730c7a1b8431a82c903120e8ca0c92d71b72106c35480ab1c51106e03985930b2a0b4c30842c98c6a1b2c872815f05920c6e1658cb88593057c4f0841b0592063418d8a3085930c6ca0c908b05911ab66ed8d771b8a36346928d59120a339c11689e8863701cc31e86e10b2616548e9861127ea55e41098cb9031a0c6c66c8d04883727840af841b18660e7431e86350d5210d49888cb8886b38a4039800307821b842c98595244256ec21a8de6883701cc00183c127a218f436f85930b2a474c30891b927ea101c025957925ce32e420d818d1a0a4bdc66c42c980e618f431a88168457523447f419381de103c4e7401b82ce006a0afc1930312064c24983af032606340c1877902be27e46978cdd0c8e18d41478003007e164c18a8ce506c6135c11582730bca118434682c9232a1fc40a987b11aaa241c677415f82be18d4323828f0b260c5426b8d050bca18d431e86ad27ea330c5654825a39636621b1c6470c6a0a2c00183c10b26250a0c9c21300e61b4c31e86df0dc21b6431a86cb032605fc0c58363104a26cc5e286ae8ec705344f443638c8e18d40c5828f00e6164c2ca8611195a0b0e37085930b321d8c1034193875e248431a863d0d56084ca3a8b8f19ca0b0c6a387bb016e061463394971a8a364c0c942c38c6a191c14588ff0c6a18f435583ab06c60b0c6614363873201cc12b86e12b76164c2ca8363086a48747144921842601cc2c98595082653441d7491980562794a5d8138833b34d4001803f120a1e940ce87bf1a3653346a7477980e616542c986111a3a18f431a8d990d5d06763bc819d034e33fa20dcd35083523ae6a5819f1bad205e3548d148ec7351c96b441b800600fc6bc8d3d120a36420afc0730c7a164c31a85950d5e18446618dc704ad03c64cf852d13b101ce03980f100ea22740af40f181e230e420d8cf081e3106c07881870961106e03986d30c7a191c365841b0ec61d2407c881691430e04669476381e2062c20d815f18c20e8c31a807300f2191c2c98599051e080c47f441b8c6a1b2c872815f0c8e1b84078817f23121d8c039841b0316062400183c111424b5ca0c948d1b7224fc47583811b950f962128e0a80e703c449086d30d96249c0b283e5123203c44938165124203b436986350d9643943a4807318cd249e8a7891981e224840768919081e23f248cc0f102c6248407688f91231248649089268b2f165c6eb492781e212c40c38d4c924303c40af86d30d961d8c2ee874911430e8c078476381e2062c450863d0c6a1abc0c485990316191c14785930dc24b5c1038db902fe2c5c3b148a18c8e18d414787451a8e23fa2cbc0030b26388c67988a11b15057e36580f100060f0436f967681e303c42c985990b2e1b840af831b26f6191c65096031971057e07886d30d96165c3a480f91966057c490849309ea387c6998059000616544e98a0313620f4c2128dec924303c49cd8597196636e4490892701e21b4c36585970e9203e42278e0a9967057c27f80f10da61b2c2cb874902be104c4d58ca096ab000c1e085930b2a48845aa4c33862a0634518c29111fd263e6fb8a30863b0c741ce82928b2f03c40af81670da61b2c27e80e10b2d23fe00185931bba38a467c88a11b1d165e078863d0c8e49f447f44359bba349c1828d8e81e3057c369863d0c6a1b2c07884350d561d2418a8597081e4f7465645978b2e191c31a80f10da61b2c21a8749062a0a2c87286e1131e42dc8c48c331c3e345c4d0918d1ab930ce0018d391ba610946e7498f862a0604656459781e21b4c36584350e920c540c68cac81e310d40af86d30d961d24078840f0c6a18f4355864727ba165a2f2c27104ea337a078c4b1086a1b4c36587490c6a191c0788597851e351c65640f182be13d40af86d30d9610d43a48003078237946a285950b2e263c67280f12232364c0c2819281e3165421a8cc30d9618f431a86af21ca191c3708593051656ec0c291890a6203c42f28c3318be32cc48e8c7c81e3325c62b8ca918ea33640788c28886b10d40af4d339af2345e2bf8e0a99cf052c0a88d16995b191c31a828d00060f042c98d328bcb000c9028d8e832735e469385e51ab5012e025829d1959057e8a782131a82057c67381929287357490c918d04cd057e1098d37031a057c36986cb0e8e34fc4a188f901fe038c4f24d3f80aa350a69cc35319b1250e47c80e31285) (ReplayFast.packedGroup 6 0x2cc7c782d5203202cc7c784292026100e076840308c5110e17f94fb1425084605c8f2901fa03d423a8f68817305648d680b9200e3da41cf89308173290c7738f6901ee0844809833701720fac2078411202a42ec9d484ab26e502e67b484ed0f7a20d4108901301da056402a80911122403c05c94c70956132c264901120360f54221951f1d4902e6448900f02b20154108901301da02447b4833714863b9c07b901507ee04e49b9802b09564ea485d8243047a3f247f784b704ca02e412648919122056402a8211202603b40488221066e290c773900b2482046c09c90bb0066181c1e544d989b21c0c257489182b20154108901301da0244a6384cd1b6e554421a44ed94863b9c494900a842324fc5218ee7038a2244803900b0f6e3da449493731286132480a87c710be134c80883f109560534276857b2032014402a8159027200cc01588f50f861ed40e7818b1cba035404a80b113d2109c1328211201d250e0ac87b71ed204e4015901b036a53ac752493f8f6e3da4498c159027200ac80681cf0366031475247b782b246b2241c2890e721e443db4097846a025a23ac17b1dcd0b560be8e5c81670714498848305aa54ec80980b32032250c2148e5c8167071449884830166061472e40b39262071424181831dce071449882d509063ca4a9d9013014224fc23a93bf0f7e1f640e58581202a12440594943926207149d082d48c9f041c878864e926324c40e290f1075d24c60838f6903363a9407f8ee701e600ac4989015018a021407190130b020fec09e84ab23ed24c64878930927f031c062493182ba406c0cf91ad1ed111d60a2814b1e52290c7734211842227bc39e84748423089c11a8d21283e400a0fbcecb1d6e10947614195832a08440ca81f6924f0bfc113859c8aef39e472685771ce5248688c81d72296571a48cc6892281242e20992f10121241674f832b1d0d207640e88692da91cbe22e884c89770cc439784ba91ff04cc2f248eb891e458a46bc19b1edd225e8698b9e90af434c5b4482589ce205e3748e1c8f773e2480081a90c9e3a7a3d1c565255d1e3646b927f13550c8e3c6832307060dfc54b478d97d22b0c1be8b368f1743c4ae24779891e04fa1a2c0db068a33d2283c7230a0d1cd632b95b08e0b290c21046e58a960e441bf80410856232446d90e88dc34e7c52f8ea68dbf1c8c37c847707ad1b6642684be8da7116461546cb87460a4a356c6f121de0e0c9b746a98cc6488a34fc8dd26911a7637494528d37343415a467b84765612327c3a905420eba323d0711f46069479e422f845e3f6231ec6670c0e1aa231ac5572645180650e84b11262457a2f2c7112cfd166663f8a928b2f288c29042af855e0a9a2cac66d17c1000e001869a8b27000c34e41e1800607820f9c00303e515e6001869e8533000c14c42b380060aca2b9c00315ad0a9e00182a6853f000c14f450b8006242a283c0032b65135e001962c8983000c8df44b18006557a18bc003062d1256001934e891f000ca0244358006125220dc0030f45040e001810287cb000c26043d98006193a1ebc0030dc90ec632a870485930b2412b436387620f621a4c6770cf633121a0c22909310c6e35a965c862b04fc09e802b010a0312184c00709bd0b761c99462859332345c880a517c9044e08989a4858708cc9314291a2ae0c22146c70b0e6909ce3678c88845714a42b9421bace2215a109c40f14b5081e19b8c1c833b02b44ae419385ce47d2009c1470025057e0aa8cfc81f31a2430040f18d12086a055c52b22ea474435a84190d7655cc285407f8e220d02039c03913e1012e0a48a0a807f198c03f4013844e0d22004c22d0011000e00980ab0096000c2588187085a33e2009c04b00e6000c1e085930b2a166407c807900ae016444b80131ae24acc6bb8a03143e35a410194a30a5a28ea009c01301f201d403d803f08c630e201fc04b01f2004c258807700ea01e403d85eb0302528c85b80f0802703e4039815f002612ac4b5401380e6225c02c8b8f00aa004c02b80490096000c01f8d3b1b4237c470d814504520ec42dc8af70f31057ea508073112e016402b80550096165470d8da11be2327c4eb40f9833a057c07c80ab040e18d431e86ab0326103c4d5816128324d7c1644207881e000c21693dd19f10676115815f81560f9400140f98db2012c24740ab9c3e012e025807500f6118c039889700b2015c2c980ab000a11045aa40ab80f601cc1eb889700b2015c2ca898e809718d436590e50dc21b2c36f804b0da602ac0c18507031206340af8207092603e403986d30c7a1e2c0ce80f9062a0a446a88596840f02ac0c4818d051a04aca46419d9b8e084c05f415fa59e02ac0c4815f0156012c32386e10b2618d42cc828f13c2124c3bc819d2732081a0cec6470c6a0a3c37085930b320d8c26b859704e61794133819d27323362146c04b0156060c4f08493025635cc66c88eb1ac9067600194ab0aee49da0afc18d01570674055815f051a0e8c16e428d833a02ac039800307821b7c36591d32ced0676323863502be0a3c0ce82c30c7a18d43558434833b1b84323863502be0a3c2cc85930d7e56ec03985950c2202ac02586d30dbe1b2c68e817f0a0e06720afc18b015702ac0af828d05ba0a34001803f1af2349c7148cf9120a052c1fc8a312736)) (q (ReplayFast.packedGroup 6 0x1bac0028b4a859b1c1c4e883d684f7302c5ab837d15c50956017817b199508a633c841708a2111a111c52d2496234446488d3108e4314108c7a12579075e12a954d0d0a4e8433582cd2d1e075c145420994d20e0457e41f78efe05dc44c8b5a82ef02fc0bb825703ee2cd42988461010505de1048b5d017e05dc587877f239e25cc208821114f20e0402088c90a5a4dd2108c2d31e5508263bf934683ef469c5ae8177161e49141cc8afb164e05ac1c681330c423dc20bbc17725c62d720f6c68b0732594a0cec4db09ba11dcb529288832b054406b8624829705acb6a881f1259051623b8d0a826b2e1412b40ef91d6133497440b984f65032039c8cf2819012e1a992d102f64bf2009c6c719a9002e755800b1d32012c0be80131d5201541cf8b228097002c74c8e31009606247658073085a3ada039c0551d0e002c74c804b02f63a3471880131d52016475d80571d3e017c0ce84971d8e05241d180b304ea01ca025ce3100163a640098ea900ae3a7c02a8e871cfa03bc74d80b9026a11040a2804a826b00a403d8135079505160698144826b39f402a8e8705ea24d43e180571d3e03bc74d80131d52050c0058e9900b23aec02f85ab1d9e08a41f98a0d028902e602a8e8700ae3a7c71880ef00163a640098ea901720bd409a8275028b0e8c05940b980aa3a1c02b8e9f01de3a6c05c8440826b016475d8eb707da015474381431c62004c49a87bd0f861f1c41a87b51062217c0ca94711d8e12d427783630c5a23da077c27713d902e675b80551d0e050c07a80591d76018e2cd800d95aa045a005c0571d3e00340058e9b088202e47188a4900c639f40258eb701de08a41128ecf0166109c3a18ec281df016475d8eb707da01549f98e868097015c74f85ab1d9e08a40254063807211042cd8079004e080413280551d0e051402c8ebb00ae3a7c02f80631d6e16ac24d84971d9e3b2c7638229096a1922031c0591d76067401c805f11ee20b441487a50f66018c746842d03063b2a05cc00d00163a6c2208079004e080402b8e9f00aa3a1c14180b3044a035c05c81351cf902e602a8e8700b23aec02589251d6d012e02c8ebb00aa3a1c2d58bb71d9d002e02a8e87028a016475d80571d3e01dc03c803d0446012c75b80ef029639f44f680b904ca1f0c00585cd1d85052e02a8e87026b06040a540ef80963adc02b8e9f044600f402a8e87028a016475d805f1c62292413b89ed1cfa126c0ce84971d963b1c25a857d0931012e02b8e9f044600f402a8e87028a016475d805f07da012c7188a4904ee1e944f6842d0f6239f4765949103063a32025c0ef009639f2077c0571d3e0154743807700ea01e403d8134801b015c74f80551d0e01dc03a807900f604ac73e800d1492035c05980ef1d3604d64f682650bd503be0118b24801b0bd402a8e87025639f449a87c310621ed43df803b028a07140098ea900b23aec02b8e9f0052017c6918ecf01de3a6c18881350f4a4f0c75b821100ae3a7c11280b300263aa402c8ebb004e01e4101937b04ca38c40ca800d2a861d14763413580b23aec03b80791a1e0fb41f88eb71d8e16ac39d843481df0bd402a8e87025639f449a87c30fc600ec0a280591d76015c74f807700f2017c11181d1273a07b42e691db1c62166c76183ed2a563ada025c055038a1232009c05700aa3a1c4828013009604d40778e7c833b0fb41f88eb7092e3b1a09ac12b0096015c02a8905122d012e19b802700f20bd44958e9b0402012c1418eab05fe39f40c383ae8097012c0fb8e7c809738c401c805700aa241474f822700b23aec7438135092606240c18ec7033a012c74641359c62004c02b8055120a3a1c0a382091d3205ec7558e8d01fa04d43e587b1120e06bc05983a11d65082603c82f5004e24ac74d820100aa0cdc0e28293075e0b6c1cc807500f611ac021414b83323a32009c0551d0e016475d84b51d8e004c17a814b041239f424b82d512563a6a16ac0770956015474380591d7612d476394dd00f601d422085af08d1082600981f785fe3aaa0a5c2090f860154743814b277e39f20a5c0551d0e016475d84b51d8e125c24981f68027015474380591d7612d476384ab00ae3a7c03b807b0296082440880130e561402104c0591d763b0c1f7805700aa24144728e871d3e089c0a3805f23b6255c22b89468297015c02a8905122e3a1c02c8ebb096a3b1c2558e9f00ee53743958013101a1efc49a812b1cf903be9878a40801b088400682251d5202cc20880ef063900361f8822700be067474c814b00721e9441687b123b61f0ca9787ab0b3a3a6c00682f5048602c4132860b04123adc108c59b11ed02e61828934816702cc7c780b91e5208447b48489035e06c406f900d2036245416a818908eb0e6485e856885ab3b9c0598f8f017208447948f69035e40341cf900701fa402c17f847505aa4ff223ac0b31f1e02e410884891e523da40d7900d073e401c19582a91fdd0b560598f8f017208442448f291ed206bc806839f0552260a108c0b31f1e05f472e8475203208442149012842302cc7c7821128e24052108c0b31f1e05f472e80b91e5205ec773814308ea406410882d520220fc425a91f72752045c2bd87bd0f86404c3e4953b278e3a940dc85d322360cfc8034211816608447c742d585aa11d6059853485ab) (q (ReplayFast.packedGroup 6 0x68c3818f4b29c20b521e7c879088a2ff46058667268d0cfe273858910e621fc1cd8b6885ab2fd462a8bdb181e11e42518a1709c60ae4280889d02ce2da4099833d1e5905065fa8c5517b6303c4ce8bcb08f214c43af82f50e0e04aca0a8a1707761a8c07782b916d2140444e81330282059c7898f2d1da23d140e4833f079e16720ced1150a624974326863908f2586c345839921a64c5c9a3962f27d2462c5fa8bcb181e1b1c6058bdb085e28048cb84e705aa4a32003c4790a62001c88a819d0e0e04ac0029415142e2fc42bc85610d4614040b38a0e8af314c492e8639268d06760038bc1000e06744c68bd0833b4454003819d017e2c1c5b1875f067a0e649a3860121aa199c54c842f283a2fb20ced115000e2fc434584510ab6105c05f8b0716c61c3c222833d132a04cc21787250dfa201446083330d325b3a003c579000e44545e44007833a15042988579000e14b4330868b073244542bd81770de2492c70e88d109ca20f442390d70c260f0421780130dfa2fbc12b457b8a621c1c09586a30436065c9d08900833b14c42bc8007222a2f62003c4790e4e543400382e903ee2f240ce86f10a7915e62bc857b131a2ef22bdc579249a2344449883d0a5a198429890d70782205c27292a300261c0c0ce8bd30f3e2fbc5eb4579a49a234c3d088cf10fe1ba4296870f09ce1cdc19b85450b0a160c0e28a0f10d512de1a9812b075e2b7436b84b68a7b139470e45358da207da28fc893107a195c2198697015a0af499b44fb87221c02276d465082255e226ec44f0b11136e0b48192807f0e4401f404b86a6012c1d444d9a3da1f421b3c3c7006d0b361738366833b15840ce400b80160b3212ac00b04a91306005890a896f002c3c6449b801618f217dc00b05f5123e0058a74891b002c57c4489801617fa243c00b09f512060058a0488d7002c3034457801631921aac00b06a900be005802e887f002c334443d801623d221cc00b0df50f2e005863e877f002c4b84379801617721b8c00b11f10c36005860e85d3002c2e4426180160982149c00b090d085e005851e842b002ca9342038016274208cc00b2981024600589ca80f7002c2e240798016271a03bc00b138501d6005918080b3002c2404057801626e202ac00b135d014e00589aa8093002c1bc40438016269a01bc00b006d00a60058090804f002c47e40258cee2222011d0ff0ef9002e6a9804900ae002c0118a0714a2010c38d8993004a14cc17489ea804b281c5288a4d0d6614c44f5402380b2009401180270052014c21f8b188017015c02180530016016402a807702fe2c8c4c3839f0db601e403a81190656124a03cc459136101de029805503760a4c21083950911015e024807700ae01e44a38133248a26a203cc05507323cf203bc04900ae0164029800b073201da02bc38b00ae20dc42584c080af0e2c5d9805900f201ec4258be30d8e1c9c38f861921ca015c5268a3b1392277410b8a5880af01e45d9807b07162f8c38f8619106e1a2c3af884b07b2094c393805900a6015c15882bd040608544c9842f132e25f410bc5d9241908561c5805300ae0ac441b868b0ebe212c1ec825317c61c7c15e8bb3042a0e344b44215842e0c3433e8214861b0e048fd80051211085e4af8075065a046210ac3bf071a259a101c9bf137627144bb88f30cea0e041df40498092123208cc0530016016402a96911e9101de833843d20bd0126024805900a614dc21f89b10a8a26a4a1b89cd08ae14f44d6407580a6002c02c80571ff610f47fe404980920e644e6805300ae01d41d086850d3501d6029805924ca002c02a82f7034210f47a44049ad62123c029800b0716015c02a846b2366237c46e88db10fe126c25b8075009201dc21e8f511ffa0cac4b7407780b2015c02a837112dd012638591c319f6014c005838b00b2015c02a807900f601dc08c85d10c2e1ccc3408217040610f41fd8ffb06e2089c47280488407016402b8055210a3d447fe84b51295046602c805700aa0464b43830d143e27fc0248f511ffa0cac4af404980a6002c02c805700920154067843d1e923fec1b88147042901de374888b0eae014c005805900ae01e403d85b70c2e0f2c03b84d9210a10e450e8c1f00b2015c01380790cc2080c13395b504da256a26cc43d0b723ff203bc07727010f2e2ea88b300ef10f48504075891e126c1c591b311b6470c03b8075005201e403d8a59144e4ad429291cf0cd60f2c2f58988896f0e2c8d988db2386237443f88df19f619fc029800b00b2015c24984b714b2289c91284d9146a5a1c34085d12af20e74ab8890d04e202ca26cc07900f616dc30b9422896f1c2c26c86e9096e31b226cc05900ae28ac60485910ba25a1c51d44b78ba2508a24dc667239d124e816843d205511ae3bd838b138a4d9446d91c313922714374846b2491123e1c5805900ae014c0408493087e423c800909f091e26ec2dc88df11b6308c67d91c30c0626d4b5889c9256a1bbc32d84250b3d124e3bd88d90ad5123e85c91b31375123602b80532c4d12260128023232511ae292804288d30e44b4d44578a62010a220c57914110d8e918876c800f1584393876109ea1be420d887711e2123c3c580070a620d5a18ec6790b95067623c819d14864f6c96d84d909410c46af0905685b7235484942d58dda) (ReplayFast.packedGroup 6 0xd72084c17b1edd04060d6858481e70fac1fd951f209903960be8f6e81af061c0494063aa76018a066d29b2085025e008810e8127004479a8f9900c600440c1905503023994087953b00e310a4826406383323dba02dc4ef1f3100460088f9900b6415caf0819f0c9e3dba008ca430022018c826805b01ae01c47b7817d02fe3994214905480e3414477984ab209a0fec82b857528e5018e521805b01da035c109846280a308947fa401182b2377c06b84cb099a4124031840f01da275411092cd01e6042407f84351de6410c68f80712046053400883a1022e02cc1f680510f86476c04b80cd2cd100468208011074d01c63db8f6f00b6415c1cf81008023412412283790c2a004402a9391204641647fa921f064e024a031c05b20ae035c2659049209a10ec1f787b700a213342558ddf22c6290c0848ef3007603941d080b301b610d482183d510720e7c8118063029a01c2072c0e520ad04060db904081cb41040db8f6e81af056409d94c91ede016c82b802b29d606d4755405b921e016a031d023044e08c411a822d02a63fd480590591fb20404821405b9bbe018c02d8e65019203540698eab0133413414c900a80b7018c04c805b2091026606b81592742541c7558033019e065202dc0992086035c14f90230b6e018c0c581871ede3bcc07b905120aa016c805815502b20034212859b209a335c03c8fd92c02053a04cc0d7053e408c2db80630316061c7b78ef301ee414402d900b2a6e1f1c42f80c702b2377c04c904d1a62033ca988eab20b210340f140998566596a02dcef300b601a442c8eab013253aa031d05101ae085473281870b6e3dbc77980f7053e408c0aa80e5209201441f887ab046208b40a9900b1fb2410c0318cd681cb16dc7b780f701ae039414f902302aa05649d0831100be1eac11082351336416210ac29f204641440aa80d702b2085482484d30622541ca70803301e63bcc9d6904d084e410c2c881530f55085614f902320a205541f8803900a2090c8ed87c30b6e3dbc06b8159275e3bcca70818909560852121c29f2046035c0ac8231046a054c80590590b3e01e48264215a0aa41441f88051015a00e481181550d4e126421693610f6634c48219601291e03b410a80750486093214fc0d7073e0a7c82044418a161c1c36786c7099e08ec8788d49088200c4a7b429f853e3aac2db81b31edd16fe1d1900a8b6f1edc06b459f884e410a14fc0d729d600ac87840d781ae46ac06b94e11f323dbc0cd96071d55054e811822d053d035e7cc84ef0956132426990512092054c02883f114863bcc01d859f0b6e399406b93ef09310a7e14f8fd881af41441f880511f32054c51c85bf1f32414451c90231de6054c05980d704622834a9d87c3275e3dba2dfd0231de600ec828874320b2580411a93608b6f132482884d320923e6427785b70afa4e8482a8eab030a235a2dbd05107e23e640a984ab27d9167e2cf91071edd167eb3a8a43172513be06880cb2cd23992188c3fb050606569d6904c81af3aac7cc90230166066c08783111ede041c3f490510072017c1188f9902a2035c8d68b49011a021482483f1032a49b4a968a388293052425a904320b20fcc01c804d0b3e402c27788f728d620ac4138835163e16e42ef8ff50b6e01c2277c04d20b2410c25a81490b3e402c27283f3007216fc41a885509de58042f4879901a20e8c7cc45bf8b3e402c1f98039163e16e42ea85d71fea4d842dbc29d01923aaa2cfc3f30072034c11987a50f324d84416883511ee175458f4215839a01e204bd0230fc6399401c80ed0166034c118809723b641641f683f1208641440b282150e7a090c7fa8fd9049a4df424b921e853f408c6ef8227046208d47fa900b053e41622c8c051253641222c2d51f1d55140682a83b582fe3dba141c3f107ee41241da90428203040414183a32045040607f8101053a0a6c5914283866e00ac019843d283e0a0c2808743209914062138e6486ab059c1aa8500832b01441f8819480ab08fc02a43b981d200a20eec3b50b824f14a7a85c303ba0ee41ec457b848e01d22bcd539006a4f0a14cc29908c115362fc86708a67135c86144e38cee475a011c5470a5a008c35a92968637234446f831b23a10c0e94491411a01003e026822d0606291449a87e50f86003c68844a39c8638c40d08e4c8423227c45490c50f36084222dc5512bfd112e22c8b42888b155c2a58c74879f11fcb0d800a828300145804007a22a050400383992ab1001e00384ab0a6606762b2925682830504003819d079e2fa45df882517bd06760ce80070aa248fc1e7cbc917ce001c25580bf123a1e8c2174007a48a001c19fd0d317b5001e003924517b1001e3748399248a444492b8bd10e1214dc296924d11a2233c46488d3108e21fc8da87a1067e14b486a842f0a6e0f3c8cc8007179d0f3e29b819b177a19f4474433f92f625e42c2858709d613a422c845b2d5e2f5c16980b282ef1bc43748177000a095a16ad4e125d204fc09e897509461284019808d25b90676922814117d2303c5ed870f17960674605839921aa10bc33e83d3089616fa0cec14117d2153420c8451088a494421741418a62001c0ce85370ac244548698bf51796303c5ed8c55082e139c0a08b1107320cfc0e283cf085e1c945f784611816022c3ce8c8517fa))))) (q (q (q (ReplayFast.packedGroup 6 0x35406c80e582f61a8a008c06525e60b2c008800f019a14b406440d9801203ac1d08b23122a552488840c981aa0e8c03289e711f64bcc00480eb0742032456d911124c22454aa440d587460194004818925ae1b5c88840cd96c60e0454340c9a0de2b6c7ab969d15c1019616580090022003c1d183a10192035403c82ef26d64db4aa2817b02fa05fc066852900c901e63b2807907060dfc53f40d5950e0e0c57940cd95e20e0c54240c985960024008800f07460e8406482ef26d645ac9b6954502f605f40bf8b9f172a149c03240c98596004400790d301472a3c5b4837d15f9025e1ed84de8013434c0044065812e39dc7f2827714d1002600481cd255a46c402b86cf0dc605ec0bf8a168013003c00482d3000a0dca004c0090022003c07583a123c2028c0c4817b059633640328b2320de3dc448a94ed064605ac5bb40a3801e00448f083a307420b2c03290251dee0bfc03cc20915d901c61e4846b2c3d002600483a313cd002616580a30f6e00448698071001e0e8c1d092d30a960024032c391193229fc1c18aec801305648129071001203fca7094552a0e12ac8358065031201e43a04065a0e61bd411a806480133dc48128ef7001203dc17f93fd283e089c7fc40a38022434c038800f07462e7c5b189e706fe2bca04bcf0305fe40ca038c3a100e1002677b90251fba00247b840638c2a018a049c47709e60f74566400f801e290c0bd83a30742024c14e8b228127178c3c74063a21e4cec313400f819a0e8c1d080d900c64b440388011204a27cc79e878f052a0a7406a91a51d663f740be8e672aee032400740718f6e025a031c0a3039a015c16780d9019a03ac1d183a1002240940a682ff0126018c0fb89e71e7a01c450981df0f8a17dc4099073046a0d32031d0251bc2182437b806301de102c30f8071124216ca049c0d907460e848128011059e0b2c05190d3019a07144b0862701263f740798cd911ce152c981880d11c21efc3e9892914260702051c1cd00ae0b3c06c83a3074203b4051840b077e0392076c1cd01b203ac1d080790af60396833905b084e399c0c5842520dd024e4b08627012607da06dc71f01da24ba06cc00d01b60e8c06c89e701c9036616580db019a0e8c06c83051fa20354aa28ff300620cb49668f2e81e70b2c1d1911525a64ab413986cf0dae03b61bc874881b30e8c06c80e59e5e0cb47f9829d03723aa206dc0cd07460e8419482cb001a0bfc06c80db25a20bbc8d892e32a8a05f44588f1b04ee390a06dc3a3019a003417f80d905a60ca406d9245222a444436b92d703ee0e345838b0d1606022c8ce40db819a003417f82d3194e001406b40d98f6e4dcc4f391b1248a035e1c9838d1625033606680d707460c9c77640cd9dca0e8477b80cd0f6e3b5c0d9829d1cf9035e1d08ef681ab0b2ca0f40cd87423bdc76a83a3168901c60388f3c81474094835873120e50266367882e812f0dd417892cc81272b6437f407186563fe2031c6090e9d016e2f086770cb61c2c95a85090ea628a434e88d1119e0fdc138889310fe0ec460480db02aa0bf40f44051882608f2006c00d00b6004600680111e6a014475580c9035a03947324051a74200346ef8e6501aa034c04c400d80aa01440068d311472018c75580111e6a06b41da400d80c60044087800d08064122006c06300aa41440088f3501263bcc07a8143009a0fc43d5809701da01c4821805520a2004479a84b507e2024c77980f502864ea400685e92c864162038c4090199018e02a905101e6014402a8063209201c48268a3901be015482880111e6a12d40498ef3274239942cf80a312460336110815302c600a2051c0111e6a024c77980f5028600ec026840d20b20ef480583a305420a740a9824b208101c602a905100223cd49d0951f1cca1024208814880c7014402a80111e6a01c47cc8063147101c606f93a129d6245473280a313f6004479a80931de603d40a1804d1bbe41342cf891907b212bc2d285ad029e1eaa028c05100aa41440088f3501263bcc07a81431bbe47dc08b83fb07ee0ffc1f882830f7a4134821905920924f143e485c1148207747fa832d0656410481182a7091e043a028c05520a2004479a80931de603d40a1804d095612d482481170f860144a5880cc80a3004479a80931de603d40a181170f8e217c02a9051096a41242558ddf00de13c439580511f3201c481196010462089c203900b1fea44c42dd82950b2501c6110807120b208cc2df407182c6004479a848f080e413451f81191d5639940d684290a0101460e280111e6a043c0d180512081015606b904d00223cd40498ef301ea050c02680d900e23dbc0d681af1d5641041d0839f055202cc8118ff51306036c19587ab022e1d741f580550f8501c606c817d1cca05fc82a80d700e1036606b904d0022043c0088f3501263bcc7cc80d901ea050c02681170f861efc0d187f50fb241040e582a1055202cc7fa8225279a117c163405585ea004479a80931de6050c01d804d2046487c02a80b301b608c48ed950507fa410c2bc905881af103c06b8f6f0022040479a40d7a8e254ec04b40938126042404980d7209a03b40088f3502d206c40d681af20ae3aac8208189122a11d206bc0930312035a0a7c22f20b1035e82a80d708523992028c2a105520144059413b8312) (ReplayFast.packedGroup 6 0x1554614413b892e04ea0c3c1cf030d103e7a689911e81078e0f18428830f103c0c3801109fa009a207c187025634b40084187881e06240c38497222a1a1a207c17b081e13a62b58ac8881f05ec0c3839f001201742b380b3001a40d47bf8e7904ea025428943b981d2103c01342d7a2da0a2499f82d72cde10441dc406f80de0bfc08d84e90029051e81a8e79028e3d62209c41302ce00a22e4c3a905ce0f522e2c12b2ba1170e3b0850a8357434c0d544e3a1a6138a007d0d3001d09ee869827a8647434c19145c1a1a622322dfd0d328ed0d2686983488b77434c64c45b7a1a62faa2d9d0d3183516b68698b808b4b434c4d045a1a1a658122cfd0d319b1165e86988bc8293434c0a44593a1a617b22c8d0d31785162e86992d28b0b434ca67457ba1a61d422bcd0d311dd15d686991f28ac3434c5294541a1a6295a29ed0d3193514d68698a648a13434c5234501a1a63302278d0d314c113be869896c89bb434c5d844cfa1a62e52266d0d3170d12d68698bca895f434c58d449da1a62b9a24cd0d31889123e8698c0e890b434c6544483a1a631e223ad0d31621116e869899c8883434c4cc443fa1a6323a21ed0d317d110ee8698c868873434c5ab4435a1a62d02214d0d31961109e8698bba880f434c5fa4403a1a6316a1f7d0d317710fb68698cd087cb434c61643dfa1a631c21eed0d318250f6e8698cc887b3434c63443d5a1a62ed21e7d0d319750f268698c40877f434c62443b5a1a6333a1d8d0d315d50ea68698c0a874f434c64943a3a1a6322a1d0d0d319890e268698a4a86f3434c57e4377a1a62d7a1bad0d316510dc68698b3686db434c53d4363a1a62d4a1aed0d315850d168698ab68687434c556432da1a62b3a194d0d315450c9e8698ade8623434c571430da1a6320217dd0d3186d0bce8698bfc85e3434c65b40dd86da03740a9411f8ec212141b040f3aa9a047c0798a1c853f1c1c09585310d460642115d27b05f5008e543802305e2008c14f872717dd008e1798a850a62434c5478a91061a29fc1158a8305e62a1454086e514d211fc97084e500450c36179884115090bce5488a8121a64564547422ba1a62a4454782f3150a08ac54042f3861a12ac179430da1a614b454742f185e22a2a14fc29f21a62a0c547882515010bce5408a8305e62a448698a8f104a0a7a179c53115062a042a0877b0cfe460c2b588df108e0b541c482f311d10bc6540868b222a434c5478a8d0dd248d454291c7104a2a0a160c7070256010c25342b3a1a6078c658854518e1078e86988ca828f051c0f14103820653641eb42a98a921372082c7cd0f09036e154852d01b6152c08290aa8047113c33f80228553074c05f40db83a62104330852d01b61b9c37786f119da07dc27282b3188e304465f8549089e59541b1838115d1036e0e9924b1192440c1548bc901b6311a154d24b11a220f4296866121ae0f0429e84a0820b074c05f852d0a6e041492588d11192234c42390c50f424af49a48b74820b074c05f852d0a6e21043b086e70d6a1bbc3788ced055207dc27282ed05d610fc5b281730f0210e447096971869036e2b0962f020a036c1c5816903ee0dfc93842b38ac2036a154c3e519d90a9e1cc8010853f44545464283850621ea14ec45500410a562c787188507079c32f86f3049e0df4172881b103233ec3f787fb06d6240cad18263061e0fe4118893284e7079c41987fb184908963ac822484df42ac84f842520fd0876b459439043a0f7a125c87f0ff65b3cac380c884871914a0893ff288a0d0c1a241df805a077c0d78161087908f61ca836c835751dc667408f8356023c7e041ab837a06ac78c41df805206bc0ef404782564bdc02384a081b71c9cab780da844b0b9c1c68224845f10ac40085e4844b11bc315845b08de569a110cabf2caa31f210ac80d0699084e0b387450785082600b879883fb050c1de41f1871a23fa0f4c58f2cf9078e0698275058107760ee8ad083bf0bac0f841dd817e2a1c0528a98836f314429141b38366077c5d441b3973206cc0ee8b8d03d22dfc0db95fb174907760ee8bab03c607a68698ba9173207a40d9c1b3175507a688a8ba721a62ea45cc882516e1077e0db96b1174906de0db8bab03be491404541df836e2eac1cc8b99036e2eac34690d51746077c5d386110bb242a427381e3a48a2dfa0efc1b7222a2eaa0dbd0d3036e2ea20eed15916e106de5cc81b38a5a06cc3788af516e2162c33f844f171a008c27294148367088c5b841b183fa01c40144125824a00a20d7c351069e00a20d1d58506ed067e18686b082b7056c22041998c6631ba0cad3a10561058eab0849c82b3021c33d415384a60a3c31b8482829b05340be91b0829f3c147ac9035122240020a6c14d072a00420a6d4490512534c956414b8a6a33aa0a4d1851c2243da08cc38f0b2d043e1c782e70e2e1b82084c5a122f61e7a080cf592986429a009c409002503fe1bf800c81ef152c88540f381d20dc2076c38b002103ae3ad8bf281b71d841e740d9871a052a06ac39d0d9501c6381807081931bb413740a38dd61c32008c011074d01e668c82b080cb2414754406389fa13fc014401180120ea2007c079014500261d180650e0e0024554806280130024008800f173e2e5429380c880130e8c00480650e0e036c4f383a12b72)) (q (ReplayFast.packedGroup 6 0x2a7c33b830705b9013e0068381001200947c182771c9a09e400a82fd045a00f41658399073a0e2c15e83950b16003c48d8717009e0b4c54f829b003e28542e88a4307c6052a027c185031a3d843b18edc804b0b2c0278195020e01641ca82a1002a0e641ce838b00120af416982cf0536009202cc29b00b1041e0b6839d063206540278015001a002415081fd00ae290c0c083eb020d05b61ce960e820f017c116803d02a21e9400084a2804b017c116800d05fa00f40a8858b001e1c5c0838ad30f52218c2a588210bda0e1423a8b0d04f231cc2bf8024820f017c0b4816d0f762a7448781071ffe2d241f88ffa82db0034007858b0e2e0bf40a88325040e072c981854b11b643ac0b6892d06de29dc311821882db003417e816d161a09e410cc45f0049081e2c5822d05fa1f643ed87df101e52d41a694110bda2a7c13d4059832a0054006804f05960e641c5800905a60e54150805f03fa3d942108a43031e0644292820707d6015c0ae859f27ba01643fb42078b1608b417e803d02a22b4c3d4886312a6152c41085ed04f231cc1c341fd85420e740048705063101660cd8058832b0a840048d130596026e2da82d32a4a00ac04d842102734a1409c40018fbe1ec417e8277000202c2027c015001a0e7414d8fc5009e0b4c15081951d3606841038f1b011a055c0ae8ee303fa3f8c01d82ff020e46ac0d4811d1fce3fa426a8b491662455488f421580de249a0fec1fd1d35081e0d08f1b235a07f60cd8f6283e717740fb41ef8b2607da0cac0cb05423a6a0b6c00d007a0bf411683851042203c3f087a9069a07bc9be83eb0e56179c2cd861b2d12400a068c00d1f060bf41c288210fc24df4b448f88802b0e740048f93032a05b41508ea903363daca65839d205e00247c980d11cbe0034150809b1d52061406590330afa06047768015060a2c947e840d1873a37240048f93073203440ca816d121e27d4817857d20660a64754819b22723daa0b6cf93206a06a40b640d1873a0024068819585421fca068c39d00123e4c068819503961f5c3dc82a105a63aa49d1819b03523dac81a8107235a2d249428492832b0c4c52189e282db0a84754413b8c9a190c31d81f2812f1c7c5f140598b023a62025c04b0e4646c40b882ef002205b402c83590276009c04b8036830f14041d881e706ed059619e8426829f30149b2825682973e4c7dd811d1f85050e21a854f167a2d0c0558b2c824711142898c8c81a72214069828904b1034e73a906d202e40c47aa8f0116f6414a026c04d00ab00b4008404d828644540a1872b009a0024059805501a6061c2b581231592017478240d3809a00b40694143809a061c004802d0286062c29883990ace0174352414387324f5c205816529ba01342b58ac900ba09ba069c56b1592017481a404d82ca05f40bf804d029d0146212840e809b1cac02894c902ca05f40e78187001200b44c180b300aa07f40ca80d304ea052c39c8489009a3b5479789f305fe4ee410a404d8e721e440598055032a00e44c1804d040e372477681432a9a299c63b8c67206e0ef4816420784ea034c10384431dca0cac1a5937f1021065672c8e371c86244472f414b830e073c0a58055072a0024016805113061caca64819483fb0154004802d00a2260c0c381cf02961caca64817d072a0a241268195826a003c0998ed502363cba09ac345152a0dfc537405182fe073c1cc8051026a018c10c856b042d051e217836306fa0c9a09ac165032901460e7816500a205fc1ca8187057604d49eb887d0816101410f8cdb253d04d61cc805d0ace073ca64817d030e0024016872b00c602cc02a8135028d06560bf817d029f4f5ca6e8a9a829700b40b284c10a3504d600680b3145e08dc0a7402da8e200b203cc56700ba28b2016c079030e0024124839f005a43545f186d70e3e4f5c43e8d2d081608e460a8134805b00240598079030e0924358839f005a4f5c2058d1f066e34b40a592f3000a329a016c35300aa059400480b300f2061c124839f066e06541588a1901be0d6401481a30816347c016814b288e162c1c9800e832b08ec0e780628297174c83390731dee01340fe4135805a56ea08ad0f114860c8203cc1cf022a491412480090d620e7c272813b048208ec1ac80791432068c00685b1288e003c2c5859f072641cc4ed8135029504ee24388a6822b05941a7813b01be13cc014402d943204540ca828f055a00b4a75413b869e05940048249073e0ac40e7861f287204ec60a42598b4a096419642498492073c2094425928210b42128e3e87af1934b35423588e6568c11a42558a62095428e406780ce237a14ec547053902a637c849f07ae02640c680a903c117fe0e681cf0051179612785e4811f023c32345f78cfe04c212cc5a504b1160676385811d8517b62c580a5001d17ae5e695e9178117961c7888322c9178e489924a885710ac46d837f0d7a461c874423583ce20cc3fd84c306d6098c187823507f22aca2efc81d116d10fe2968527087d17761c1837d091d17662a593768baf441c1bd90f08ba74094a268f3c8b9b021c16795be8b971bc43778b0888d707340e7807108d61b7401443bb816e580a1b0c0810e421be427a84fd07765394095836080eb04ac0e681cf098204ac0e68047039e4bc403a45138a7e32aa24bcb7318ea) (q (ReplayFast.packedGroup 6 0x28f4000803c80cb0d4c1534025804a0eba030c55b1851013e1cb809680772a7c1bf838114ed00ae01d83a3009e0ea424296d500560e2c242803b074621a43c183990769017e37c84f508ee1c8ca59928903c20634325402b809e0ea4015838d07a901263af87eb05964e841d28153062e0a22015c02b00920ed43938be2809300ec024877b076d013e02783c9090a00ec1d18461089e149c8dd871b2139013e242804900760e8c1da804f0f0621a48d881690a1d013e1c983d4809300ec1d18555079100ee242803b0a920f2201ec4f9079500ee01e80490a2a00ec1da802b079219fc242847f06e6442c46f8847009e16fc12b872302620f340e984f5295d013e0ba8049807a013c38d8048809f00ec1da802b079219fc1b9910b11b643ac46f883d0b7e095c1d48391090a013c49681930622188c31782510596017c05e8461089e3d9c16287f10f6202c487e84310a4a0f04b15405f91be211c01d83b5079219fc4748484809f00ec1da83c90cfe0dcc88588e10f4223748f688df108e1c5c2e483a90722121447480bb033606b419a820b009e1934320841f07ae00048c5404f890a0f24227803b217a14942c3403d80760ed4015847f079219fc1b987170726442c24288df11ba211c8f6803d0a4619343208461089e3dd44749065017606b40008395056a172442d403d80760ed41e4867f06e6442c46f8847005612140ba85bf04ae05bc09883cd12b24414283403b931a00ae1ea803b076a4b8c24283a9222a00ac12b403b8076013c01e877b00b34bcc23c85310256147456e8173040615ac466404f807a0e4c1ec855d0ef604cc38e8509071210e4171804f07420d2429088dd11b647b442790eb066242c419d8339041a00ec23c848510820ea4274825502d213940c987d50e2a12f412881c908e211cc1e88794809f00f439083d908721be41c9855d0eae04cc38e868901e2013c01d846d08360164ac58a370b9e17441e793bd079a017c419884f098612f418884e5059609fc24f96670131017e2ae869e80b310e417183930aba082c85891ed0d3d013e34482e302661c74027820b21622004403897f10a60f3c4b284be809f1c8438e8a370b9e0f3c1e6897f0db100f61c983d90aba095c01e843911fe47b446e814e807b095c97985be80770f641d18a1107520e4c2ae877b02660e545d6856d1e7500e60b484e880570dcc173838d06be0f64099802b03560e8c1e48461089e14c416a83991e6d00c61c681330fd61dc405d820b0386136455a402b871a1514237893d02d61cba012c0010021007e1bb85b308e9005e3418163002100560f981ee800702440ba871b04c10006150802500be0004001829b002a00341ce80090596290c00f815f002e35ec6d48d291c32032c10a401f82ba458c4638030802f000411f839d0596000c52187890b360b4c012829b002a002400f8edd1dca3bfc0cd81a9044e3b5c78291ad2356134c26a808d09563bec59883f122aa186478385b90e62005c44785ee803f00240018a43002a057c01282d305960a8c14b802b000208fc1ce8789072a017c14d803b003e3eec7ff819b0352089c7bc90a7235a46ac26984d5011a12ac8448b3122aa186485483f30411007e00682ff0076290c0af805f023a007c01c82271eca1eec80191ab09aa169c2d4857280730bfc037859c803f00ec0af8f890296089c2d5801f1f5500ae06580cf1a263ee4a92802b027100960008003053608fc00a800d073a002474c8d0f05963a7c0a8822714861e2473e82ff00723b1c012809b1a2500e638180ee806300c4aa240258076017c08e8ecf0b563adc00fc3f70b39000e16582d308c2002400f82a11a26017c14d82d1002a3384000823f073a000c78c8e871c863c947a88039044e00946c8844f014d00961f583fb07fa0fd40148f53157a3d0c0b085ab0eed000e004801f0542344c02f829b072a0b4c168801519c2000411f800d073a00940018e4d1f123a647dc8373001e00e404f822705ea284c3d38edd07d60492012c05f034238c40328e9f1d8600e41b9800f044e0bd43d3845f23b1007e073800905420c7c2104001802a00341ce8009004a3e0c17e822d009e3b7400080591e3203d49fe800385362852000c009004a0e741cc80150596007c034806d000239340738061001a3e0c17e803d1af63eec0a583fb07e23ee47d794bf0276000c8924059803e0fac0ae8056809f013c0048025073a0e6400a82cb003e01a403680011c9a06041508420809f0024012839d07320054165801f00d201b40008e4d01ce01841f5800d1f060bf401e94e102ae00a41238fc302960fcc2658fae80033e0c116800d05fa09dc000880d069a03441af94130bd9007e0048025073a007c18c9689009e290c50a404f803e0094004800d073a0c647c196891f12005411682fd009e0d1c5218ce0809f074440587e7041d007e00a800d001200947c182fd05960e641ce838b057a013c1b68a7d14d2034438b835f0bda07bc1698a770caa007c2e8874f073a002416882cf0536121c9748a14809f005400480251f06003417e82cb07320e7413c826d009e0a8474c839506ee0de438b838b057a0b4c23a827b053616cc33b801f142a22d42e881b50e9e243c7e0404f809e00341c08009004a3e0c13c82cb07320a8474c80cf072a0af42c5800f05a6) (ReplayFast.packedGroup 6 0xbbc8d8825d045a053497981cf0346507c8d8817d02fe05ec12e82270e5605d4971835914aa034a027c38b009e073c0d1822f04760042117c2ef23620974116d50f056d013e17791b125e609740274215a5c621042b4404f874a171c02741a58ace023a027c04f074905762bd82148247008c1c983b081cb1a44059404f809e0ada068c06d244501461408a1b034a0142067d4e1050d02c62a8816b08de1c3c173822502660e3422e8801109a12ea015c0d1019e00a200bc399002e048c393871f0dae1b1c23c85310256505450b82b906aa4cb200bc1230e4e1c7c3638479016214c400b802b009a59dc072815c8057080c1d54017802e00ac7318462843f14c423c82e905d604aca76872900f50576a778639083a00240ae42058e161c445b5405d80ba159c10f8204844f1edc1bd92cc81bb4bcc06e422180da492a0bcc3a708b253fc1df853b0ad2427a050c0a1238a05e210fc93718a5087638380ee84372fdc5d08c0315a1066699b82892c460662065c0cb055d08662d680be842b10a429f83a6841f593c44b420d840607f41d2420988f2505456494ef09d2131c174410ba82a14c409581ab009a042a103c70708f214c409580db142e15ac42841ab86a61c1c002932d03561b5c008889500b103761ca82cb047a43640b880dd0189048623c825480871234021812106ce127a001d6a30005050e3468142802f005c001420385a6000a100c2d7000507f6235800283e70d8400141ef8952000a0f6c3bb000503ce0798002836306c400141b7836e000a0cfc19f0005077e2a68002807700ec00141d789da000a0e8c1d70005072e63180028387324400141b5a392000a0d6c49b000506ae25b8002835332540014195943a000a015c02b00050636a85800283031dac00141779862000a0b6d4650005058e6cc800282c3580c001415f969e000a0aecbd50005056622b800282af1a342d0405380a6000a0a9cbaf000505463468c66829f0be4001414bad1a000a09dcc3f00050206040800282731a343c94125aa9a000a091cbef000504768fe800282374e3400141138962000a087d579000501de03b8002821b16bc0014107a42e000a07ac2df000503c64b9800281cf17cc00140df8c0a000a068c5fd0005033e2fd8002819b17e400140cb8d42000a05ec685000502c63418002814f1a04001409f8cd6000a04dc66700050266306800281271abc00140718d56000a037c6b1000501b637486f103ed01a62b486cc80cb0b8436789492b96154a030d3a102a501661cf804d0e95015e1af85ec806b00d40ef404f848a0562024c0cd112d00ee046807080570b4c60b4003801a00ac027837f00ae2cf4001853f0056013c1af803b00920dfc0b592d9168e19bc0f640578006013c0b5850300560dcc02c96550cc2015c64b849725b1015e0278049000600ac294805700561d9c88a817680b3013c024802b0702000c56596d510d2445446981772495015e46491b522064bd2024c02b009e0e041bf800302d601242818b5915ca595465e812325b1013e01580030a56015c02c80070056013c12b86e9000646c40b480690ece23248da919880b3015c0248c0d195600ac02c931d00050166024802b0de205dc8608b5880af000c281849680930dcc0018557264600aa018d289102a1494089400380ae01940368bf10092315c1b9800304ae00ac1c6805900c204cc3748c03045e2b2c59e829f02d200c2036c02b0a5a0164230804906e614c416a96a11832427202bc06500b2000c12b804906e600ac5cd8057026614b429882d51ead019642080598092313c001825718ea00ac4128c2080af000c12b804906e62f5c0528c6a8007015c001806480af445402b8bf100ca18c460683732692236c8e18049005601649378b0c80af0dcc6538065009200ac02b84e902d201bc975837f00d901be02480650056015c330886111aa5034036c05916b1015e02b804906e6019401580590ee62cf202bcca700ca012401584e902d20414870805700b200ea02bc37300ca01242748105216a236c8e191ab00ae15ac032853100560dcc024852d26ce3d540998c5e80af19bc06086c900ca11e4024825509fe018c02b80b7266d019663a802b00de4c9c3958049189e1514037806d00ca32342b38373260623748f6809321822f92049c373072600ac0248c4f02661c74173842b156a0cc459982270236086c0958ed280cb00ac0278be506fe0194599406f8df201246278373119243149818c8d0ebe1c7c3bc856509710126015806f01322ccc37883730092323463a928726050126049806f255a46c4086839505de05c412e837301322ccc171802b012e1a2c63a82571466462c2e6871121920124100821d157e174433183830d5a118436982a51fa90266979809380de026404d802b17ca0e0455f837f166604ac0fc875f0e4e125417682eb00931c9c23b83990fd61dc402480df043e073496680930051026e037809918ea2f941b9838d073211843699038813301bc5f282c900de13d437c8c8d08ee0dcc015877316664b8402385250782043c1c083530442340c32c406f90820dcc23f806f0e461be427a87470a62228c1ab8a43061101be4c68257173600ac230806f014a19745e3406f80564a4c621406da27600aa030c54500c101a6330802a807b1c8c37b80110e96)))) (q (q (ReplayFast.packedGroup 6 0x2fc374800718ba2e8438e8bf710ba08940f88c7b100243ac01c92ea80bf001cb144027800e009c5a1805f01ba0f14006405f800e03fc5fb4027800e02fc0088cf7001a001c4ca837f16c62f4419e885d0e1645cc40188dc8003023c0d580970396031400080270bea288402f80070cee030436480630052073401785250a6224e40a182910ef9017e062866f016e320a013c0c50182017c16c8487004d017e0088723018a030433786f7288e320c0fa80b7090e1d1ca9c805e80f711e403d4001800e000462e8b43018a19bc0e586f70bea30bca7f8ac5194a0f4c0088bf706fe0394822852507cd000606a80c50cde072c37b8841000e11fc3b0872316862fdc1bf80e50a4a074c42e94ff158a0784000903881cb001c1bf86f10caa1dbc4688c83107a02b46578c2e81ab001c5a186f1018a19bc0e5865518f6038420c80dd17ee0dfc3b788d10596320c41e92c500bd03160088007018a2d0c56881cb17ee0354a13886105b50386003814881ab001c42e40c5800e03140e586770022167c06a86f110ba553a06aca7314ba2c1a062c0230022001c0e58ba10cee00fc5b1407b80f60952058c33701aa1d3a04bc1ab011e301c0d980970162001c64e808f024a099c00e801117d902c600381ab0366327459d80b1011d025e0038097193a2cec0478c072c8202c63b9852517da02442c24097800e3274025838f17d9023e29e8007011e4bcc2d681ab017d023e003808f000e10a40588677018a00440038429080e167c04b40c5800e0f9433786f7112e10a40588677261a237c6418893107a19bc05680d3118902c600381cb011f004410c408b800e02fc42085ac80c3120c44b84350aea14f420180330e2e1634379846f0d822cfc2324033800e078a00bc12b25e2189a00ac52d2b364932003c007002e0652003c00d000a01849719115002a4b8c0198007011e022c2cf4007a5c62634191859f25c600cc3748c59119246d4b6a80068117022c46987a125c600cc29684590a8a5ab2047c13507060e04581408ba5c649340194079a5d201e406a8167016201340478001018901e606a8167016201ec026808b0df213f439f874506b24ba40dd801b01c201e2062c07b01160f0ca6e8078816301ec045856c80f7013403d8213004901eea7f80b10902022c082807a8163022c2748173009a0094a6182b9009a084c0b394dd018a02c206ac04d004902c655e82f701aa039204bc20f0659016692588c922062344449883d08b214b432a838d227e0b3497586290c5e13442f18059086502363aa846f0e3a1f74600405984664c2a027c3ed07be10a427383dd084e02c41d38055009e0dda02ad6550215013e0f8958f073500f60278059006605e401e805908b200cc1df94ff0a92427c02a81cf00120014115837707da0234a87817d001a06642c5408d8ec253bc3268641122a0ad44c3815b02ca40b202ac5310add00f601e81c509ca016422c803307ba1d6c27885350cae00341df84e329fe105c704800900aa02cc1c582a90a9221d443788471126226cb6587cf08a604c439a83650382109c1f9812f058500f602784f500b2116401983ed001a0014012858b050a4ed4453815121421b742f08500804f1c8c37b803d0e8e1824013404f806601641ef804f0566109c1ee838d0e3a0b9c0028377011a139409083a702925b54112850d10ca0c04401408d806600141bb805905660f7c213813307ba0e3438e845909e214d432b808d100a20044038893055643ac3d088532daa509c2c484bd074e07240e384e902d2064c31484d10d2608cc1f99262811b00cc002837705660f7c213813307ba0e3438e82e7066202341d38149044a0c04286408d80660f7c2138133056613a42b58100809f109c1f6804f000a139c404837711860e6a02cc0330851013e1ee8427071a0fb400288ff06ed00ce02c8407112e49140ca804f29fe00cca2784028067225c201813329fe022c0ab93731f7204fc019813d011a0f8418a91ab112e100c09983e50ab6025c7bb855b0ebe23b40cd87870452341c75c8779108a12b437380ea812f3d3c8d59373062a3dd47da819b1d8101660ca804f248a022c04b833f10ae04cc02c848f09ce055ea7f8156812f53fc02c8195248a013c04b853105aa3d420abcf4b23564dcc18a8f731f62066c75e4097809e022c84b812d009e0e6404b84cd071a419a04bc15709ce0fba02cc71f032a4914045809729fe14c437c80590add0656922819c824b02f40ca812503ae449a030c68b07320b2c030933482af0e340998f36819b1be429884790ec21c8406681f30e8d01ee0ab8a2c806b06ac05f812b0e0e149421f941508f2036c15c84a7142e082410383c7006a01ea0d2d4ff01a6419a0d1c9df0e8d05ee0e280d30b1105c620484a482af19c42b5414d99c631ea069c45902ad01a6b0c8bf680bb42e4217839108d24d9461d404f802e116400b804f000a158a027c01725c6108c0ab837f0caa445417a80d1119e47b405f8531073258bcaf681f1158d00461ca91b1009e0044883926101a9013e02591b101ba0eac0be8e670166003413a817502fe0964837404b84ba0e2c02585d70021012e02782cf00124bcc1c592e300224ab48d882ef0dae05d40b8804b114e01a40d2404ba36205d400482d125c6012c930805c809f08541c5804f0756) (q (ReplayFast.packedGroup 6 0xe0c37882f50a5a113c87e8e1d0ab2435c27281c721960f041fb8033182220945ee80350c3a00c201ac00700220cf45b54031800e0e0c331894900621c0c5ff4033815e105c87788d1107a198c4fe8893108e232400883830eaa00cc34a86790bb61fb41e685d104d6328c8c7842e8067001c00889a305ea072c30e8bff016626f44a4402f8a5a1bc42a586e52aba4af45b0401d800e00040058011003a152437882f50a5a1984111858b154a1dbc4688847005e23a43148cb512c500be2a4802f034e1562017c52d0de219843b788c922061524938819b0ab1009e15e831d040500760038a930dca2aba005c661000214b437882f505960494b2e88d1107a211c0058019a1fa152411480ad01760662005c6f10002492c46490c500161b94981801116c1002e00380010de22abc5bc8011179a0dfc02c81248003002c0258019017e000401a86ef005e316446788c90ff6431400e855726c90076003800b0032037497980bf006a00045d08b4315a2017c288400b800e00bc00e8bf7001600d200cc001006a1bbc0198203005e0074013859b0b1a1cac0d586f901ea00445838b63132a165c0468bd108ee1c8c00c86df0ce2277c0548065153100d600e8011080d00ce003801d0022101c5fb802f004e02ac8ac85ea805f009c00e801117bd00760038027000216341af802f05ce00cc63d848300c61bbc05f80351576093c1c0801d1dea11942928819035611b437c8273165900d609280070002009c01984830dde00bc63d838f06be018cb208773006a2cb2019c007004e00cc214800102d6295496c405583860d440794033800e00bc173835f004e15e4000858d014a0e3c38b80bf035600cc37780550b3e016cb4981ab06be167c00086ef0df200bc1738b15154e0afc45094270daa1494613405b91ba236c8f390eb267214141b4405580660004377802f071e14acb2081248067001c01780a5017e06ac21a8717071e009c2bc800100660f942bd969311be2374423807d024a11bc34a8403079a15a44784033805e029405f81ab086a1be41c7835f004e00042cd832d0b3e0afc3918060805f225c013802f171645645b7402f800e2e82013c001004e00bc02d865f0066225c4aa80b88067009c02d824f00660d7c01782f50b3e0b9400086f300aa11e429886f904e620648ef405b800e00cc013835f005e0bd42cf80010de60cb45688bf9004500be0038055006600bc013835f0356167c5798b43164229cc2f28b1480ab001c019802f004e0d7c02a810b19ed0156003808b004e0d7c01981dd0702000432f80bf0dd600bc17a82e503ce016c41987fb0986032413180d10e5a2df44aa805480b7197c039405583ce093c32f82e511a2233c3f78235115501260038120806700cc0028033005e080c04f8b830a6200e410b4033824a001c01780270002012405f800d00660dfc5a1805b07224022019c007000217843758653085210d40198b0b00ce58da024c02f008b001c03d402f88fe009c1af87610002166c298802f0e461b7c27a86f9149e50540d1402f800e009c1af808b005e03fc67b402f895600bc000808b017e1bac298847f0b361c1c970812b09e6129ca128007000a009c1af87610226086a017c0070002022c32d802706be217405f86eb0a621d8438580a512a225545b780550cfe080c9508a25009233dc04f8b830412085c28c8112804f001c000859b004e02fc04584790a6221041028bf7130a260402284ab10ba01a446e887f00aa00bc38392e10256139427b84f310a21ccc05184b3098e17440c6842e805f001c013884117ee022c05f804516c633dc19e8995005d015600380bf000200141218cf6808b001c013884117ee022c05f8001008a001467b81050251011629880450072074410b4045800e009c4208b6317ee0004045865b017e1ba408581050b3e557201cc0070ad5009e420800716c6009c17182f517ee000401c86f908f214c4092859f15320fa4b254039800e2d8c5fb8001080e00e4298872b05ba237c67d89b707820d5c00c80788073001c5b1802705c62fdc38b8001080e1bbc2cd885d008a0b74aa7852511ba0bf437c91ed06624d540968bd10e4613d40a2402783562c1a005d159178100060038001017e002c0088c3c8017001c0478001017e1ba401380052caa080c97981dd0072198c006811b016609a41c0842f00162174104807f233d002e00292f30406046c21786e9000e04ac979870310ba467caf58525082a1ca403f876108f233b402a817324ba131c005407fa5e6165a031c007029a2f7a014c03b005100e60039655007202fa013c007011e000405f86e9004e2e845a1801117ee0dfc03182650cc22174aec82e3067a1c443fd91ed01920c2c19881eb065d018e0138011017e001c01cc6e90435009e003802719ee2bcc42086351659009e00380bf0e161ba4013835f06fe0b9442e954a804f009c05f8011132a2d8c19e802f800e26044c28b630e1612ac374885d178201a433f855f11be23746958c6d108e47b443f83ff08a601fc1a0832e804f001c05f86e9004e004467b89950072167c1bf81fd17ee2d8c5e8833d2c7e2f7c298802f09ca34b41cd820d11720e2c3ff93548073001c0088cf7004e026c38180bf0072018c5b1824b119e4332031c6e9014a2df43309649244500e6003801119ee) (ReplayFast.packedGroup 6 0x1404580870e22019c19e86f305c601b432f858d017202bc28888bf10861ff43fc85d10bd217543f787ff220601cc08e820b06660cbc025807b00121d6c127894501fa1eb413e95a303aa0b1c1d980950f2d002e07580b7003200cc045806d00ce021c28887f90ffe002c0f8807a803300640348841017d00ce05b80eb003201a4033806d007a00cc3ad8041908201ea01ec6f301160b8c23685310df22104139807b1032093c8ef403381161c7425586f305c616343d7945119f61fe426182630ba202c200cc08b0e3a019c37982e300da197c2c6875908de514436287f91012006404386f9005e431c3908073052a0002017c011017d006628880bf0017012c47f400980ce01ec03680bf258500160028019002200f2002c0110012006400280bf00190026002800904ca002a004c019002203040198001005e02ac03180d70012023c29f816b01a2177cb6a841925b218a4433851f0cde0102004c009059611fc3b087230df214c427a8ced023e4a8c3a393eb03c100ce01980190146011400880a8808b1bc40198019012600041bf8058806700bc03c84ab0caa00640048001008a1d9c46491b5218a0044019925f01e60dfc02c808c806712ac0048001008a497c0194079801200643788005095601e4022808e80f3000437780050de20064020866f0d6e195429c8459198e02b46414033803200140474019806600640044033800201ac38088df11262704048807900661d3c004409180120004035870111be224c019942b0ba233a2019c03300d7012c2dd40338002152c0d2839f29fe034c84f806b00660412041c4b5095e58cc1a14031958245645554021803e509cb67885680130004a7f8459022a00c40418091007a152c84f803900d6040481680ed001202cc11884ab0002152c06a84590cae1c0401088df11c2211c3d0817b02aa0ffc39885610a8212642299360820353fc0008459006204540488083007a152c84f806b1c1a0e7c8338391020212d42478f510212142c38182f280d700e4000856f09920bdc9d084c5032d00c6000845929fe01ac018810596a2290c08240319f72045428a8517213e00c487d4105820a3ee2035c009031605fc0c480b31ce23ddc77e800d012a241c34787b300d61f049d74115812e031484f41059eee063c0cd93a11d85040606a81bd072206e425a848f082e114422388491315014e383812b08f2285cb2a84a7284a00143b08112809f014c0f74007800e013a07fc007024503e6003815c81e7001c09c401f800e007a075c007030d01d6003807481cb001c0824047800e011a06dc0070f99035e00380d681ab001c27140d1800e112a064c0070b6d03160038a548183001c30e40bf800e162a05dc0070af102e60038534816f001c28040af800e13c2055c00715fd02a60038bdc8147001c59540a1800e2f3204fc007182102660038566812f001c2b44093800e2e22047c007167102360038b968117001c2134087800e0fb203fc00707bd01ee00383dc80e7001c1ed4071800e0efa036c007076101a600383a680cf001c1bb4065800e2c72031c007162501860038a7c80bf001c574405b800e2aba02bc007157101060038b4c807f118c37c8170806b0264a26874e806305d40b780a0804f04ac085853101b5003e00380bd04060064000854b00220494007800d0a5a009c038809b0062236c8ba91c3249a4ad4103859480634d2401183810061009e000854b001e19842968707024a080c05e80190022174401a844d2c86009c731811b071601744a688df11c220f43d0858309ca00fca0a8570807f001c86b83c1008d00d6000852d001a080c059854b012618dc04d80350cfe197422788af16ca427c2ec8033038a2d442858024806b16443a982710b3100ce0039138804f049433080010a96003c296800d040602cc00c84112c86449c04381cf01c6398c30b8163071603e44a68c730d7e045472b83ad084206ec28a8ac0801f007400c81f7024a080c000854b0022003c08d924f00b9003e003801d003207dc385806d002200043308027001e015c535400f803a0044000801900da003c0fb40278a9655742708aee801f19842a5852d0cba003caae8aee803300042a58011003a00640e581ab024a009c296800f22762324862804126922bb2007c6610a960e0400785cb26f1009e0008a6d04ce1bbc1114019800a00042968001006613ec47087a111b6470c46f8893108e20f43598391003a009c32a87670dce00645388a6d008a0a7439184f521bd006633b80010a960b2c2b184372856134400c85870b0608cc48f81c703920ffc93140338002007432a8011160235d4019852d04222702013c027000219dc01f86550a96004400e8141005e0c6c41e8893063a09d46574033960a19c4022402f8a5a0002013c0010cee00fc2a58011003a009c21787130a5a24ea013c677007e152c00886890e4200bc46f88dd11b62384423889323da470c3d086a902821b9c35a86b908aa2ac42e8958b253e082c1e68449004e0e4c4118335066e0684b1c874c805f19dc01f854b00224d24013c00515d90076000801d005e009a018cb6113162d9a017d0ef1192431446987a111a2211c1c18663002200ba013c007002200743788027179a300c5bc4027800e000400e90ef11a2224c33180270a922324881883d0022))) (q (ReplayFast.packedGroup 6 0x36c06285490a9611fc05081b702fe05f4006917707021e4402d400b800a000c007800b002207140038001001a0e04050809f089e0052005c005017a00140e7800b02da590c087400b800a00440e781cd038a001c10180030002004c226800a8027001403781ad0056099c9b3800b1192113c862805d00b5002e29680150b0e2a8402f887110de0e448e190c524961ad43c04007800a080c009806f000e03d437c80ef001613d40268003000200941ac852d003600e45314013800e13d402680128017001c27a804d0016004e3a2802480170014101814b00de002c003849109ea039407a810d009a06ac001802502260ee4a30801d001e2214030400b8a624e5c003c00700460122003c0050df2080c00381db001607340e79677033e102403b400b800a001c10180010016004c04b81be8027001437c80f5010a135c06381810002038c0748097018a15dc440848b0186033c7668f971e2e2e7476d400b800a001c0ed8001045602640df8463007e00d40c1809c800f000400f80050df2080c0e681cf033e0564009807680070014001800b0df203d40038001002216ec3c188690eea11ecb6a846d067e1c8c27a81df112a19c4217835b0ba214ca001c00500161be4001801701f2001c1b884cf0726004421e81cb024a0c34191835d057e0464390843a8017002c00b80110191002e00b80f9004200040018005000e1e0c434850f2daa1dd435d86b7107e080c008847508b6110424780b3001a002c3b488dd10fe00a419e88568053001410180b3051a1cdc2e884eb01e20ef43289428804301ac003401f812e11f2001c005040604ac00f8021039a073c03a85ff035e01bc09d81f9063206c489b951f00050086002800103564bcc00b80c9000e16ec3c1886901f2009419b80552daa1dd428788570d761b0c0b488a50b8a2374a178420803f00140a980470812103403740178ec2001c000884108f214c40108023002e1c1c095941500a6170450b821d089e007c01681af032e4e5407482f6803f00142988053282a04ac101932d0632009436b821f0eee51c403740178042008c4208017003d008e00285310e461be40ef889509ea22042e18302804300144208017000e1d5c000802103560dd41bc812508ea150c1b6838f049e0334257846706c619fc0f440219082005c00f853100a6042a00bc841000a00843958001000e152c10180170b76008c27788572c66218414188e30366148408d84dc8047001c13282f50046206446e930d0105008e00280070b7600042a5802311b643aca1381cb000a213c8f6883305c6001c2dd82f3098617440178671067e42c41058029020e10ba014c5d1066e1d3c27280070e2e0cac2dc84bd005100be1719355005319c419f4023800a47b43fd82e3000e1c5c2dd80010a96099417a80f70a4219cc0bb8023065e082c083814704c60bc2011c0050002001c07b867302ee152c2dd8521261a1c5c3fd883305c61cac3ab833b0672008c17d86f303ce01f4261836b061e0fe407d85f110da045a011c37d0969008600b8005040600440028001000e152c17a85bb0016237446d91ed10fe43aca13848f10ae1c2c010833d05c60cbc2e8820b00de04ec0a594ef2a76000a00bc0290032001400380230002005c2a59303064e237c0408847079a17dc1a14029803212740038023014a21041944019800a049200bc02305c60004003854b01fe148446e91ed11be211c1a18023000e000430989f70689002e003936523661262004c4a503b61282003c0050012072c008800b000e0022005c0050406021c004800b0782006408d807280170014008807b00121c0c101800b00da026c04581a902be45bc06f814f0bfe005c0da8003272a00a403480d9000100a600284770ec214c495180cb1a1203bc028812b098e040a00bc00500121c0c005815f013645bc008807b00da022c12f825b03b20b0400b80008033001404587110012026c00c85d101e10066002858f002201ec05e8029001601b43328019001200cc038867d2b2a463c40d883b006e00bc3268005017a002c03686650012026c045800121ae149407084db052500de00281cd039e00ec23181ac8067002c036824f002201ea017c0050052002c03686650b1e0064101808b00e219f4aca90cf1036221c2de820b036a000c008838b00f6509c496806702d21712014c41700e100663ad80410175002e00280090136094c005801908ee1c0c10195a502c207b414580b503f600a427b8127102a010c1e38185006e04dc08886d72282137a00cc0050012029c073816c8017002400580dd000d002e00281ca80130014092800900da022c000800b25e601ec00bc53101b201a2005c00500da002400580b7010e1bac04587110cbe0064095932d005e005c31383190802139443e81e5226e0f0408e85a300e633ec2ea95d68033021c1a783510dd6022c388870702564bcc03d802f005a0064a738196805f04ac979807b0e0e022ca0a92db00d2089403f4019800a163438886eb066e1d6c17380191032197c272802d032e06440b4892d07161cdc46088bb19f622b423684a7142e0f0404492810ba2013a00cc87f23ce11b48db400b83560026005807f0012006419b8894803302dc00c808b00ce0b8c03685d1005e210a00cc009001619c403f4009801601fc07580b7005e) (q (ReplayFast.packedGroup 3 0xe2cb6188db2386088400a8aa10cc635d40138be6802b00141a882030a5a080495a81ff17f5004e004800f0016000c0008005040614b4330852f18e5002600780030002004c37480150e0e4bcc00b80a10a5a492c94b88d309ca20fc33090d702560f040044017802a00343838013001e000c00083810032016c09586e90a5a19849258825252e234402b84e5107a2a2440a4015802200140068125017d004e0038003002607dc006837f0706027c06e805e80270014003800325e6003404f8381024a017a007c00d0002152c00085490006006402d83810706028497980648017001410180030002073c008800b0a6e) (ReplayFast.packedGroup 2 0x14101800b07560004001800f0012001c1c5924f26c9001e00280110012003c00580070406000c00083ab001a0e2c1bf838103ee005446d91c300264d9c018894d2caa19b200ad6c3216a2dd2009c005000e0044001800d06fe07dc0928026802300140048013000e00445e4800b0406000c00083ab004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36341 : (runProg 6 (evenMask 217) (s36341,get4 s36341 0) p36341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h64 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R (R Z7631 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z911,(R Z4654 u112 112),Z911,Z911⟩,⟨(R u68 Z1848 68),Z5577,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2701,Z6661,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z166 68),Z3780,(R (R Z7817 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1105,(R (R Z5091 u91 91) u103 103),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z5826,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),Z6905,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4169,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1301,(R Z5329 u103 103),Z1301,Z1301⟩,⟨(R Z2293 u112 112),Z6042,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 Z2979 121),Z7167,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4393 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1509,(R Z5476 u91 91),Z1509,Z1509⟩,⟨Z2472,Z6358,Z2472,Z2472⟩,⟨(R Z3234 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3601,(R Z7695 u94 94),(R u65 Z23 65)⟩,⟨Z970,Z4678,Z970,Z970⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5728 u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2724 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R (R Z7842 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u87 Z1163 87),Z5112,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u106 Z2184 106),(R Z5844 u112 112),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2897,Z6976,Z2897,Z2897⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4272 u103 103),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1339 u94 94),(R Z5383 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2346,Z6150,Z2346,Z2346⟩,⟨(R u121 Z3027 121),Z7221,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4418,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1640 96),(R (R Z5493 u91 91) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2582,Z6434,Z2582,Z2582⟩,⟨Z3337,Z7458,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3680,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z4708,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1988,(R Z5748 u103 103),Z1988,Z1988⟩,⟨(R u117 Z2744 117),Z6760,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z304 u23 23),Z3862,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1198,Z5169,Z1198,Z1198⟩,⟨Z2216,Z5862,Z2216,Z2216⟩,⟨(R u57 Z2927 57),Z7024,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,Z4310,Z546,Z546⟩,⟨Z1404,(R Z5401 u112 112),Z1404,Z1404⟩,⟨Z2406,Z6226,Z2406,Z2406⟩,⟨Z3093,Z7268,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z728 15),(R Z4542 u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R (R Z5535 u103 103) u112 112),Z1712,Z1712⟩,⟨Z2645,Z6514,Z2645,Z2645⟩,⟨Z3415,(R (R Z7487 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3733,Z7782,(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),Z4729,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z5805,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R Z6839 u94 94),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,Z5187,Z1235,Z1235⟩,⟨Z2240,Z5978,Z2240,Z2240⟩,⟨(R u121 Z2943 121),Z7092,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4353 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R (R Z5420 u91 91) u103 103),Z1450,Z1450⟩,⟨Z2439,Z6302,Z2439,Z2439⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7306 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4622 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u103 103),Z5560,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2677,(R (R Z6600 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3491,(R (R Z7556 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R Z7649 u94 94),(R u1 Z10 1)⟩,⟨Z916,(R Z4661 u112 112),Z916,Z916⟩,⟨(R u68 Z1857 68),Z5581,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,(R (R Z6669 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z170 68),Z3787,(R (R Z7826 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),(R Z5096 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2163 106),Z5832,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6917,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4176,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,Z5334,Z1310,Z1310⟩,⟨Z2313,Z6078,Z2313,Z2313⟩,⟨Z2999,Z7173,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z691 78),Z4398,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5480 u91 91),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2479 u64 64),Z6382,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3257,(R (R Z7422 u64 64) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7714,(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z4686,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u38 Z1939 38),(R (R Z5734 u103 103) u112 112),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 Z2729 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3831,(R (R Z7848 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u87 Z1172 87),(R Z5142 u103 103),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u106 Z2188 106),(R Z5848 u112 112),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2906 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u106 Z482 106),Z4290,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1347,Z5388,Z1347,Z1347⟩,⟨Z2351,(R (R Z6168 u64 64) u128 128),Z2351,Z2351⟩,⟨(R u121 Z3039 121),(R (R Z7237 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4520 u103 103),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5497 u91 91),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2601,(R (R Z6448 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3353,Z7466,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R (R (R Z7753 u64 64) u94 94) u128 128),Z88⟩,⟨(R u68 Z1016 68),Z4714,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2002,(R Z5752 u103 103),Z2002,Z2002⟩,⟨(R u117 Z2749 117),Z6787,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R Z5173 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R u121 Z2931 121),Z7031,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4334 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1418,Z5405,Z1418,Z1418⟩,⟨(R u15 Z2410 15),Z6250,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3100 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4548 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z1752 106),(R Z5539 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2661,(R (R Z6532 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3422,(R (R Z7511 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,Z7787,(R u4 Z154 4)⟩,⟨Z1078,(R Z5073 u91 91),Z1078,Z1078⟩,⟨(R (R Z2081 u103 103) u112 112),Z5812,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u117 Z2781 117),Z6860,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4126,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z5191,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,Z5994,Z2259,Z2259⟩,⟨(R u57 Z2947 57),Z7119,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R Z4360 u91 91),Z599,Z599⟩,⟨Z1470,(R Z5429 u91 91),Z1470,Z1470⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6318,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R Z3180 u64 64),(R (R Z7342 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z885,Z4629,Z885,Z885⟩,⟨(R Z1817 u103 103),Z5564,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,(R (R Z6626 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3505,(R (R Z7566 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,(R (R Z7672 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z940 u23 23),(R Z4665 u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1863 68),Z5585,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2713,Z6677,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z174 68),Z3797,(R (R Z7832 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),(R Z5101 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2173 106),Z5836,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4184,Z436,Z436⟩,⟨Z1316,Z5338,Z1316,Z1316⟩,⟨Z2320,Z6110,Z2320,Z2320⟩,⟨(R u57 Z3003 57),Z7191,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4406,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u15 Z1569 15),(R Z5484 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6400 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3261 u128 128),Z7442,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7727,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u38 Z1947 38),(R Z5738 u103 103),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u53 Z2736 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3839,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1176 87),(R Z5158 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2194,(R Z5852 u112 112),Z2194,Z2194⟩,⟨(R Z2910 u128 128),Z7006,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z505 15),Z4294,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1364,Z5392,Z1364,Z1364⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6190,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3072,(R Z7251 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4528 u103 103) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u1 Z1663 1),(R Z5501 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z6484,Z2608,Z2608⟩,⟨Z3373,Z7474,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3721,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z4720,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u38 Z2033 38),Z5793,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2753,Z6799,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5177 u112 112),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2230,Z5872,Z2230,Z2230⟩,⟨(R u121 Z2935 121),Z7047,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4341 u91 91) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1432 96),Z5409,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2414 15),Z6266,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3104 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4594 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5552 u112 112),Z1773,Z1773⟩,⟨Z2666,(R Z6550 u94 94),Z2666,Z2666⟩,⟨Z3463,(R (R Z7521 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3759,(R (R Z7795 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1087,Z5080,Z1087,Z1087⟩,⟨(R u57 Z2097 57),Z5816,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2788 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z384,(R Z4146 u103 103),Z384,Z384⟩,⟨(R u121 Z1280 121),(R Z5319 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u42 42),Z6014,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2953 57),(R Z7134 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4366 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1485,(R (R Z5458 u91 91) u103 103),Z1485,Z1485⟩,⟨Z2456,Z6334,Z2456,Z2456⟩,⟨(R Z3205 u128 128),(R (R Z7369 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z892,Z4642,Z892,Z892⟩,⟨(R u4 Z1827 4),(R Z5568 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2691,Z6638,Z2691,Z2691⟩,⟨Z3546,Z7586,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R (R Z7684 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u87 Z944 87),(R Z4672 u112 112),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z5721 u103 103),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2717,(R (R Z6688 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7837,(R u65 Z202 65)⟩,⟨(R u87 Z1158 87),(R Z5108 u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u106 Z2178 106),(R Z5840 u112 112),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2885 u64 64),(R (R Z6945 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4258,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1335 u94 94),(R Z5370 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2336,(R Z6130 u94 94),Z2336,Z2336⟩,⟨(R u57 Z3013 57),(R (R Z7201 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4413,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R (R Z5488 u91 91) u112 112),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6418,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3321,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R Z7735 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4702,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1981,(R Z5743 u103 103),Z1981,Z1981⟩,⟨(R u117 Z2740 117),Z6750,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3858,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u87 Z1180 87),Z5164,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2210,Z5857,Z2210,Z2210⟩,⟨(R u57 Z2918 57),Z7016,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4303,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1396,Z5396,Z1396,Z1396⟩,⟨Z2402,Z6214,Z2402,Z2402⟩,⟨(R Z3077 u64 64),Z7261,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4534 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1698 65),(R Z5506 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6494 u94 94),Z2623,Z2623⟩,⟨Z3382,(R (R Z7478 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),Z4724,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u38 Z2044 38),(R Z5799 u112 112),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u53 Z2757 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1222 96),Z5181,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2236,Z5962,Z2236,Z2236⟩,⟨(R u121 Z2939 121),Z7077,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4346 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1438 96),Z5414,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2418,Z6286,Z2418,Z2418⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7291 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4606,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5556,Z1789,Z1789⟩,⟨Z2671,(R Z6560 u94 94),Z2671,Z2671⟩,⟨Z3470,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,(R (R Z7807 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1094,Z5085,Z1094,Z1094⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5821 u112 112),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2809 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4162 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1294,(R Z5323 u91 91),Z1294,Z1294⟩,⟨Z2276,(R (R Z6026 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4385,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1498 u94 94),(R (R Z5463 u91 91) u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2463,(R (R Z6346 u64 64) u128 128),Z2463,Z2463⟩,⟨(R Z3209 u94 94),(R (R Z7391 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z901,(R Z4649 u112 112),Z901,Z901⟩,⟨(R u4 Z1834 4),Z5572,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2697,(R (R Z6652 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3563,(R (R Z7604 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R (R Z7632 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z913,(R Z4656 u112 112),Z913,Z913⟩,⟨(R u68 Z1851 68),Z5578,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2703,Z6662,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z167 68),Z3782,Z7820,(R u68 Z167 68)⟩,⟨Z1114,(R Z5093 u91 91),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z5828,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2834 117),Z6913,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4170,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,Z5331,Z1302,Z1302⟩,⟨Z2295,Z6054,Z2295,Z2295⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7169 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4394 u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1518,(R Z5477 u91 91),Z1518,Z1518⟩,⟨(R Z2475 u64 64),(R Z6362 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3602,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4682,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z1931 38),(R Z5729 u103 103),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u53 Z2725 53),Z6702,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,Z7844,(R u65 Z213 65)⟩,⟨(R u87 Z1164 87),Z5113,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u106 Z2185 106),(R Z5845 u112 112),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2898,Z6979,Z2898,Z2898⟩⟩,⟨⟨(R u106 Z476 106),Z4282,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1340 u94 94),Z5384,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2347,Z6160,Z2347,Z2347⟩,⟨(R u121 Z3028 121),Z7222,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4419,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1649 96),(R Z5494 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2585,Z6440,Z2585,Z2585⟩,⟨Z3341,(R (R Z7460 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3682,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z4710,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1995,(R Z5749 u103 103),Z1995,Z1995⟩,⟨(R u117 Z2745 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u87 Z310 87),Z3864,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5170,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2219,Z5863,Z2219,Z2219⟩,⟨(R u57 Z2928 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4314 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1409,(R Z5402 u112 112),Z1409,Z1409⟩,⟨Z2407,(R (R Z6230 u64 64) u128 128),Z2407,Z2407⟩,⟨Z3094,(R (R Z7271 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z731 15),(R Z4543 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u42 42),(R Z5536 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,Z6524,Z2649,Z2649⟩,⟨Z3417,(R (R Z7488 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3735,Z7783,(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),Z4730,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z5807,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2762 53),(R Z6845 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),Z5188,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u121 Z2944 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4354 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1453,(R (R Z5424 u91 91) u112 112),Z1453,Z1453⟩,⟨(R (R Z2448 u103 103) u112 112),Z6306,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7319 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z859,(R Z4624 u112 112),Z859,Z859⟩,⟨(R Z1814 u103 103),Z5561,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2678,Z6602,Z2678,Z2678⟩,⟨Z3493,(R (R Z7560 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u1 Z11 1)⟩,⟨Z917,(R Z4662 u112 112),Z917,Z917⟩,⟨(R u68 Z1859 68),Z5582,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,(R (R Z6670 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z171 68),Z3789,Z7827,(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),(R Z5098 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2164 106),Z5833,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6920,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4178,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,Z5335,Z1311,Z1311⟩,⟨Z2316,Z6092,Z2316,Z2316⟩,⟨(R u57 Z3000 57),Z7184,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4400,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1553,(R (R Z5481 u91 91) u112 112),Z1553,Z1553⟩,⟨Z2507,Z6390,Z2507,Z2507⟩,⟨(R Z3258 u128 128),Z7428,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R (R Z7717 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4688,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u38 Z1941 38),(R (R Z5735 u103 103) u112 112),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u53 Z2731 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,Z3833,(R (R Z7850 u64 64) u128 128),Z225⟩,⟨(R u87 Z1173 87),(R Z5145 u103 103),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2189,(R Z5849 u112 112),Z2189,Z2189⟩,⟨(R Z2907 u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4291,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1349,Z5389,Z1349,Z1349⟩,⟨(R u38 Z2356 38),Z6170,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3052,(R Z7238 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z715 15),(R Z4522 u103 103),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5498 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2602,(R Z6454 u94 94),Z2602,Z2602⟩,⟨Z3355,(R (R Z7467 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3716,(R Z7755 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4715,Z1023,Z1023⟩,⟨Z2003,(R Z5789 u112 112),Z2003,Z2003⟩,⟨(R u117 Z2750 117),Z6789,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5174 u112 112),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,⟨(R u121 Z2932 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4336 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),Z5406,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2411 15),(R Z6254 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3101 u128 128),Z7278,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4550 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1761 u102 102),(R Z5540 u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2662,(R Z6538 u94 94),Z2662,Z2662⟩,⟨Z3424,Z7513,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,(R (R Z7790 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1079,Z5074,Z1079,Z1079⟩,⟨(R (R Z2082 u102 102) u112 112),Z5813,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u117 Z2783 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4128,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z5192,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z6002,Z2261,Z2261⟩,⟨(R u57 Z2948 57),Z7126,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4362 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1471,(R Z5430 u91 91),Z1471,Z1471⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6322,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨(R Z3181 u64 64),(R (R Z7352 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z887,Z4636,Z887,Z887⟩,⟨Z1818,Z5565,Z1818,Z1818⟩,⟨Z2683,(R (R Z6628 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3506,Z7567,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R (R Z7677 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z941,(R Z4666 u112 112),Z941,Z941⟩,⟨(R u68 Z1864 68),Z5586,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2714,Z6678,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z176 1),Z3799,Z7834,(R u1 Z176 1)⟩,⟨(R Z1128 u94 94),(R Z5104 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2175 106),Z5837,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2880 u64 64),Z6940,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z440,Z4186,Z440,Z440⟩,⟨Z1322,Z5339,Z1322,Z1322⟩,⟨Z2321,Z6114,Z2321,Z2321⟩,⟨(R u57 Z3010 57),Z7196,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4408,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u15 Z1572 15),(R Z5485 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6402,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3263,(R (R Z7443 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R (R Z7729 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4697,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u38 Z1948 38),(R Z5739 u103 103),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2737 117),Z6733,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3840,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u87 Z1177 87),Z5159,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2196,Z5853,Z2196,Z2196⟩,⟨(R Z2911 u128 128),(R (R Z7008 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4296,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1365,Z5393,Z1365,Z1365⟩,⟨(R u78 Z2384 78),(R Z6196 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3073 u64 64),(R Z7254 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4530 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u1 Z1668 1),(R Z5503 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2610,Z6486,Z2610,Z2610⟩,⟨Z3375,Z7475,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,(R Z7763 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4721,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u38 Z2034 38),Z5794,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u53 Z2754 53),Z6800,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5178,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2233,Z5895,Z2233,Z2233⟩,⟨(R u121 Z2936 121),Z7050,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4342 u91 91) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1433 96),Z5410,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2415,Z6270,Z2415,Z2415⟩,⟨Z3105,(R (R Z7286 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z823 1),(R Z4596 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z5553,Z1782,Z1782⟩,⟨Z2667,(R Z6554 u94 94),Z2667,Z2667⟩,⟨Z3465,(R Z7522 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3760,(R (R Z7796 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1088,(R Z5081 u112 112),Z1088,Z1088⟩,⟨(R u57 Z2099 57),(R Z5817 u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2806,(R (R Z6877 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z387,(R Z4148 u103 103),Z387,Z387⟩,⟨(R Z1282 u91 91),(R (R Z5320 u91 91) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2270 106),Z6018,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2955 57),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4368 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1495 u94 94),(R (R Z5460 u91 91) u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2458,Z6338,Z2458,Z2458⟩,⟨(R (R Z3206 u94 94) u128 128),Z7383,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z895,Z4644,Z895,Z895⟩,⟨(R u4 Z1828 4),(R Z5569 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,Z6642,Z2693,Z2693⟩,⟨Z3547,(R (R Z7587 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R (R Z7686 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u87 Z950 87),Z4673,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u53 Z1885 53),(R Z5723 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2718,Z6694,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z206 65),Z3808,Z7838,(R u65 Z206 65)⟩,⟨(R u87 Z1160 87),Z5109,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u106 Z2180 106),(R Z5841 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2891,(R (R Z6958 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4259,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1336 u94 94),(R Z5371 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2342,Z6134,Z2342,Z2342⟩,⟨(R u57 Z3014 57),(R (R Z7214 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4414,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u87 Z1594 87),(R (R Z5490 u91 91) u112 112),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3331,Z7455,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3671,(R Z7737 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4704,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1982,(R Z5744 u103 103),Z1982,Z1982⟩,⟨(R u117 Z2741 117),Z6751,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z3859,Z281,Z281⟩,⟨(R u87 Z1181 87),(R Z5165 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨(R u57 Z2921 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4304,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1397,(R Z5397 u112 112),Z1397,Z1397⟩,⟨Z2403,Z6218,Z2403,Z2403⟩,⟨Z3086,Z7262,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z723 15),(R Z4536 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1700 65),(R Z5508 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6498,Z2634,Z2634⟩,⟨Z3385,(R (R Z7482 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3729,(R (R Z7775 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4726,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u38 Z2045 38),(R Z5800 u112 112),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u53 Z2758 53),Z6826,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1223 96),Z5182,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2237,Z5966,Z2237,Z2237⟩,⟨(R u121 Z2940 121),Z7079,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4349 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1439 96),Z5415,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2419 15),(R (R Z6290 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7292 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4614,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,Z5557,Z1793,Z1793⟩,⟨Z2673,(R Z6562 u94 94),Z2673,Z2673⟩,⟨Z3471,Z7537,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,Z7812,(R u68 Z163 68)⟩,⟨Z1098,Z5086,Z1098,Z1098⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5822 u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2817 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4164 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1296,(R Z5324 u91 91),Z1296,Z1296⟩,⟨Z2278,(R (R Z6028 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u121 Z2976 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4387,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1499,(R Z5473 u91 91),Z1499,Z1499⟩,⟨Z2465,(R (R Z6348 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3211,Z7392,Z3211,Z3211⟩⟩,⟨⟨Z903,(R Z4650 u112 112),Z903,Z903⟩,⟨(R u4 Z1836 4),Z5574,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2698,Z6654,Z2698,Z2698⟩,⟨Z3566,(R (R Z7617 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3577,Z7641,(R u1 Z8 1)⟩,⟨Z914,(R Z4658 u112 112),Z914,Z914⟩,⟨(R u68 Z1853 68),Z5579,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,Z6664,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z168 68),Z3784,(R (R Z7822 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1115,(R Z5094 u91 91),Z1115,Z1115⟩,⟨(R u121 Z2126 121),Z5829,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6914,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4172,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1305,Z5332,Z1305,Z1305⟩,⟨Z2302,Z6074,Z2302,Z2302⟩,⟨(R u121 Z2981 121),(R (R Z7171 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4395 u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5478 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2477 u64 64),(R Z6364 u94 94),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3237,Z7412,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3603,(R (R Z7704 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4683,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z1935 38),(R Z5730 u103 103),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u53 Z2726 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R (R Z7845 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u87 Z1165 87),Z5114,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u106 Z2186 106),(R Z5846 u112 112),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2901,(R (R Z6981 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z478 78),(R Z4286 u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1343,Z5386,Z1343,Z1343⟩,⟨Z2348,Z6162,Z2348,Z2348⟩,⟨(R u121 Z3036 121),(R (R Z7226 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4420,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5495 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2598,Z6442,Z2598,Z2598⟩,⟨Z3351,Z7462,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3683,(R Z7748 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z4712,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1998,(R Z5750 u103 103),Z1998,Z1998⟩,⟨(R u117 Z2747 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3866,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R Z1206 u23 23) u32 32),Z5171,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2220,Z5864,Z2220,Z2220⟩,⟨(R u57 Z2929 57),Z7028,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4326 u91 91) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1410,Z5403,Z1410,Z1410⟩,⟨(R u15 Z2408 15),(R (R Z6232 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3098,Z7272,Z3098,Z3098⟩⟩,⟨⟨Z758,(R Z4544 u103 103),Z758,Z758⟩,⟨(R u106 Z1740 106),(R Z5537 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2659,Z6526,Z2659,Z2659⟩,⟨Z3418,(R (R Z7500 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,Z7784,(R u4 Z152 4)⟩,⟨Z1076,Z4731,Z1076,Z1076⟩,⟨(R (R Z2079 u102 102) u103 103),Z5809,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3914 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),Z5189,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨(R u121 Z2945 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4355 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1455,(R Z5426 u91 91),Z1455,Z1455⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6310 u94 94),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3158,(R (R Z7331 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z864,Z4626,Z864,Z864⟩,⟨Z1815,Z5562,Z1815,Z1815⟩,⟨Z2679,Z6606,Z2679,Z2679⟩,⟨Z3495,(R (R Z7563 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R (R Z7659 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z932,(R Z4663 u112 112),Z932,Z932⟩,⟨(R u68 Z1860 68),Z5583,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,(R (R Z6672 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z172 68),Z3791,(R (R Z7829 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1125,(R Z5099 u91 91),Z1125,Z1125⟩,⟨(R u106 Z2167 106),Z5834,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2859,(R (R Z6931 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),Z4180,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1312,Z5336,Z1312,Z1312⟩,⟨Z2318,(R (R Z6098 u64 64) u128 128),Z2318,Z2318⟩,⟨(R u57 Z3001 57),(R (R Z7187 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4402,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u15 Z1565 15),(R Z5482 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6394,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3259 u128 128),Z7431,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R (R Z7722 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4690,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u38 Z1942 38),(R (R Z5736 u103 103) u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2732 53),Z6716,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3835,(R (R Z7851 u64 64) u128 128),Z228⟩,⟨(R u87 Z1174 87),(R Z5146 u103 103),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2191,(R Z5850 u112 112),Z2191,Z2191⟩,⟨Z2908,Z7003,Z2908,Z2908⟩⟩,⟨⟨Z493,Z4292,Z493,Z493⟩,⟨Z1358,(R Z5390 u112 112),Z1358,Z1358⟩,⟨(R u38 Z2362 38),Z6174,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3061,Z7242,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z716 15),(R Z4524 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5499 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2605,(R Z6456 u94 94),Z2605,Z2605⟩,⟨Z3357,Z7468,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3718,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1030 53),Z4716,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2030,Z5790,Z2030,Z2030⟩,⟨(R u117 Z2751 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1212 87),(R Z5175 u112 112),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2225,Z5870,Z2225,Z2225⟩,⟨(R u121 Z2933 121),(R (R Z7035 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4338 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),Z5407,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2412,(R Z6256 u94 94),Z2412,Z2412⟩,⟨Z3102,Z7279,Z3102,Z3102⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4552 u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1765,(R Z5541 u103 103),Z1765,Z1765⟩,⟨Z2663,(R Z6542 u94 94),Z2663,Z2663⟩,⟨Z3430,Z7516,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,Z7791,(R u4 Z156 4)⟩,⟨Z1081,(R Z5077 u103 103),Z1081,Z1081⟩,⟨Z2083,Z5814,Z2083,Z2083⟩,⟨(R u117 Z2784 117),Z6871,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4130 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R Z5313 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),Z6006,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2950 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4363 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1472,(R (R Z5456 u91 91) u103 103),Z1472,Z1472⟩,⟨(R (R Z2453 u79 79) u103 103),Z6326,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3182 u64 64),(R Z7359 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z888,Z4638,Z888,Z888⟩,⟨(R u4 Z1822 4),(R Z5566 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,Z6630,Z2684,Z2684⟩,⟨Z3527,Z7576,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R (R Z7681 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z942 u23 23),(R Z4668 u112 112),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1871,(R Z5717 u103 103),Z1871,Z1871⟩,⟨Z2715,Z6682,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z180 1),Z3801,Z7835,(R u1 Z180 1)⟩,⟨(R u87 Z1156 87),Z5106,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u106 Z2176 106),(R Z5838 u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2881 u64 64),Z6942,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4254 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1328,(R (R Z5366 u103 103) u112 112),Z1328,Z1328⟩,⟨Z2325,Z6118,Z2325,Z2325⟩,⟨(R u57 Z3011 57),Z7198,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4410,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5486 u91 91),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6406,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3317,(R Z7444 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R (R Z7731 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4700,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u38 Z1949 38),(R Z5740 u103 103),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u117 Z2738 117),Z6734,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3841,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1178 87),Z5161,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2198,Z5854,Z2198,Z2198⟩,⟨(R u57 Z2914 57),Z7010,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,Z4298,Z517,Z517⟩,⟨Z1367,Z5394,Z1367,Z1367⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6206,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3074 u64 64),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4532 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1689 65),(R Z5504 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R (R Z6490 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3376,Z7476,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3725,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),Z4722,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2038,Z5795,Z2038,Z2038⟩,⟨(R u53 Z2755 53),Z6803,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1219 96),Z5179,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2234,Z5954,Z2234,Z2234⟩,⟨(R u121 Z2937 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4343 u91 91) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1435,Z5412,Z1435,Z1435⟩,⟨(R u15 Z2416 15),Z6274,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7287,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z833,Z4598,Z833,Z833⟩,⟨Z1787,Z5554,Z1787,Z1787⟩,⟨Z2668,(R Z6556 u94 94),Z2668,Z2668⟩,⟨Z3467,(R Z7525 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3761,Z7805,(R u68 Z160 68)⟩,⟨Z1090,Z5082,Z1090,Z1090⟩,⟨(R u57 Z2102 57),(R Z5819 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z6878,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4154,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z5321 u91 91),Z1288,Z1288⟩,⟨(R u106 Z2271 106),Z6020,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2973 121),Z7143,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4378 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1496 u94 94),(R (R Z5461 u91 91) u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2459,Z6340,Z2459,Z2459⟩,⟨(R (R Z3207 u94 94) u128 128),Z7385,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z897,Z4646,Z897,Z897⟩,⟨(R u4 Z1831 4),(R Z5570 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2694,Z6646,Z2694,Z2694⟩,⟨Z3548,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R (R Z7687 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u87 Z956 87),Z4674,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1914 117),(R Z5724 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),(R (R Z6697 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R (R Z7839 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u87 Z1161 87),Z5110,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u106 Z2182 106),(R Z5842 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2892,Z6965,Z2892,Z2892⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4270 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1337 u94 94),(R Z5372 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2344,Z6142,Z2344,Z2344⟩,⟨(R u57 Z3015 57),(R Z7217 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4415,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1637 96),(R (R Z5491 u91 91) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2576,Z6426,Z2576,Z2576⟩,⟨Z3333,Z7456,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,(R Z7738 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4705,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,(R Z5745 u103 103),Z1984,Z1984⟩,⟨(R u117 Z2742 117),Z6756,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3860,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1182,Z5166,Z1182,Z1182⟩,⟨Z2214,Z5859,Z2214,Z2214⟩,⟨(R u57 Z2922 57),Z7022,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4306,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1398,(R Z5399 u112 112),Z1398,Z1398⟩,⟨Z2404,Z6222,Z2404,Z2404⟩,⟨Z3087,(R (R Z7264 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z724 15),(R Z4538 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1703 65),(R Z5533 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z6506,Z2635,Z2635⟩,⟨Z3412,Z7483,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3730,Z7780,(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4727,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u38 Z2046 38),(R Z5801 u112 112),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z6828 u64 64) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1226 96),Z5183,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2238,Z5970,Z2238,Z2238⟩,⟨(R u121 Z2941 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4350 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1444 u91 91),Z5416,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u15 Z2420 15),Z6294,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7303,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4616,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z5558,Z1799,Z1799⟩,⟨Z2674,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2674,Z2674⟩,⟨Z3483,(R (R Z7538 u64 64) u128 128),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3776,(R (R Z7814 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1101,Z5087,Z1101,Z1101⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5824,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2818 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4166,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,(R Z5325 u91 91),Z1299,Z1299⟩,⟨(R u106 Z2282 106),Z6034,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2977 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4388,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1505,(R (R Z5474 u91 91) u112 112),Z1505,Z1505⟩,⟨Z2467,Z6350,Z2467,Z2467⟩,⟨(R Z3232 u64 64),(R (R Z7394 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z905,(R Z4652 u112 112),Z905,Z905⟩,⟨(R u4 Z1837 4),Z5575,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,Z6657,Z2699,Z2699⟩,⟨Z3568,(R (R Z7622 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R (R Z7642 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z915,(R Z4660 u112 112),Z915,Z915⟩,⟨(R u68 Z1854 68),Z5580,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2705,Z6666,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z169 68),Z3786,Z7824,(R u68 Z169 68)⟩,⟨Z1118,(R (R Z5095 u91 91) u112 112),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2843 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4174,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1307,(R Z5333 u112 112),Z1307,Z1307⟩,⟨Z2308,Z6077,Z2308,Z2308⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4396 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5479 u91 91),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R Z2478 u64 64),Z6374,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3256,Z7421,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,Z7712,(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4684,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u38 Z1937 38),(R Z5731 u103 103),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 Z2728 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R (R Z7847 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u87 Z1169 87),(R (R Z5141 u103 103) u112 112),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u106 Z2187 106),(R Z5847 u112 112),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2904,(R Z6982 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4288 u112 112),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1346,Z5387,Z1346,Z1346⟩,⟨(R u38 Z2350 38),(R (R Z6166 u64 64) u128 128),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u121 Z3037 121),Z7235,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4518 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5496 u91 91),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2599,(R (R Z6446 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3352,Z7464,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,(R Z7751 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4713,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2001,(R Z5751 u103 103),Z2001,Z2001⟩,⟨(R u117 Z2748 117),Z6785,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5172 u112 112),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2221,Z5865,Z2221,Z2221⟩,⟨(R u121 Z2930 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4328 u91 91) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),Z5404,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2409,Z6234,Z2409,Z2409⟩,⟨(R Z3099 u128 128),Z7275,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4546 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z1746 106),(R Z5538 u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,(R (R Z6530 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3420,Z7509,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,(R (R Z7786 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1077,Z4732,Z1077,Z1077⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z5811,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2780 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3954,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z5190,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R Z5990 u94 94),Z2248,Z2248⟩,⟨Z2946,(R (R Z7117 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z592 68),(R Z4356 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,(R Z5428 u91 91),Z1469,Z1469⟩,⟨(R (R Z2450 u79 79) u112 112),Z6314,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R Z3179 u64 64),Z7337,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z882,Z4628,Z882,Z882⟩,⟨(R Z1816 u103 103),Z5563,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2680,Z6622,Z2680,Z2680⟩,⟨Z3498,(R (R Z7565 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3583,(R (R Z7666 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z938 u23 23),(R Z4664 u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1862 68),Z5584,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2710,Z6674,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z173 68),Z3793,(R (R Z7831 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),(R Z5100 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2169 106),Z5835,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2871,Z6933,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z431 65),Z4182,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,Z5337,Z1313,Z1313⟩,⟨Z2319,(R (R Z6100 u64 64) u128 128),Z2319,Z2319⟩,⟨(R u57 Z3002 57),Z7190,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4404,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1566,(R Z5483 u91 91),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6398 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3260 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R (R Z7726 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4692,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u38 Z1945 38),(R (R Z5737 u103 103) u112 112),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 Z2735 53),Z6725,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u38 Z244 38),Z3837,(R (R Z7852 u64 64) u128 128),(R u38 Z244 38)⟩,⟨(R u87 Z1175 87),(R Z5147 u103 103),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2193,(R Z5851 u112 112),Z2193,Z2193⟩,⟨(R Z2909 u128 128),Z7005,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z499 15),Z4293,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1363,Z5391,Z1363,Z1363⟩,⟨(R u106 Z2380 106),Z6182,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3068,(R (R Z7247 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4526 u103 103) u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5500 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2607,Z6470,Z2607,Z2607⟩,⟨Z3359,(R (R Z7473 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,(R Z7760 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z4718,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u38 Z2032 38),Z5792,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u117 Z2752 117),Z6798,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5176 u112 112),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2228,Z5871,Z2228,Z2228⟩,⟨(R u121 Z2934 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4340 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),Z5408,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2413,Z6258,Z2413,Z2413⟩,⟨(R Z3103 u128 128),Z7280,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4590,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1770,Z5551,Z1770,Z1770⟩,⟨Z2665,(R Z6546 u94 94),Z2665,Z2665⟩,⟨Z3460,Z7520,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3758,(R (R Z7793 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1082,Z5079,Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z5815,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2786 117),Z6872,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4134,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R (R Z5316 u91 91) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),Z6010,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2951 57),(R Z7128 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4364 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1473,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1473,Z1473⟩,⟨Z2455,Z6330,Z2455,Z2455⟩,⟨Z3183,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z890,Z4640,Z890,Z890⟩,⟨(R u4 Z1825 4),(R Z5567 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z6634,Z2690,Z2690⟩,⟨Z3531,(R (R Z7577 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,Z7682,(R u1 Z17 1)⟩,⟨(R Z943 u23 23),(R Z4670 u112 112),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R (R Z5718 u103 103) u112 112),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2716,(R (R Z6686 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z186 1),Z3803,(R (R Z7836 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u87 Z1157 87),Z5107,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u106 Z2177 106),(R Z5839 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2883 u64 64),Z6943,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4256 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1329,(R Z5369 u103 103),Z1329,Z1329⟩,⟨Z2330,Z6126,Z2330,Z2330⟩,⟨(R u57 Z3012 57),Z7199,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4412,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1583 96),(R Z5487 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6410 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3319,(R Z7450 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R (R Z7732 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4701,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1950 38),(R Z5741 u103 103),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u117 Z2739 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3854,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1179 87),Z5163,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2207,Z5855,Z2207,Z2207⟩,⟨(R u57 Z2917 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z523,Z4302,Z523,Z523⟩,⟨Z1394,Z5395,Z1394,Z1394⟩,⟨Z2401,Z6210,Z2401,Z2401⟩,⟨(R Z3075 u64 64),Z7259,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4533 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1692 65),(R Z5505 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R (R Z6492 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3378,Z7477,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),Z4723,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2039,(R Z5798 u112 112),Z2039,Z2039⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z6805 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1221,Z5180,Z1221,Z1221⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨(R u121 Z2938 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4344 u91 91) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1436,Z5413,Z1436,Z1436⟩,⟨(R u15 Z2417 15),Z6284,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7289 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4604,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5555,Z1788,Z1788⟩,⟨Z2670,(R Z6558 u94 94),Z2670,Z2670⟩,⟨Z3469,(R Z7528 u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3762,Z7806,(R u68 Z161 68)⟩,⟨Z1093,Z5084,Z1093,Z1093⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5820 u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2808 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4158,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1293,(R Z5322 u91 91),Z1293,Z1293⟩,⟨(R u106 Z2272 106),Z6022,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2974 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z644,(R Z4380 u103 103),Z644,Z644⟩,⟨(R Z1497 u94 94),(R (R Z5462 u91 91) u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2461,Z6342,Z2461,Z2461⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7387 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z899,Z4648,Z899,Z899⟩,⟨(R u4 Z1833 4),(R Z5571 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2695,(R (R Z6650 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3550,Z7603,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7688 u94 94),(R u65 Z22 65)⟩,⟨(R Z967 u91 91),Z4676,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1917 117),(R (R Z5725 u103 103) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R (R Z7841 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u87 Z1162 87),Z5111,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u106 Z2183 106),(R Z5843 u112 112),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2895,(R (R Z6970 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z472 78),(R Z4271 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1338,Z5382,Z1338,Z1338⟩,⟨Z2345,Z6146,Z2345,Z2345⟩,⟨(R u121 Z3026 121),Z7219,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4416,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1638 96),(R (R Z5492 u91 91) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2581,Z6430,Z2581,Z2581⟩,⟨Z3335,Z7457,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,(R Z7739 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4706,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,(R Z5747 u103 103),Z1986,Z1986⟩,⟨(R u117 Z2743 117),Z6758,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z296 15),Z3861,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1195,Z5168,Z1195,Z1195⟩,⟨Z2215,Z5861,Z2215,Z2215⟩,⟨(R u57 Z2926 57),Z7023,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4308,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1403,(R Z5400 u112 112),Z1403,Z1403⟩,⟨(R u15 Z2405 15),Z6224,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3088,Z7266,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z725 15),(R Z4540 u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1706,(R Z5534 u103 103),Z1706,Z1706⟩,⟨Z2639,Z6510,Z2639,Z2639⟩,⟨Z3413,(R (R Z7485 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3732,(R (R Z7781 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4728,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2047,Z5803,Z2047,Z2047⟩,⟨(R u53 Z2760 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1228 96),Z5185,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2239,Z5974,Z2239,Z2239⟩,⟨(R u121 Z2942 121),Z7086,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4352 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨(R u15 Z2421 15),Z6298,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7304,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4618,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5559 u112 112),Z1805,Z1805⟩,⟨Z2675,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2675,Z2675⟩,⟨Z3489,(R (R Z7551 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3778,(R (R Z7816 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1103,(R Z5088 u91 91),Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z5825,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2820 53),Z6902,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4168,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1300,(R Z5326 u91 91),Z1300,Z1300⟩,⟨(R u106 Z2284 106),Z6038,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7166 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4392,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1507,(R Z5475 u91 91),Z1507,Z1507⟩,⟨Z2469,Z6354,Z2469,Z2469⟩,⟨(R Z3233 u64 64),(R (R Z7396 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z908,(R Z4653 u112 112),Z908,Z908⟩,⟨(R u4 Z1838 4),Z5576,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2700,Z6658,Z2700,Z2700⟩,⟨Z3572,(R (R Z7626 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36341 ok36341)
