import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37947 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457357) (lf 1153029266813255702) (lf 286725)) (node (lf 122606218043535) (lf 1035947770123173978) (lf 140753058463836) (lf 122606218043535)) (node (lf 13490495683) (lf 1144013269855240244) (lf 13490495683) (lf 13490495683)) (node (lf 893027) (lf 6493947545257412608012) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 3473789) (lf 846773497706709024) (lf 1646761)) (node (lf 3288670245) (lf 1026907583170396190) (lf 3288670245) (lf 3288670245)) (node (lf 6241755205) (lf 9371927876426256826426) (lf 6241755205) (lf 6241755205)) (node (lf 958515) (lf 7231799294908138962958) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 7516553221) (lf 122058408493092) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 125351036895276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106587159) (lf 1144052852273938544) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304224653501) (lf 6789077440436839301140) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269787) (lf 139646903238710) (lf 140750106329144) (lf 1269787)) (node (lf 3825655861) (lf 7600896323561772761134) (lf 3825655861) (lf 3825655861)) (node (lf 1004422578034032798) (lf 138001327194160) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162395) (lf 140752387735572) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3293529) (lf 7231844337501482516506) (lf 1204359)) (node (lf 88521290481808) (lf 126452897808486) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486189767) (lf 1144026463994478646) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958115) (lf 6494001588452941152268) (lf 1958115) (lf 1958115))) (node (node (lf 13624270987) (lf 86865042718725) (lf 104466222415904) (lf 13624270987)) (node (lf 8560118009301034123428) (lf 918821192918990878) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439695047) (lf 9298086866831360507980) (lf 122609439695047) (lf 122609439695047)) (node (lf 1728691) (lf 7231844330904412749838) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 927837189676056622) (lf 104466222465062) (lf 14161240211)) (node (lf 11879694480) (lf 981896874993221676) (lf 11879694480) (lf 11879694480)) (node (lf 118211661586583) (lf 124804099964942) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310388959) (lf 7231844334202947633172) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14698111115) (lf 102262098051079) (lf 107764891746372) (lf 14698111115)) (node (lf 11585104749883086422042) (lf 927837188266770478) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859747) (lf 127558584074344) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 7969714098252183502870) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3539301) (lf 8560117997202043240474) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 927828389891768350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 598085) (lf 1144034160575987766) (lf 598085) (lf 598085)) (node (lf 7315693613) (lf 1044938477039058956) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863667727) (lf 86868935032839) (lf 8560172043696106668064) (lf 43433863667727)) (node (lf 837765199679471754) (lf 9371972897029367824414) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 630857) (lf 1144026463994773580) (lf 630857) (lf 630857)) (node (lf 17114783959) (lf 7231916388498450808846) (lf 17114783959) (lf 17114783959))) (node (node (lf 30238650327059) (lf 837768495797583924) (lf 8560118009296671146032) (lf 30238650327059)) (node (lf 12550824083) (lf 1144031961552699436) (lf 12550824083) (lf 12550824083)) (node (lf 14564384921) (lf 124807187480602) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 846773496901402644) (lf 3514795) (lf 3514795))) (node (node (lf 12684894349) (lf 1026932874152804428) (lf 127555966140508) (lf 12684894349)) (node (lf 139100906021045) (lf 1135006070465806388) (lf 139100906021045) (lf 139100906021045)) (node (lf 1044961022799544484) (lf 17180680284) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522869) (lf 7305658333195195957270) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598041) (lf 3441009) (lf 6789140497428692369440) (lf 598041)) (node (lf 88859811084653856798556166) (lf 9297942726354516951070) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521091) (lf 7896134307331279798330) (lf 6107521091) (lf 6107521091)) (node (lf 8523735119) (lf 5682263785514463297550) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574581174406) (lf 112155286667269) (lf 8560036937906308562980) (lf 7600842271574581174406)) (node (lf 11142328842871013425166) (lf 1144009971319816236) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728707) (lf 9298140915524447191126) (lf 1728707) (lf 1728707)) (node (lf 140753059381432) (lf 104463134851086) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 2214797333) (lf 102263641554998) (lf 882802290162434096) (lf 2214797333)) (node (lf 99517816152213) (lf 6862999539014284247086) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956382669815962) (lf 140752723378208) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 1044938477575929876) (lf 3211535) (lf 3211535))) (node (node (lf 88521357615255) (lf 1026933973798649934) (lf 8560181070686570725444) (lf 88521357615255)) (node (lf 21475295264) (lf 918833287546896436) (lf 21475295264) (lf 21475295264)) (node (lf 9076843046387410583718) (lf 855765302456254476) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375425) (lf 828744800982728726) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 999917874599100438) (lf 155659)) (node (lf 8191075032088930599054) (lf 1135026961925505114) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13758963909) (lf 981886979388424246) (lf 13758963909) (lf 13758963909)) (node (lf 909411) (lf 6493974566855176880140) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 3383707) (lf 792721501521838112) (lf 1812045835)) (node (lf 7046832169) (lf 1144001175226859550) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939107644646129676) (lf 9371972912422530613306) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 1153003977508569102) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 138547391594540) (lf 140750240383012) (lf 1543675923)) (node (lf 3288719405) (lf 139646432886828) (lf 3288719405) (lf 3288719405)) (node (lf 12617969311018801217558) (lf 124807187365900) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 139105000063164) (lf 1153003977911222292) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 50031738740763) (lf 927843786880041018) (lf 140750240546872) (lf 50031738740763)) (node (lf 3825639465) (lf 8486340039101441851438) (lf 3825639465) (lf 3825639465)) (node (lf 761945) (lf 140749300326448) (lf 761945) (lf 761945)) (node (lf 3408159) (lf 6789095455934860443670) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3473755) (lf 8560027925209495666714) (lf 1335435)) (node (lf 11476967587) (lf 138547391594608) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 113257214492726) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 855780695619272716) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 837756401169678366) (lf 122058408460320) (lf 1155085)) (node (lf 3959791659) (lf 8043708244528061857822) (lf 3959791659) (lf 3959791659)) (node (lf 131406606491791) (lf 963882477960216652) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852564533) (lf 8560009904213916385294) (lf 7852564533) (lf 7852564533))) (node (node (lf 1243006692703223812) (lf 1026916381612605486) (lf 1044939578295517222) (lf 1243006692703223812)) (node (lf 3691421747) (lf 1135019264605519916) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 140754333843470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099734106302) (lf 999887088138846228) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120409073901723) (lf 1144016568860000314) (lf 127556101046376) (lf 120409073901723)) (node (lf 103916399648923) (lf 9298140893534214635566) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 17181728958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 1153009475603660822) (lf 3440941) (lf 3440941)))) (node (node (node (lf 122887) (lf 3457383) (lf 104463940157466) (lf 122887)) (node (lf 125906229469349) (lf 1035914782559272990) (lf 125906229469349) (lf 125906229469349)) (node (lf 860233) (lf 126451354222646) (lf 860233) (lf 860233)) (node (lf 16980484325) (lf 140750240186380) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723245044590043142) (lf 1144001175831429150) (lf 1153030366995988512) (lf 81605370723245044590043142)) (node (lf 11068532859376786292772) (lf 1144001175227334686) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7583932433) (lf 981897975981359182) (lf 7583932433) (lf 7583932433)) (node (lf 17249001657) (lf 999895883829346318) (lf 17249001657) (lf 17249001657))) (node (node (lf 84023517546404981246148614) (lf 927840488210939956) (lf 891816092124102704) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 1135026961187029036) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388745191374922) (lf 1022407286104293408) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3211529) (lf 7969786154746709934100) (lf 3211529) (lf 3211529))) (node (node (lf 103364831690900) (lf 1135019265209892940) (lf 140753059151976) (lf 103364831690900)) (node (lf 105015911243935) (lf 7896044232040197341236) (lf 105015911243935) (lf 105015911243935)) (node (lf 61029808136231) (lf 5460875833932270125068) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506487) (lf 1153012774138593302) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1253511) (lf 3359091) (lf 7305649331493499338784) (lf 1253511)) (node (lf 127005338443943) (lf 7600869293167915466782) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698520779) (lf 927843785336537146) (lf 14698520779) (lf 14698520779)) (node (lf 16040911055) (lf 6493920524759159963662) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731791) (lf 113258623778860) (lf 7231916400593078714404) (lf 2214731791)) (node (lf 97318524510351) (lf 927840484519739436) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 1144031961552912470) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 1153029266276384782) (lf 1007675) (lf 1007675))) (node (node (lf 5972959257) (lf 117656804573238) (lf 1153030368069730352) (lf 5972959257)) (node (lf 103915996881045) (lf 8412526041208705155118) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369933) (lf 1022418281489170468) (lf 8389369933) (lf 8389369933)) (node (lf 3326223) (lf 1044939577087557652) (lf 3326223) (lf 3326223))) (node (node (lf 88521357582479) (lf 1135020364721520718) (lf 999917877820325958) (lf 88521357582479)) (node (lf 1597507) (lf 9298086853637220974644) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 5682272791614206427148) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 104466222333974) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 140747555438614) (lf 548883)) (node (lf 8191210140077751713934) (lf 125353386180708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 1135009369000722486) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 720652912367501324) (lf 811051) (lf 811051))) (node (node (lf 2885902347) (lf 3506559) (lf 846777895753285664) (lf 2885902347)) (node (lf 12416524455) (lf 8486340030305348829214) (lf 12416524455) (lf 12416524455)) (node (lf 112713499443340) (lf 1135009369001164858) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023651) (lf 693632414114856974) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 810743599364210734) (lf 140748494962724) (lf 10134659219)) (node (lf 62125695672361) (lf 981886979388424236) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 140752723214348) (lf 122610110881991) (lf 122610110881991)) (node (lf 210015244730486) (lf 7305604288900155785236) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 10404368998033136959498) (lf 1026922978548154426) (lf 8560181064089500958776) (lf 10404368998033136959498)) (node (lf 12416622745) (lf 7600977388355065577518) (lf 12416622745) (lf 12416622745)) (node (lf 193520221224992) (lf 124806918537272) (lf 193520221224992) (lf 193520221224992)) (node (lf 3195173) (lf 1153006177068728342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3375457) (lf 6789194537325686030362) (lf 1597603)) (node (lf 12013887651) (lf 139647037456496) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1026938369496236086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 792710506405560332) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797121270329483268) (lf 963857190602063902) (lf 891817190561988640) (lf 9887797121270329483268)) (node (lf 3154468875) (lf 963857189192777758) (lf 3154468875) (lf 3154468875)) (node (lf 1071978770998050958) (lf 8486484170782192386124) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8523800631) (lf 8560027918612425900046) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876947) (lf 95666572230702) (lf 1044926379995136038) (lf 10268876947)) (node (lf 3691405347) (lf 1026933971449659436) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061472918) (lf 1022424877485293588) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249067261) (lf 6789140490831622602772) (lf 17249067261) (lf 17249067261))) (node (node (lf 10805797013) (lf 927853678659469319) (lf 140750643232836) (lf 10805797013)) (node (lf 105015911211163) (lf 1135002771931398190) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 124809469542470) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 855774099220496406) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3309929) (lf 882790195534528538) (lf 1171591)) (node (lf 1026919682161262724) (lf 6641611579735509680158) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012103) (lf 7600977394952135344186) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 972854491500707852) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 98964972404780) (lf 1153040262600785952) (lf 113811198713999)) (node (lf 11068532859376786243596) (lf 837765192095219756) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 1035941171509903438) (lf 1728595) (lf 1728595)) (node (lf 17248887001) (lf 828740402936217614) (lf 17248887001) (lf 17248887001))) (node (node (lf 7895918115861830975622) (lf 1035926879268028468) (lf 1044938479454978096) (lf 7895918115861830975622)) (node (lf 11363716797751741530132) (lf 1135032458745249836) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696388194831515674) (lf 124807187529760) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 1153018271562596372) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 1144026463994478599) (lf 140750777466950) (lf 1302559)) (node (lf 105015844126878) (lf 837768494254080052) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563297027211302) (lf 6493893502061884063756) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 7231916392896497319958) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253509) (lf 3252619) (lf 6494001599448057430048) (lf 1253509)) (node (lf 1035920284480454790) (lf 810734801861902366) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 8486466146488078221370) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 666610816350584846) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 119855693643820) (lf 1153018272636338212) (lf 3288473613)) (node (lf 105015240155279) (lf 98963563118636) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564352149) (lf 1135026961187209306) (lf 14564352149) (lf 14564352149)) (node (lf 2056379) (lf 1153040261392826382) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 125353251864630) (lf 122057602596912) (lf 12416393367)) (node (lf 846776247694688404) (lf 918829986595913774) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 140202699612367) (lf 1044959919126413348) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277077) (lf 1153030366190682132) (lf 3277077) (lf 3277077))) (node (node (lf 122606352326799) (lf 1026938371710943318) (lf 1044943972181180486) (lf 122606352326799)) (node (lf 14161584323) (lf 8412697181293080428596) (lf 14161584323) (lf 14161584323)) (node (lf 13282160193960214593576) (lf 6789077436038792790028) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3227973) (lf 1044938477710147606) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 6051252716781923729434) (lf 1204357)) (node (lf 270361) (lf 1144039658604183652) (lf 270361) (lf 270361)) (node (lf 98530627489893313900199942) (lf 981896874993221686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941731) (lf 6493992581253686394892) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 86870344433694) (lf 828750298540867616) (lf 11476770955)) (node (lf 15637749925) (lf 7600977379558972555294) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 8043708269816829296716) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 6493974567954688507918) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 837765197128482862) (lf 8560081975002093977638) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 1135009369000722476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 1022408384407977998) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953151) (lf 6125039689778361270292) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14698143899) (lf 1035930175722176519) (lf 140749837140024) (lf 14698143899)) (node (lf 1414197357163462698) (lf 9298077843139431333934) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 811075) (lf 124807724630084) (lf 811075) (lf 811075)) (node (lf 3162407) (lf 6789122477532624715798) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3375461) (lf 792718202986954778) (lf 172037)) (node (lf 55528357437477) (lf 810734797835304990) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 1026940568519524406) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 7231952416195958210572) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 1026907585519583262) (lf 1044939577892864032) (lf 918813498284261508)) (node (lf 12550791339) (lf 9298140884738121613342) (lf 12550791339) (lf 12550791339)) (node (lf 7583948877) (lf 9298185946023162839116) (lf 7583948877) (lf 7583948877)) (node (lf 2089207) (lf 1153012773601722382) (lf 2089207) (lf 2089207))) (node (node (lf 1253525) (lf 98959670804485) (lf 855785096081768496) (lf 1253525)) (node (lf 12550840499) (lf 981902372551442476) (lf 12550840499) (lf 12550840499)) (node (lf 5973401625) (lf 1022405086409916438) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 1153011674492731412) (lf 3227907) (lf 3227907))) (node (node (lf 12684845205) (lf 963882476215304199) (lf 122060287737944) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 981883680853508148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307497435301) (lf 1044959922616074328) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 1153011674626949142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335879) (lf 3506539) (lf 140752387784730) (lf 335879)) (node (lf 56628540153895) (lf 7600842271570151194654) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 8486421110491804434490) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 1044957168736731148) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198828687) (lf 102258474057733) (lf 1044957170078908448) (lf 113811198828687)) (node (lf 11142049619144025096206) (lf 981880382318559276) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 6107586627) (lf 1144027563506401358) (lf 6107586627) (lf 6107586627)) (node (lf 140753999036632) (lf 104466222268430) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1677910037) (lf 98965107114036) (lf 104465416552496) (lf 1677910037)) (node (lf 101716973740197) (lf 138546787516460) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126021967331868874) (lf 1022435873407041568) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260685) (lf 1153022669609173012) (lf 3260685) (lf 3260685))) (node (node (lf 17044242358287) (lf 981897977390645326) (lf 14899724380) (lf 17044242358287)) (node (lf 139650795946142) (lf 7896125296833490157620) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608413863) (lf 5682263784414951669772) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 8560081966206000955414) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3375485) (lf 7231871362397781671968) (lf 1384593)) (node (lf 2751782949) (lf 918821190502891550) (lf 2751782949) (lf 2751782949)) (node (lf 5167996941) (lf 8412697184591615311930) (lf 5167996941) (lf 5167996941)) (node (lf 13577312605488510992432) (lf 6051207674188580175886) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 125353251864620) (lf 8560118002699601379364) (lf 9731956877)) (node (lf 105015105872015) (lf 112155286749228) (lf 105015105872015) (lf 105015105872015)) (node (lf 118761350267028) (lf 1135032458745348196) (lf 118761350267028) (lf 118761350267028)) (node (lf 1711436586065756268) (lf 1153049057485979662) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877013) (lf 8926396470) (lf 1153049059767681072) (lf 14563877013)) (node (lf 11437512781245968695334) (lf 1035923578652377134) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122609976598687) (lf 124805710577702) (lf 122609976598687) (lf 122609976598687)) (node (lf 3211543) (lf 122055723548692) (lf 3211543) (lf 3211543))) (node (node (lf 122606218076311) (lf 1135024762768031830) (lf 1044953867785830488) (lf 122606218076311)) (node (lf 1613893) (lf 9298185932829023305780) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 999881590043754508) (lf 15638241481) (lf 15638241481)) (node (lf 3211591) (lf 1044939577221775382) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 999907978994302998) (lf 548869)) (node (lf 122608365592727) (lf 119855693824090) (lf 140753059430504) (lf 122608365592727)) (node (lf 13758931139) (lf 918836583665713206) (lf 13758931139) (lf 13758931139)) (node (lf 1007725) (lf 6789095450437302304780) (lf 1007725) (lf 1007725))) (node (node (lf 7379454317793767374980) (lf 3506557) (lf 855780696961450016) (lf 7379454317793767374980)) (node (lf 3825541157) (lf 1035914782559354910) (lf 3825541157) (lf 3825541157)) (node (lf 5167947789) (lf 8486529196882861523002) (lf 5167947789) (lf 5167947789)) (node (lf 974947) (lf 7305586271203111387150) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 8926396460) (lf 1044938478649671716) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 126450682740780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 1022399588180606988) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754468946156) (lf 855766402504769556) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 32437673615379) (lf 139647037456438) (lf 972881985465417784) (lf 32437673615379)) (node (lf 31339772813353) (lf 7896044228741662457902) (lf 31339772813353) (lf 31339772813353)) (node (lf 1144036915530088606) (lf 124806381666352) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244315) (lf 1153049057888632852) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3359067) (lf 720660608948895770) (lf 1335431)) (node (lf 1335331) (lf 1135033558861054054) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 981897974504865846) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056431) (lf 8560036924712169029644) (lf 2056431) (lf 2056431))) (node (node (lf 11476885643) (lf 86870344515614) (lf 882808891795603488) (lf 11476885643)) (node (lf 1400875) (lf 9298077834343338311710) (lf 1400875) (lf 1400875)) (node (lf 122609439694991) (lf 9371873843126332932172) (lf 122609439694991) (lf 122609439694991)) (node (lf 1126035161941164210) (lf 7969714093854136991758) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7748434236364146507923) (lf 927837189810274350) (lf 103365233836070) (lf 7748434236364146507923)) (node (lf 97318457376912) (lf 1026932871938015276) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804653068487) (lf 124809469083662) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310257855) (lf 7305631310497920057364) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698373275) (lf 102263641997370) (lf 118760008024152) (lf 14698373275)) (node (lf 105016045559987) (lf 9298086850338686091310) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876069) (lf 16846143678) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 720658409925640214) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1351813) (lf 3359079) (lf 104466222366746) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 963857187447603230) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 125351842578486) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 140750105968652) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 86870479208478) (lf 1153029267484344352) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 1035914783230836766) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583932489) (lf 9372081008709192351820) (lf 7583932489) (lf 7583932489)) (node (lf 16577781975) (lf 7305703364793423233038) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447049751) (lf 918833288956182580) (lf 1153022671488221232) (lf 47832447049751)) (node (lf 837768498751226002) (lf 1026940568519524396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777865) (lf 124804905271322) (lf 1777865) (lf 1777865)) (node (lf 3547567) (lf 855780696156143636) (lf 3547567) (lf 3547567))) (node (node (lf 12684796045) (lf 1035940073541779532) (lf 17181409372) (lf 12684796045)) (node (lf 16980091067) (lf 1144013269854765108) (lf 16980091067) (lf 16980091067)) (node (lf 1062975421309026468) (lf 17181728860) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408183) (lf 747680007689912342) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598057) (lf 3457393) (lf 846766900636844064) (lf 598057)) (node (lf 88859811120682653817520134) (lf 810734797969588254) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 8043708259921224646714) (lf 6107521035) (lf 6107521035)) (node (lf 8523735087) (lf 5903624714399380570126) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574514024582) (lf 112159112134700) (lf 6789194542823244169252) (lf 7600842271574514024582)) (node (lf 11142328842320922066958) (lf 98959670804524) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1728659) (lf 1026938370301657174) (lf 1728659) (lf 1728659)) (node (lf 1024123) (lf 1044939576684904462) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 112159112134710) (lf 8560172052492199690288) (lf 3825410069)) (node (lf 103916265447589) (lf 7527082325669036064814) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869901) (lf 140754333990944) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 140750106034196) (lf 3244303) (lf 3244303))) (node (node (lf 88521357615247) (lf 1035941173053407310) (lf 1044942872669552708) (lf 88521357615247)) (node (lf 21475229728) (lf 9371864822732938641460) (lf 21475229728) (lf 21475229728)) (node (lf 9076870067985174806694) (lf 666609716838957068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408193) (lf 999900282412793878) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 8560262110191096102934) (lf 286731)) (node (lf 8191210140627843104918) (lf 1144034161046044762) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369576645) (lf 1026922976333217846) (lf 15369576645) (lf 15369576645)) (node (lf 909387) (lf 6789122472035066576908) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 3408255) (lf 999895885037305888) (lf 2885787659)) (node (lf 7046897705) (lf 7527109338470707314718) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 1035930176393625658) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 6125012664882062114830) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 138547525812268) (lf 1153030367264423972) (lf 1812111379)) (node (lf 62125695688749) (lf 918836583665713196) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713788950) (lf 124807321583628) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2089087) (lf 6125012668180596998164) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 963872583899070522) (lf 882806688208945208) (lf 50031738707987)) (node (lf 3825639449) (lf 837765195719196718) (lf 3825639449) (lf 3825639449)) (node (lf 6241853473) (lf 140752723509296) (lf 6241853473) (lf 6241853473)) (node (lf 3490079) (lf 7231817313704694988822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3490139) (lf 1153011674895384602) (lf 1597579)) (node (lf 12013838499) (lf 138546787516423) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 1135020364117164086) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 7231916387398939181068) (lf 1859755) (lf 1859755))) (node (node (lf 9887652990688889487364) (lf 918821194328277022) (lf 1044938478381236256) (lf 9887652990688889487364)) (node (lf 3020251147) (lf 927828392173748254) (lf 3020251147) (lf 3020251147)) (node (lf 1071978770998051014) (lf 9298122895628379537484) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 1153009475066789902) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 1035923580733145134) (lf 140750240399398) (lf 10182836929063844724740)) (node (lf 3959857203) (lf 1144026463994478636) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 1022405086275698708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099733975230) (lf 8560009907512451268628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120409073868947) (lf 1144016568994218042) (lf 17181425852) (lf 120409073868947)) (node (lf 103916399583387) (lf 1026916380069101614) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 124807723843652) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 6493992586751244533782) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3506535) (lf 122058542628890) (lf 188423)) (node (lf 810740302977712260) (lf 86868935147550) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159881) (lf 1144040757645852726) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 882782498953134092) (lf 15906676941) (lf 15906676941))) (node (node (lf 96216999387275) (lf 95666437472300) (lf 972865486616985632) (lf 96216999387275)) (node (lf 90673421184014633310388236) (lf 9372080983420424912926) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 925769) (lf 9298140911126400680014) (lf 925769) (lf 925769)) (node (lf 16577798361) (lf 8560081961807954444302) (lf 16577798361) (lf 16577798361))) (node (node (lf 118208171548823) (lf 927840488345157684) (lf 972880885416919088) (lf 118208171548823)) (node (lf 64325255864357) (lf 1144034160575987756) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696388745191374874) (lf 1022408385615937568) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3227913) (lf 792714904452071444) (lf 3227913) (lf 3227913))) (node (node (lf 103364831690892) (lf 1135019265344110668) (lf 107764890959940) (lf 103364831690892)) (node (lf 140200551866543) (lf 8043618184630142189620) (lf 140200551866543) (lf 140200551866543)) (node (lf 65427854647335) (lf 5534662810227242549260) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522871) (lf 6789194535126662774806) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384583) (lf 3391859) (lf 738678305993293856) (lf 1384583)) (node (lf 127005338427555) (lf 7896017198347805163550) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 9298086856935755857978) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 6789068429939049660430) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 113258757996588) (lf 792723700545093668) (lf 3288473615)) (node (lf 105015240155303) (lf 963869282075574316) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569923) (lf 1026940569324912730) (lf 14698569923) (lf 14698569923)) (node (lf 2072827) (lf 1153030365788028942) (lf 2072827) (lf 2072827))) (node (node (lf 5973155865) (lf 119855693643830) (lf 972874282710007856) (lf 5973155865)) (node (lf 846777897163571364) (lf 810743597954924590) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245099727) (lf 124807187562532) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178773) (lf 140750240251924) (lf 3178773) (lf 3178773))) (node (node (lf 105014166282391) (lf 1135020364855738446) (lf 8560262136579375169606) (lf 105014166282391)) (node (lf 4765294659) (lf 9371873829932193398836) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 5903633720499123699724) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 882808891124514838) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3408215) (lf 1044957169407819798) (lf 548899)) (node (lf 1318945) (lf 1135032459349426276) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 1144016568389681206) (lf 47834058006599) (lf 47834058006599)) (node (lf 614443) (lf 999887087601975308) (lf 614443) (lf 614443))) (node (node (lf 5033385995) (lf 3539327) (lf 855785095008026656) (lf 5033385995)) (node (lf 15637749927) (lf 837756399626174494) (lf 15637749927) (lf 15637749927)) (node (lf 129756131049612) (lf 1144016568390123578) (lf 129756131049612) (lf 129756131049612)) (node (lf 2023635) (lf 1153006176531857422) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 810743599498428462) (lf 1153049058962374692) (lf 10403094675)) (node (lf 7583703085) (lf 1026922976333217836) (lf 7583703085) (lf 7583703085)) (node (lf 135804653084887) (lf 1022398488803180558) (lf 135804653084887) (lf 135804653084887)) (node (lf 210015244730478) (lf 8559982885914686996500) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10671579283) (lf 1026922978682372154) (lf 1153030368606601272) (lf 10671579283)) (node (lf 101716906541208) (lf 7896125293534955274286) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859683) (lf 124809469427768) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 6051252714582900473878) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 846773497304055834) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1144052852743716988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 1035945568885194806) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 999895883695128588) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 963857190736281630) (lf 972881983854805024) (lf 9731940491)) (node (lf 3959775267) (lf 9298122870339612098590) (lf 3959775267) (lf 3959775267)) (node (lf 1071978770998018190) (lf 981896876469731404) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986798679) (lf 1153011674090078222) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925139) (lf 1135002772535476270) (lf 140748629180454) (lf 12147925139)) (node (lf 3691405331) (lf 113257214492716) (lf 3691405331) (lf 3691405331)) (node (lf 9076798001593970114710) (lf 124804502618132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249059068) (lf 855774099086278676) (lf 17249059068) (lf 17249059068))) (node (node (lf 10805797005) (lf 927853682484691020) (lf 108864268369990) (lf 10805797005)) (node (lf 102816351084699) (lf 1144009971320356910) (lf 102816351084699) (lf 102816351084699)) (node (lf 130307766132933) (lf 1044959921408114758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260721) (lf 738672808435154966) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3359083) (lf 1153030366593335322) (lf 1237127)) (node (lf 1026919682362613892) (lf 783713200205316126) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270277) (lf 7896125300132025040954) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 8560262104693537964044) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938911371) (lf 98965106622508) (lf 122056528855072) (lf 96217938911371)) (node (lf 1433647) (lf 918829986595848236) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 9298194954321929224270) (lf 6107619411) (lf 6107619411)) (node (lf 17248886969) (lf 999900281875922958) (lf 17248886969) (lf 17248886969))) (node (node (lf 963853893275631750) (lf 98963563118597) (lf 140750106263600) (lf 963853893275631750)) (node (lf 11363716796102272647188) (lf 1144039658134208556) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066955) (lf 124807321747488) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 7969822183543728963604) (lf 3178765) (lf 3178765))) (node (node (lf 18144022454295) (lf 1144026464598868044) (lf 118760007237720) (lf 18144022454295)) (node (lf 139650796044462) (lf 9297996781644673400884) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777095) (lf 6789041407241773760524) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 7969786155846221561878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3449251) (lf 6789149504627947126816) (lf 1384581)) (node (lf 1035923583082487942) (lf 9297969747952281223198) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504387) (lf 963872582355566650) (lf 14698504387) (lf 14698504387)) (node (lf 1144045712428351662) (lf 8559955861018387841038) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 139277) (lf 119852807585799) (lf 846777896021721124) (lf 139277)) (node (lf 131403519221903) (lf 1135006070465789996) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564237461) (lf 1144034160576168026) (lf 14564237461) (lf 14564237461)) (node (lf 2072701) (lf 122055320895502) (lf 2072701) (lf 2072701))) (node (node (lf 14563877015) (lf 125351036895239) (lf 1044931877553274928) (lf 14563877015)) (node (lf 846777897163456660) (lf 927837185984872494) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610245034143) (lf 140752723410980) (lf 122610245034143) (lf 122610245034143)) (node (lf 3293461) (lf 972858889547218964) (lf 3293461) (lf 3293461))) (node (node (lf 122608365609119) (lf 1035945571099918422) (lf 140752388145222) (lf 122608365609119)) (node (lf 13624729795) (lf 981883682330198068) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 855766401967898636) (lf 15638257893) (lf 15638257893)) (node (lf 3260741) (lf 140750106050582) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 6493974574551758274586) (lf 1335429)) (node (lf 270353) (lf 1144039658738401380) (lf 270353) (lf 270353)) (node (lf 98531217785703672605851654) (lf 1026932871938015286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 6789140486433576091660) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 86870478651422) (lf 999900283083882528) (lf 13624254603)) (node (lf 12416589993) (lf 7896125284738862252062) (lf 12416589993) (lf 12416589993)) (node (lf 5302214671) (lf 8412643151291691417676) (lf 5302214671) (lf 5302214671)) (node (lf 2056371) (lf 6789122473134578204686) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 837765197262700590) (lf 1153018272770555942) (lf 12013723795)) (node (lf 97318457376912) (lf 1144016568389681196) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804250415255) (lf 1022418280012775438) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358887647) (lf 6493974571253223391252) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12550627475) (lf 1035930177937129530) (lf 1044957171689521208) (lf 12550627475)) (node (lf 1414197357163462682) (lf 9371864819434403758126) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1876195) (lf 124807858847814) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 846764700942467094) (lf 3211559) (lf 3211559)))) (node (node (node (lf 303109) (lf 3391845) (lf 8560081968405024210970) (lf 303109)) (node (lf 55528894308389) (lf 86865042833438) (lf 55528894308389) (lf 55528894308389)) (node (lf 598087) (lf 1035947767908483126) (lf 598087) (lf 598087)) (node (lf 7584194605) (lf 828739303424589836) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 1035914784774340638) (lf 140750240350240) (lf 1171471)) (node (lf 11745452171) (lf 9371927861033094037534) (lf 11745452171) (lf 11745452171)) (node (lf 7583948873) (lf 9371972922318135263308) (lf 7583948873) (lf 7583948873)) (node (lf 2023655) (lf 6789194530728616263694) (lf 2023655) (lf 2023655))) (node (node (lf 1482901) (lf 98964972421172) (lf 7231952435987167510576) (lf 1482901)) (node (lf 12148170915) (lf 1026938369496236076) (lf 12148170915) (lf 12148170915)) (node (lf 1549287205854838808) (lf 124804636835862) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3260675) (lf 855775198597922836) (lf 3260675) (lf 3260675))) (node (node (lf 12684845197) (lf 963882479503720524) (lf 1044953873423073368) (lf 12684845197)) (node (lf 9224218816401005428890) (lf 1026919677798301748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1062977070778040516) (lf 15235530844) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391797) (lf 6494001593950499291158) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335889) (lf 3285391) (lf 1153049058291286042) (lf 335889)) (node (lf 30239724199971) (lf 8043564129339985739806) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302231115) (lf 918836586081779770) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 140752387670028) (lf 8523735143) (lf 8523735143))) (node (node (lf 6420178585566483398790) (lf 102263507337260) (lf 140752387833888) (lf 6420178585566483398790)) (node (lf 11142328842871013457958) (lf 1026916379263352876) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6107586579) (lf 9372081009808703979598) (lf 6107586579) (lf 6107586579)) (node (lf 140753999036600) (lf 103363623223310) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 122058542809136) (lf 2214797335)) (node (lf 101716973740181) (lf 139646433361964) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868826) (lf 124805307924512) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293453) (lf 104466222317588) (lf 3293453) (lf 3293453))) (node (node (lf 1288047087694594070) (lf 981897974504865799) (lf 17181425756) (lf 1288047087694594070)) (node (lf 3825606689) (lf 8043699249423435006004) (lf 3825606689) (lf 3825606689)) (node (lf 135805189808295) (lf 5903624713299868942348) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506491) (lf 1153018271696814102) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3391869) (lf 8560036935707285307424) (lf 1646737)) (node (lf 3288670247) (lf 927828389891850270) (lf 3288670247) (lf 3288670247)) (node (lf 51132458688581) (lf 8486484160886587736122) (lf 51132458688581) (lf 51132458688581)) (node (lf 974965) (lf 6493929531958414721038) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 125351036813319) (lf 1153022670682914852) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 113254932594732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14094467220) (lf 1144039658134306916) (lf 14094467220) (lf 14094467220)) (node (lf 1711436586065756252) (lf 5682272796012252938260) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12416458905) (lf 7516635143) (lf 104466222612536) (lf 12416458905)) (node (lf 11437512781245968695318) (lf 95665028251694) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 140202699579551) (lf 1044959919260631078) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227927) (lf 1044916484390486036) (lf 3227927) (lf 3227927))) (node (node (lf 105014032031887) (lf 1144031962022789206) (lf 140751984623704) (lf 105014032031887)) (node (lf 11953832472922519257092) (lf 9371972909123995729972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241449) (lf 8559964867118130970636) (lf 15638241449) (lf 15638241449)) (node (lf 3260743) (lf 140750240268310) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 8560181045397803286550) (lf 90119)) (node (lf 122608365592719) (lf 119855828041818) (lf 122608365592719) (lf 122608365592719)) (node (lf 125907840311491) (lf 927843783054671926) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 6051252709085342334988) (lf 893003) (lf 893003))) (node (node (lf 1138699) (lf 3539325) (lf 7231916398394055458848) (lf 1138699)) (node (lf 7046766629) (lf 86868935229470) (lf 7046766629) (lf 7046766629)) (node (lf 6241755149) (lf 1026922977138868282) (lf 6241755149) (lf 6241755149)) (node (lf 974931) (lf 675618015605342222) (lf 974931) (lf 974931))) (node (node (lf 792721505079378060) (lf 7516553223) (lf 140750106165284) (lf 792721505079378060)) (node (lf 8781505959233624260750) (lf 7516635180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254295) (lf 1022401787203895308) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153060609606910140) (lf 675621314140225556) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 50029859659795) (lf 918836587491065914) (lf 104465953423416) (lf 50029859659795)) (node (lf 3825655849) (lf 8043618181331607306286) (lf 3825655849) (lf 3825655849)) (node (lf 1144036915530023070) (lf 124809469362224) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277083) (lf 6051225692985136201750) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3391835) (lf 999887088541499418) (lf 1597575)) (node (lf 2617548835) (lf 1135033558995271782) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1026933971449659446) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 6789194529629104635916) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 86865042718727) (lf 972880884343177248) (lf 13624369291)) (node (lf 3154485291) (lf 9371864810638310735902) (lf 3154485291) (lf 3154485291)) (node (lf 131406606491847) (lf 8043744298613848326220) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566565) (lf 720654011879129102) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 981880385204600878) (lf 1044938478783889446) (lf 1220629)) (node (lf 11879645328) (lf 1035940071326973996) (lf 11879645328) (lf 11879645328)) (node (lf 135804653068439) (lf 1044959917650018318) (lf 135804653068439) (lf 135804653068439)) (node (lf 140203773386943) (lf 7969714097152671875092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102815008776339) (lf 1135009369605242938) (lf 12752224348) (lf 102815008776339)) (node (lf 105016045559963) (lf 963865985285799982) (lf 105016045559963) (lf 105016045559963)) (node (lf 64328745951333) (lf 127558584090728) (lf 64328745951333) (lf 64328745951333)) (node (lf 3375405) (lf 999887088273063958) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3408231) (lf 103364428529690) (lf 1613957)) (node (lf 99517145063587) (lf 981871586225520670) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028805) (lf 1135032458745249846) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 104463000633356) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370651179753903570950) (lf 1134993976442454046) (lf 999907979665391648) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 9298194927933650157598) (lf 26941055082509) (lf 26941055082509)) (node (lf 925773) (lf 963883577471844430) (lf 925773) (lf 925773)) (node (lf 17249001705) (lf 7969786151448175050766) (lf 17249001705) (lf 17249001705))) (node (node (lf 84022336846697872777953286) (lf 918833285130780679) (lf 104466222546992) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 1035947767908483116) (lf 1482805) (lf 1482805)) (node (lf 1777817) (lf 1130531060154433562) (lf 1777817) (lf 1777817)) (node (lf 3383707) (lf 7231916391796985692180) (lf 3383707) (lf 3383707))) (node (node (lf 846764701211852940) (lf 112159112429644) (lf 127558248530024) (lf 846764701211852940)) (node (lf 16980091061) (lf 7527109350565335220276) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 127558584352872) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 999890386807996438) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 855774099891585056) (lf 79791760605869320014184452)) (node (lf 96218610196643) (lf 6862999530218191224862) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893214411) (lf 8412643141396086767674) (lf 13893214411) (lf 13893214411)) (node (lf 7449731119) (lf 6051198666989325418510) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 112155286667271) (lf 846773497975144484) (lf 1187857)) (node (lf 97318524510375) (lf 837768490630152236) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698602707) (lf 1035945569556414550) (lf 14698602707) (lf 14698602707)) (node (lf 1040507) (lf 140750240202766) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 113258757996598) (lf 1153029268558086192) (lf 5972893717)) (node (lf 103916265447573) (lf 7600869301964008489006) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389369947) (lf 1022408385884373028) (lf 8389369947) (lf 8389369947)) (node (lf 3260687) (lf 972881983049498644) (lf 3260687) (lf 3260687))) (node (node (lf 105014166282395) (lf 113258624057422) (lf 140750642446404) (lf 105014166282395)) (node (lf 175925618933792) (lf 8043708256622689763380) (lf 175925618933792) (lf 175925618933792)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 8560117995003019984918) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 1153040261929697302) (lf 548875)) (node (lf 8191210140627843104910) (lf 1035953267681312868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15369609413) (lf 1035930175722176566) (lf 15369609413) (lf 15369609413)) (node (lf 909355) (lf 7231844329804901122060) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 3441023) (lf 8560081971703559094304) (lf 5033271307)) (node (lf 11342766245) (lf 7600896314765679738910) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 9298194943326812946490) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 6493947546356924235790) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 139646903238700) (lf 1153040262869221412) (lf 1812127763)) (node (lf 7583703087) (lf 927843783054671916) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419007622332438) (lf 124803965747212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884832141422) (lf 6493947549655459119124) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 50031738707979) (lf 981886982274367546) (lf 8560172056890246201400) (lf 50031738707979)) (node (lf 11511025036863824265240) (lf 9297996778346138517550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761889) (lf 140754334122032) (lf 761889) (lf 761889)) (node (lf 3522847) (lf 7305604289999667413014) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3539291) (lf 8560036932408750424090) (lf 1335443)) (node (lf 11476983971) (lf 138547525812336) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 1144027563506122806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 7305703363693911605260) (lf 2056395) (lf 2056395))) (node (node (lf 9887797105876965343236) (lf 918821194462494750) (lf 140750106132512) (lf 9887797105876965343236)) (node (lf 3154468899) (lf 9298086841542593069086) (lf 3154468899) (lf 3154468899)) (node (lf 999912930287337614) (lf 9371909871923351961676) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8523800679) (lf 6493992582353198022670) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243022085866012676) (lf 1035923580867362862) (lf 8560181054193896308774) (lf 1243022085866012676)) (node (lf 3557187619) (lf 963883575726948396) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571222) (lf 1022407285298987028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099197104318) (lf 1153009475469443092) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120409073868939) (lf 927853678659469317) (lf 107764756742212) (lf 120409073868939)) (node (lf 105015911276715) (lf 9298185929530488422446) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304280612) (lf 140752723673156) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 6789140491931134230550) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3539303) (lf 1044939577490210842) (lf 319495)) (node (lf 1026913085091496068) (lf 1134993975837818910) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 138546787516470) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 1153029266142167052) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938927759) (lf 95666571690028) (lf 999917875270189088) (lf 96217938927759)) (node (lf 11068532859376786292748) (lf 810743593928343596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 925713) (lf 1026933972255146062) (lf 925713) (lf 925713)) (node (lf 16577798329) (lf 1153018271159943182) (lf 16577798329) (lf 16577798329))) (node (node (lf 118208171532435) (lf 1026919680013271092) (lf 103365904924720) (lf 118208171532435)) (node (lf 64324987297813) (lf 1035953265466703916) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765696388745191309338) (lf 1022413883174158368) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3260681) (lf 999895884231999508) (lf 3260681) (lf 3260681))) (node (node (lf 103364428988556) (lf 1144026463994478597) (lf 972886383914582086) (lf 103364428988556)) (node (lf 140200551866527) (lf 8412553066105004310580) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 5903597691702104670220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178809) (lf 846773497035620374) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646727) (lf 3424627) (lf 8560027928508030550048) (lf 1646727)) (node (lf 783718705347707014) (lf 8043591150937750011934) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198019) (lf 9371873833230728282170) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 855765302590472206) (lf 17114718415) (lf 17114718415))) (node (node (lf 139279) (lf 117656670355500) (lf 999895885305741348) (lf 139279)) (node (lf 97318524477583) (lf 981883680853491756) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 9371972930014716657754) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 972855591012335630) (lf 2089211) (lf 2089211))) (node (node (lf 10268893333) (lf 119855827861558) (lf 999917876343930928) (lf 10268893333)) (node (lf 846777897163571348) (lf 9297969756748374245422) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 140202699612375) (lf 1022435873675477028) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 8560172037099036901396) (lf 3195157) (lf 3195157))) (node (node (lf 122606352326807) (lf 1144027564110495822) (lf 1153040265150922822) (lf 122606352326807)) (node (lf 13356277955) (lf 963869283820683316) (lf 13356277955) (lf 13356277955)) (node (lf 13282128667113555558440) (lf 6051207673089068548108) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178821) (lf 103364160094230) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 140752387751958) (lf 77978150488493595035746308)) (node (lf 2214846481) (lf 1135032458745249799) (lf 2214846481) (lf 2214846481)) (node (lf 56630687883331) (lf 927853678659469366) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133264657432618) (lf 8560009903114404757516) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 9060139013) (lf 7231952427191074488352) (lf 9597722763)) (node (lf 11879653541) (lf 9297996769550045495326) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 9372080998813587701818) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 6051252710184853962766) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 95666437537838) (lf 6789194543922755797030) (lf 12013707411)) (node (lf 7583703081) (lf 1035930175722176556) (lf 7583703081) (lf 7583703081)) (node (lf 122610110881943) (lf 1022399588314824718) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884832141422) (lf 1153006176934510612) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10671579275) (lf 1035930175722176517) (lf 122058139467832) (lf 10671579275)) (node (lf 1531963) (lf 8043699246124900122670) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 6125039690877872898070) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3490145) (lf 855780696558796826) (lf 1089541)) (node (lf 1351717) (lf 1144052852877934716) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 117655261069366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 8560081960708442816524) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758472331) (lf 981871589111578654) (lf 104464342810656) (lf 13758472331)) (node (lf 3959775243) (lf 8412697169198452523038) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092016033906830) (lf 9371927886321861476428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 6494001589552452780046) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220755) (lf 1135002772669693998) (lf 140752387883046) (lf 1220755)) (node (lf 3959840803) (lf 1135020364117164076) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 1044959918052671508) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 738671708923527188) (lf 3162371) (lf 3162371))) (node (node (lf 12684894363) (lf 963882476215304197) (lf 140750777450566) (lf 12684894363)) (node (lf 9224227824150620029098) (lf 837768490630168628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307766132901) (lf 140752723689542) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 999889287296352278) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3391851) (lf 8560262112390119358490) (lf 1368199)) (node (lf 1368103) (lf 6862972508620426952734) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 8043699252721969889338) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 122055186677772) (lf 8523751535) (lf 8523751535))) (node (node (lf 113810124955787) (lf 8925921324) (lf 1044923081460252704) (lf 113810124955787)) (node (lf 26941189349415) (lf 927837185984806956) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839151171) (lf 9371981930616901648462) (lf 5839151171) (lf 5839151171)) (node (lf 17248755897) (lf 8560117990604973473806) (lf 17248755897) (lf 17248755897))) (node (node (lf 963857191877664902) (lf 98964972896308) (lf 882809992380973104) (lf 963857191877664902)) (node (lf 11363716797751741415444) (lf 126451354222636) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122610245066907) (lf 1022424878290599968) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 828743701471100948) (lf 3195149) (lf 3195149))) (node (node (lf 18144022454287) (lf 963883579015348302) (lf 122060287754328) (lf 18144022454287)) (node (lf 139650796044446) (lf 9371783757939645825076) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805324288199) (lf 855762003921321996) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391803) (lf 792716003963699222) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3187075) (lf 846768000148488224) (lf 1646725)) (node (lf 1035923583015338118) (lf 9371756724247253647390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504331) (lf 9298122885732774887482) (lf 14698504331) (lf 14698504331)) (node (lf 7584194609) (lf 1153002877996924942) (lf 7584194609) (lf 7584194609))) (node (node (lf 270353) (lf 119855827861548) (lf 855785095276462116) (lf 270353)) (node (lf 105015105904807) (lf 1144013269854748716) (lf 105015105904807) (lf 105015105904807)) (node (lf 14497235140) (lf 9372081016405773746266) (lf 14497235140) (lf 14497235140)) (node (lf 68727329366109) (lf 140747018567694) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805780629) (lf 125353386082358) (lf 140749300269104) (lf 10805780629)) (node (lf 31339772698647) (lf 981880382318624814) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612319) (lf 1022413883576811558) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326229) (lf 8560262109091584475156) (lf 3326229) (lf 3326229))) (node (node (lf 87421577519247) (lf 117656670568534) (lf 1153049061244076102) (lf 87421577519247)) (node (lf 14161600707) (lf 9371927873127721943092) (lf 14161600707) (lf 14161600707)) (node (lf 15638257865) (lf 7231799293808627335180) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 104463671722006) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 846764701210902554) (lf 1597573)) (node (lf 10805829785) (lf 126452763590758) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768226848774) (lf 112157702848566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 7231862344203410636812) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 810734803271188510) (lf 8560118000500578123808) (lf 10403045515)) (node (lf 15637815465) (lf 8043699237328807100446) (lf 15637815465) (lf 15637815465)) (node (lf 5302181903) (lf 8486430127586663841868) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 846764700405596174) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 918829990421299246) (lf 828753597075750950) (lf 14161207443)) (node (lf 11879694504) (lf 927853678659469356) (lf 11879694504) (lf 11879694504)) (node (lf 122609976631495) (lf 1022425976594284558) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358887615) (lf 6789122476433113088020) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14698111123) (lf 102262098051077) (lf 140752388030520) (lf 14698111123)) (node (lf 1414197357163397146) (lf 7896134300734210031662) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1892579) (lf 15235252316) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 855771900197208086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3424613) (lf 1153018271965249562) (lf 565253)) (node (lf 55528894341157) (lf 837756396002181150) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 119854284357686) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 8560117989505461846028) (lf 8389501029) (lf 8389501029))) (node (node (lf 43433863553039) (lf 86868935032837) (lf 7305793446681575456800) (lf 43433863553039)) (node (lf 12550758563) (lf 1026907583976079390) (lf 12550758563) (lf 12550758563)) (node (lf 925775) (lf 1035940071998275660) (lf 925775) (lf 925775)) (node (lf 2023639) (lf 846773496498749454) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 98965106638900) (lf 828759094633889840) (lf 1237015)) (node (lf 12148170899) (lf 117655261069356) (lf 12148170899) (lf 12148170899)) (node (lf 1777879) (lf 122055857823766) (lf 1777879) (lf 1777879)) (node (lf 3416479) (lf 8560036929110215540756) (lf 3416479) (lf 3416479))) (node (node (lf 10805747853) (lf 981896877879017548) (lf 140751985410136) (lf 10805747853)) (node (lf 9224227823600260169882) (lf 1035926877187260468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1062977070778040484) (lf 16846143580) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424565) (lf 6789149499130388987926) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598033) (lf 3375473) (lf 6125057710773940551712) (lf 598033)) (node (lf 56628540203047) (lf 8412499010814847860766) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107537483) (lf 9298077849736501100602) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 1153049057351761932) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600770206283894702214) (lf 102258474057735) (lf 1153049058693939232) (lf 7600770206283894702214)) (node (lf 91277957880799342247591950) (lf 95665028186156) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1761491) (lf 8412697199984778100822) (lf 1761491) (lf 1761491)) (node (lf 140753998905528) (lf 1044938477173276686) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 3825410071) (lf 1144013270325116980) (lf 1044939578966605872) (lf 3825410071)) (node (lf 103915996995749) (lf 1144052852273938476) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126021967331803290) (lf 124809469231136) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326221) (lf 103364025876500) (lf 3326221) (lf 3326221))) (node (node (lf 1288047087694594062) (lf 981897977524863054) (lf 17181687998) (lf 1288047087694594062)) (node (lf 175925618933792) (lf 8412634130898297126964) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076870068535266394310) (lf 6051198665889813790732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 846777895082197014) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384601) (lf 3416479) (lf 1153012774809681952) (lf 1384601)) (node (lf 3825541159) (lf 963857187447685150) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 981886980865081402) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 6789077437138304417806) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 125353386082348) (lf 104466222448676) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 117653515976748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14497120404) (lf 1135033558256975974) (lf 14497120404) (lf 14497120404)) (node (lf 1711436586065690716) (lf 5903633724897170210836) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14563942553) (lf 9060614198) (lf 103366441795640) (lf 14563942553)) (node (lf 11437512780695877238806) (lf 1135002771930923054) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202699514015) (lf 103365904982064) (lf 140202699514015) (lf 140202699514015)) (node (lf 3277079) (lf 140747421220884) (lf 3277079) (lf 3277079))) (node (node (lf 122606218076303) (lf 1026940570734198874) (lf 140752388292696) (lf 122606218076303)) (node (lf 11953940559313576148996) (lf 1035926877858742324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1049465172316979368) (lf 1153003977374351372) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293511) (lf 882787996511272982) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548871) (lf 3490127) (lf 1153030366324899862) (lf 548871)) (node (lf 7010483411371519295630) (lf 1135026961791287386) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15369543875) (lf 963872580610506806) (lf 15369543875) (lf 15369543875)) (node (lf 892971) (lf 6125039685380314759180) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 3359103) (lf 7969786161343779700768) (lf 1006739467)) (node (lf 3825606697) (lf 1134993975837900830) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 9298185936127558189114) (lf 51132458639373) (lf 51132458639373)) (node (lf 974899) (lf 8559964868217642598414) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 9060614188) (lf 104464611246116) (lf 1204243)) (node (lf 1450033) (lf 138546787041324) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788998) (lf 1022405085738827788) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140754468946108) (lf 8559964871516177481748) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 32437673615371) (lf 918836587625283642) (lf 1044939579503476792) (lf 32437673615371)) (node (lf 3825655833) (lf 8412553062806469427246) (lf 3825655833) (lf 3825655833)) (node (lf 1144036915261587614) (lf 1044959919931719728) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3359007) (lf 6493947550754970746902) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3440987) (lf 1153009475872096282) (lf 1204363)) (node (lf 11208532131) (lf 138546787516421) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1035941170838618166) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 846773496364531724) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 837756401035460638) (lf 103364831182880) (lf 7453250302387237781643)) (node (lf 3020251171) (lf 7896134291938117009438) (lf 3020251171) (lf 3020251171)) (node (lf 122609439662223) (lf 8412679180088710447180) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 999887087736193038) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 1026916381478387758) (lf 140750106181670) (lf 10182836929063844724740)) (node (lf 1466419) (lf 112157702848556) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 140752723230734) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106334) (lf 720657310414012436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 102815008776331) (lf 1135009369739460666) (lf 14899724476) (lf 102815008776331)) (node (lf 103916399648939) (lf 981880383795314734) (lf 103916399648939) (lf 103916399648939)) (node (lf 64328477483045) (lf 138004280098920) (lf 64328477483045) (lf 64328477483045)) (node (lf 3391789) (lf 8560009908611962896406) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3424615) (lf 140750106083354) (lf 1105927)) (node (lf 125906229436579) (lf 1026907583170314270) (lf 125906229436579) (lf 125906229436579)) (node (lf 729161) (lf 1144039658134208566) (lf 729161) (lf 729161)) (node (lf 7315497005) (lf 1044939576550686732) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723237347941498886) (lf 1134993976576671774) (lf 8560181050895361425440) (lf 81605370723237347941498886)) (node (lf 11068262641749675245580) (lf 1134993975838375966) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 630801) (lf 8412697195586731589710) (lf 630801) (lf 630801)) (node (lf 17249001689) (lf 792711605917188110) (lf 17249001689) (lf 17249001689))) (node (node (lf 84023517438318590189256710) (lf 918833289090400308) (lf 882808892869345328) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 119854284357676) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 140754333941786) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7305703368091958116372) (lf 3178761) (lf 3178761))) (node (node (lf 87971266199692) (lf 112159246647372) (lf 17181687996) (lf 87971266199692)) (node (lf 138551150198964) (lf 7600896326860307644468) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731273252903) (lf 140753059471464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473719) (lf 8560036930209727168534) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187975) (lf 3539313) (lf 7231862355198526914592) (lf 1187975)) (node (lf 127004935774371) (lf 7527082316872943042590) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980291) (lf 8486430117691059191866) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 6124985643284297842702) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 112159246352428) (lf 855780697229885476) (lf 1140973581)) (node (lf 105015240155307) (lf 918833285130780716) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134467) (lf 1135024762163953750) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 882783598464761870) (lf 1007707) (lf 1007707))) (node (node (lf 3825475609) (lf 117656670355510) (lf 8560181059691454447664) (lf 3825475609)) (node (lf 101716973625493) (lf 8043591159733843034158) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605901) (lf 1022413883442593828) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293455) (lf 104463537504276) (lf 3293455) (lf 3293455))) (node (node (lf 122606352326811) (lf 113258758275150) (lf 140752388128836) (lf 122606352326811)) (node (lf 175925618933792) (lf 927840486801653812) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454243941) (lf 1153002877862707212) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473729) (lf 1153022669743390742) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 122055857766422) (lf 286739)) (node (lf 8191210140627843072142) (lf 125353251962980) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 102262098051126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811083) (lf 7969714092754625363980) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 3473791) (lf 1153018272367902752) (lf 1812062219)) (node (lf 11879653543) (lf 8412553054010376405022) (lf 11879653543) (lf 11879653543)) (node (lf 129756131049668) (lf 9371981919621785370682) (lf 129756131049668) (lf 129756131049668)) (node (lf 111830139851395718072385586) (lf 6789095451536813932558) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3422773267) (lf 139647037456428) (lf 1044925280483508260) (lf 3422773267)) (node (lf 3288703017) (lf 963872580610506796) (lf 3288703017) (lf 3288703017)) (node (lf 122610110882003) (lf 124809469067276) (lf 122610110882003) (lf 122610110882003)) (node (lf 1720444884832141422) (lf 6789095454835348815892) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10404224882845061103626) (lf 981886982408585274) (lf 999907981276004408) (lf 10404224882845061103626)) (node (lf 12416622761) (lf 9371783754641110941742) (lf 12416622761) (lf 12416622761)) (node (lf 729121) (lf 124807187726392) (lf 729121) (lf 729121)) (node (lf 3178789) (lf 8559982887014198624278) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1153012774407028762) (lf 1597587)) (node (lf 12013854883) (lf 139646903238768) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 981902372551442486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 7969786150348663422988) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017446539126980612) (lf 927828393717252126) (lf 882809991307231264) (lf 81000834017446539126980612)) (node (lf 3959808043) (lf 9371873817837565493278) (lf 3959808043) (lf 3959808043)) (node (lf 1071970524325265550) (lf 8412697194487219961932) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523800663) (lf 6789140487533087719438) (lf 8523800663) (lf 8523800663))) (node (node (lf 1243022086067363844) (lf 95666438012974) (lf 8560262118987189125158) (lf 1243022086067363844)) (node (lf 3959873587) (lf 981897974504865836) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 124807187431444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9408965512754617893054) (lf 6493992585651732906004) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8043618172539877081226) (lf 927853682350473292) (lf 1044942878306795588) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 1035923579323858990) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598382910851810972958756) (lf 124807858061382) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3359023) (lf 846766899965755414) (lf 3359023) (lf 3359023)))) (node (node (node (lf 581639) (lf 3260777) (lf 140750240301082) (lf 581639)) (node (lf 8412526037914533249156) (lf 1144001175226777630) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 139646433361974) (lf 14564270279) (lf 14564270279)) (node (lf 138554371768524) (lf 1153030365653811212) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 113810124972175) (lf 98959536521221) (lf 8560262115688654241824) (lf 113810124972175)) (node (lf 11068532857727317475340) (lf 95661135872044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396716463577138528272) (lf 9298185947122674466894) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577667257) (lf 855785093800067086) (lf 16577667257) (lf 16577667257))) (node (node (lf 711652314142883974) (lf 1026919680147488820) (lf 122058408591408) (lf 711652314142883974)) (node (lf 11363716797751741530148) (lf 125351842578476) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104576584816600607743361050) (lf 1022418281220735008) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 8560081965106489327636) (lf 3293449) (lf 3293449))) (node (node (lf 103364831641740) (lf 1144026464464650316) (lf 108864402587718) (lf 103364831641740)) (node (lf 140200551768223) (lf 8486340042399976734772) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 6124958620587021942796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 855780696290361366) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187973) (lf 3539315) (lf 1153011675298037792) (lf 1187973)) (node (lf 8486285992611741450374) (lf 8412526032412612132894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 8412679170193105797178) (lf 14698537163) (lf 14698537163)) (node (lf 17114718383) (lf 7231790287708884205582) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 117656804573228) (lf 8560081973902582349860) (lf 2214731789)) (node (lf 131403519221927) (lf 1026919677798285356) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564352197) (lf 1035947768579670106) (lf 14564352197) (lf 14564352197)) (node (lf 2056411) (lf 999917874062229518) (lf 2056411) (lf 2056411))) (node (node (lf 10805780631) (lf 125351036895237) (lf 1153040263674527792) (lf 10805780631)) (node (lf 828761849185206420) (lf 837765192095285294) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245099679) (lf 124805576359972) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 8560181044298291658772) (lf 3227925) (lf 3227925))) (node (node (lf 105014166282383) (lf 981902375437156438) (lf 122059078991942) (lf 105014166282383)) (node (lf 13624713411) (lf 9371909858729212428340) (lf 13624713411) (lf 13624713411)) (node (lf 13282160193960348811304) (lf 6493929530858903093260) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3195205) (lf 122058408378390) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1153049058022850582) (lf 1138821)) (node (lf 270367) (lf 1135032459483644004) (lf 270367) (lf 270367)) (node (lf 56630687948871) (lf 963882476215304246) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958125) (lf 1153009474932572172) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 113258757996549) (lf 7969822190140798730272) (lf 10403029131)) (node (lf 12416524453) (lf 9371783745845017919518) (lf 12416524453) (lf 12416524453)) (node (lf 129756131000460) (lf 7896134317226884448332) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056419) (lf 6125039686479826386958) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 95666571755566) (lf 846773498109362214) (lf 14161191059)) (node (lf 7583703057) (lf 102262098051116) (lf 7583703057) (lf 7583703057)) (node (lf 135804250415303) (lf 1022405085873045518) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953183) (lf 6051252713483388846100) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12550660251) (lf 1035930177802911802) (lf 1044936275599786040) (lf 12550660251)) (node (lf 32439015923739) (lf 918829989012013102) (lf 32439015923739) (lf 32439015923739)) (node (lf 843875) (lf 140754334187576) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 6493974572352735019030) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3514795) (lf 7231916395095520575514) (lf 106501)) (node (lf 55528894275619) (lf 783713199668428830) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 1144031961552699446) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 1153018271025725452) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 981871589245796382) (lf 122058542678048) (lf 13758505101)) (node (lf 11745452195) (lf 981871587702292510) (lf 11745452195) (lf 11745452195)) (node (lf 647245) (lf 1026932872743518284) (lf 647245) (lf 647245)) (node (lf 7986667575) (lf 855775198195269646) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 1144009971790233646) (lf 846777896827027504) (lf 12147925139)) (node (lf 3959840787) (lf 1144027563506122796) (lf 3959840787) (lf 3959840787)) (node (lf 5973401673) (lf 1130531059751780372) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 8560027921910960783380) (lf 3195139) (lf 3195139))) (node (node (lf 10403094669) (lf 963882479369502796) (lf 118759873019992) (lf 10403094669)) (node (lf 9224227824150620029082) (lf 918833285130797108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474179749) (lf 124809066020952) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326257) (lf 8560027923010472411158) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1630343) (lf 3457387) (lf 140747823874074) (lf 1630343)) (node (lf 30239724216359) (lf 7527055295275178770462) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 8412634134196832010298) (lf 15638143177) (lf 15638143177)) (node (lf 7584211023) (lf 140746884349964) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198697611) (lf 9060139052) (lf 140748226527264) (lf 113811198697611)) (node (lf 26941189316623) (lf 963865983540641836) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151123) (lf 1135020364117442638) (lf 5839151123) (lf 5839151123)) (node (lf 15638143161) (lf 1153022669206519822) (lf 15638143161) (lf 15638143161))) (node (node (lf 963857191810515078) (lf 98963563118599) (lf 972881984928546864) (lf 963857191810515078)) (node (lf 103916265447603) (lf 1144040757645852716) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610245001371) (lf 1022425977802244128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 8560117993903508357140) (lf 3244301) (lf 3244301))) (node (node (lf 18144022421519) (lf 981897974504865797) (lf 140751985426520) (lf 18144022421519)) (node (lf 1144019321196232862) (lf 7600977391653600460852) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805324288167) (lf 1152999579327774732) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440955) (lf 999895884366217238) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3219847) (lf 855775199403229216) (lf 1253521)) (node (lf 1384489) (lf 837756396002263070) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9371909862027747311674) (lf 1679437) (lf 1679437)) (node (lf 7584161841) (lf 5903633721598635327502) (lf 7584161841) (lf 7584161841))) (node (node (lf 401425) (lf 125351036813317) (lf 828752497564123172) (lf 401425)) (node (lf 96218744414351) (lf 102258474139692) (lf 96218744414351) (lf 96218744414351)) (node (lf 14497235092) (lf 9371981942711529554020) (lf 14497235092) (lf 14497235092)) (node (lf 14020088513050675347548) (lf 140752387686414) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416393365) (lf 7516635141) (lf 140752387964976) (lf 12416393365)) (node (lf 11437233557518980268054) (lf 1026916379263418414) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 140202699579599) (lf 1022425978204897318) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162391) (lf 1153040261795479572) (lf 3162391) (lf 3162391))) (node (node (lf 105014032031895) (lf 117656804786262) (lf 122060286951512) (lf 105014032031895)) (node (lf 8338874188302428700867) (lf 1026919678603984948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257833) (lf 675616916093714444) (lf 15638257833) (lf 15638257833)) (node (lf 3162439) (lf 122058542596118) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 855771900465643546) (lf 1138823)) (node (lf 10805829777) (lf 126451354222599) (lf 10805829777) (lf 10805829777)) (node (lf 118211393167559) (lf 1135019264605519926) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941675) (lf 8560027917512914272268) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 810734803405406238) (lf 1153022670414479392) (lf 11476787339)) (node (lf 15637881001) (lf 8412634118803669221406) (lf 15637881001) (lf 15637881001)) (node (lf 12322920480632667160590) (lf 927853680941187148) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859763) (lf 855771899660337166) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 918829990555516974) (lf 8560118003799113007142) (lf 12013756563)) (node (lf 97318457376912) (lf 963882476215304236) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609976631447) (lf 891790799799894030) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304358756543) (lf 846764700808249364) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12550627467) (lf 102263507779642) (lf 1153049060304551992) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 8043708253324154880046) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859779) (lf 15235530940) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 7231844335302459260950) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3457381) (lf 828747000005984282) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 918821190502809630) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1135026961187029046) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 1153022669072302092) (lf 7315693645) (lf 7315693645))) (node (node (lf 43432789794827) (lf 86870344990750) (lf 882793494069411872) (lf 43432789794827)) (node (lf 12550758539) (lf 9298185920734395400222) (lf 12550758539) (lf 12550758539)) (node (lf 647185) (lf 1135019264605814860) (lf 647185) (lf 647185)) (node (lf 17114783975) (lf 855780695753490446) (lf 17114783975) (lf 17114783975))) (node (node (lf 47830836387863) (lf 837768495663366196) (lf 999900284157624368) (lf 47830836387863)) (node (lf 12550824099) (lf 1135024762163740716) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 1022405086678351898) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 6789194534027151147028) (lf 3449251) (lf 3449251))) (node (node (lf 12684894357) (lf 981896878013235276) (lf 14899707996) (lf 12684894357)) (node (lf 12685107381) (lf 98963563135028) (lf 12685107381) (lf 12685107381)) (node (lf 8707908163813707907236) (lf 127558583386204) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473717) (lf 7231871356900223533078) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335897) (lf 3408241) (lf 6493992592248802672672) (lf 335897)) (node (lf 88858040197222780681601030) (lf 783713204097630238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107553867) (lf 9371864826031473524794) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 5534689832924518449166) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 102263641554988) (lf 846768000416923684) (lf 7600842263877932630150)) (node (lf 11142328842871013457934) (lf 1135002771930857516) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1794259) (lf 981902374027870294) (lf 1794259) (lf 1794259)) (node (lf 135255501242552) (lf 140750105985038) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 5972893719) (lf 102263507337270) (lf 140750240481328) (lf 5972893719)) (node (lf 103915996995733) (lf 810743594062610478) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126020317460381850) (lf 1044959918857977888) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162383) (lf 122058408362004) (lf 3162383) (lf 3162383))) (node (node (lf 1288047087694561294) (lf 1026933973664432206) (lf 140753059168360) (lf 1288047087694561294)) (node (lf 21475295280) (lf 8486421107193269551156) (lf 21475295280) (lf 21475295280)) (node (lf 9076870068535266394278) (lf 6493920523659648335884) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 855785094336938006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646745) (lf 3441021) (lf 6789194540624220913696) (lf 1646745)) (node (lf 7046766631) (lf 981871586225602590) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688525) (lf 9298140900131284402234) (lf 51132458688525) (lf 51132458688525)) (node (lf 958547) (lf 855766402102116366) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 126452897726508) (lf 103365099618340) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 119852807667756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 1144040757645934694) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347548) (lf 6493929535256949604372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14564139161) (lf 138547391594550) (lf 1044938479991849016) (lf 14564139161)) (node (lf 1515577) (lf 7527109347266800336942) (lf 1515577) (lf 1515577)) (node (lf 1144036915530088654) (lf 124807187660848) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3293463) (lf 1044957169273602068) (lf 3293463) (lf 3293463))) (node (node (lf 122608365592731) (lf 1026940570868416602) (lf 17181687900) (lf 122608365592731)) (node (lf 11953940561512800755716) (lf 1135006070466281524) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909421) (lf 6125012663782550487052) (lf 909421) (lf 909421)) (node (lf 3342663) (lf 8560172038198548529174) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p37947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a76143828921394a6e2238449219d4a66020817701054a5e2ec845125054a56113824ca527015c1f9846508594a462248441218142f621d844121794a3e32585fca51b12841f9842c845b0bd41d8822d0581481e903928d08620fb4247528d889a123a903c4a1240d4a2e33484650c614a0e02a9282a0bf0a24142905ea51301541488082a50f0f4433783d4a50b06dc0dd8f1ea50709c401884308a47148c28e86a2a503015c2288082a4ff19dc86e50d9a1b21c7c86e527da1161c7c847527b8b3a1bb435f86a2a4f306c40da8370a4ef06f40e083708f2321dc3c8526f80aa49ba939c28d24e549d60bd8220a4e701541138270a4e303fc0818e24a4df09c400d80828fef21d43fb526d8dc649ac2a6839b10461a043a288790dfd49ae37187d30fb61d143a08879105649a62a5854d0cfe181437f454f8d1a153a933c6eb0c921c12932c6e50d621c52931c6010dfe496e43c87450fa621a41cc86110d1d180630086070d1e0e64928c86d10e61f5a926c671096948f644487d2a46b2224418520d8e7a222a904d2090ac133963728663055e1c4c923839c997b1654354864124691f5619c83708e7f1bac38443a196aa496c67e83a115861cfc67781990dd6498c2b98cd109be157c23484b7197916ee2cd85ba8e7f2d543ea873f1915287e1dc861f0e111cfe1d08ac3032e33fc92d8cfd19ca1cfc37592510e8a1e948df91a503e60f240e58baf01520c2415287090c660b323eaccff07422b0c5aa925b19fa3394926888b0e7a20943ea873f0dca287c154920d237e0e641ce81f3040a080c346832f066e06348538edb1fda1524074815b028a117c06292178ef621c43b1520d96aa33fc92d8cfd19ca469439fc6e507860f146458bfd05520cac1cc87d50fb61cf43a0888b10561c4438986850e7d339692d8cfd0dd60e845618cff0dca33946778563197a193438483c3078a322c5fe82a906560e643ea873d1116485a672c6eb0dca06649318ce511161cf43ea920d0dd6187491e8708a4c7137c2ad525ba4a21d1443c83a1158633fc372925b104a1cf444592210aca15a46778cbd0dde066467284690ab9496e3228cff24a21d1443c83a115861b9437c86fd0cfe15942b4925b19de32f4930c4df24bf1bbc234855ea4bb1984389525b8302066467785650a95493e3728710a45f1b94330845f0e1a1a142a44ce58dca15bc2b98ce519a21abc917523d87860f1491e8c8aa45f1984386521d8dd6483e32687088e7f182c2a443a1874220ac3a0924e874333fc91783a119fa1bac3848cff245e483c67783a119fa1bac372861f0c9a32f422e85630a9a06040c48c8b0e7e0eea907c3a119fa1bac37287090e0e185c30c861d241e2d545d78217243a0c2492bc8930fd30f8c3a1c7430fd1493e448924ea497488c41852398286076a1d0c6e52472322c1d0874510f2492a929c6fd0c0e0e62908c6ef24210e8637287d3110e1c4438986870d5e18343308ce5074233440c0818919de49063779240a4731b9491c88790e8a221c90b5239a4a61b9492b9238a4b3166c20685c2a4731b9492d92390302496433d867f0e22222c0d1873d19de20942a5525b8de20eec3178b55244215949068ceea4b31b940c092390dee17fc30287131116068c39e8cef104a153292bc339075e0eb45fe86a70df61bc42b2856919de32f42349212a4ab1a9c32286f8a4a71b9492982b9175e2d5433186450e26221c3a2887924aa0ce45fe86a70df1495637883b724724882929c6f10dca0ee41da8339242e2ff444386a70e8a21e437d92398aca48e2917ccff245e1bac37786f119fa33bc645923f8312490a917ccff0dca48fc64592510e8a21e41e18cfd245e15942b48cef197a11a40d1920ca45f48bc37e5251910e493e67f924d8dca485a91fc6e5247e33f492688790e8a1f4c44387110e261a1c3068398a49b1b94925d24911161cf43ea924b0d020e641548b54a49748bc37c52498dca4922921c6e524861d1443c92330faa1cf444592498e221c4c33d85ff0df148ce1cd86812465491e445924590fa1f52921c6e50fa6221c1cd86870e2148fe372923f0faa1f6c39e8741111620ac37287110e261a14357860b0cc2339466892430aa233bc908c4e508de4842921c181031233bc920c4e508de157a91fc3c516aa48f65fe82a924770cac1cc5239834633ba91bc595246b08f42d85233873a181c37c52318dca208c41287450e7a21e444586f70bfe1c32917c64516a948b63728663054a1c3c915c6151116215643e8854a4531b9c0c4839ca44f0c2433183df0e1e48963f092239112221a910c6450df9487e09d836ca43b198c389473f8dd633fc22e85630dce485c445873d104a21542a6854903021a2439f83b905460ae45d78b550cc6191c30a473f8dce33fc2b1845d242e222c39e88250a92134c672888d0e7e1f1444387450fc23124358833917fa1a8434a8327243a487c56183810a7a0dec09e852d0af212dc668521f83a20f6290ec3c91586486e10b921987020f8290bcc49242b1ac4388520f8dd6483c64582b90c621c040d192138abe1a841dd520f8dca484c39e920ea4271b94375888b0e221c4c357866119ca334427292118ad61562907c7d50dd62d54154839d0302483626f855ea417157c904c4eb09da00ca903c3f30869481603b807d0649) (ReplayFast.packedGroup 6 0x2e22e7c65b0b9d4fc634886d8a7df028406e53ed80a2015417f53eb8dce1ba463f53e98c8208f416447158cbe1ab438a53e7a33a0f6c86d53e59dca0b5c89553e38d7a14f436e53e182e605c436e53df8d2a05fe36c86db02fe0e4a9eec46509614f6e2a0852aa7b3137c35150b1a162127474f5023a0463e8c0ec8ea4a777150c36c47dd8fba1fac9dd53218dc64c829a2d22310714ab62cb865f0d6a4ab243dd34510f54ab612e85ce8fa7198c37192ac8e8b1d143e953d78b2a20e43dc85ad069e17941bf86daa7ab1a9431e86f98dc61be23e2c8730f8a0dea9e9c6b925e1437e8798faf06ea437a3dfc7bf0f5721943d553d19a5e35ac1a48d8ea79f08f448653378082010c3ea47af87ba4cdc3d753cda44a0f829e5c781031d4f26020803f038d4f1e15792b08df71b8c37d523b855e48ea9a6c4d30a954ab637c92ad269946868d091a8900b219440251a18b5246829e2c21707c14c8699087d2a78722143a183dea5f31b8c97c86f8a75f08f49d753c186861a8a9dfc339064e26949dec6e9055e0e629ddc89325ed4ee69a993aaa76f1a8427d53b58082010c9d9c339077e0dc29d8c34f107f20fc43287bea75f1aa42ca864106120a942d682c9275b20f443987a8a72f0c249cb53ab86520e041bc53a9a5561f62928d2510d1d4e9e44487aea74b08f46b553a38b52371a9d0c2791af54e0e9c18064a73f0ba417883bca73b01949c180b0a73748f43f053998082011427d5397854a0b6a503ca07272b137c27d539380de01cc18d53918a7a14a29c7c865107d4e3632d85cc8e9721c43a58064901b203403253818d4a18f42ca836f046a4e042d6538b907a21cc43f477790ea1dda9c4d351105121ae43e886b0d1d4e1e2b292e8a70b140c4ea474d8e9a01923b6c8770ed94e0e3aa8748a70320f4439887f0df11d9e3da882f0ecd358e1ed8d62a6ff04240a3537d82e6053a9bdc37b111a4de643987c4a6ef1aa4436c87310da1a3a3ddc87d0f751d7e43a875ea6eb1ab432d84af08221c5442385cca6e70aa495852b58d66141c95a85cc8eab21dc3aa537182fa040c04149ff8a8a1b724fec9ff13fa020a9b7d3510f7d1d363a6812910b61dc2406c74b10e220323c9c8710f254db691283dea6d705fc041536985520e729b3c15d02d6142a9b2c39d26be15429b1c6ef0cda11bc39786930ab14d861fa83ed09e94bc6376866f25e14d7e3ee87eb105948d637686bf0cce1ca2411d23510454cfe35b933e8e071bbc381535d8dd61c0a389c6e70e254d6e0818220a6b321cc40a535789be1562403c837100d4d563f587dca6a71f1c9a8c86510914d3e18482dea69b221c3e9870f8dca1c3c3438398a69748f443c52b18dd24ac22a7c6e9031248a41cd86130a9d4d262698548a68f1ba40c4854ca68b21f441952df8de20f2c33786310aae11d423992df07794ade2cb92b6a68703f406e52df867e4b7a9a0c6290d3a157a99fc14306f94b5e20b85cc906b20d496b533d867e13d499dc40300654ce62f38678a66f22243f0533586120f8a999c465091d4cc622a8082a65f1bc490583bb24260cfc1a092e2a41f0f0c378920e8f0321d43c052a5a54a0192905c6f10c5e0af415f920a8fa320bc3e8532d89a6142a3a2c7450f494cae42b8614a6531b043935327882e47ca388c6e30d5e1c42970c6f10d420cfc1a092e10ac14c962758032a6471bc42ad86a107791cf639e887aa5931b9c22e864325914c863a288790df14c7e15c8630a63b1bc415c83cb0cde1cbc34a83bca63703642585319881a123a98bc6a109ed4c5637882b9079619bc1da86950e5d4c4e3f083e2a623222441152d78dce15342a5860b25ad4c3e3728712a61b0f0c3788706943f1bc450f530b8dc6191418486fd26130f8c934c87b10fa1f8a7fbc1431fed20d6371888711161d1439e8879104a49a23a0c74110694c1e08c8156a60b1954932530389c2138c01953018de20f343974321a55a1eba18ec32100f20c72298c265060914ae29886930a554bfe3319264a5fb11c42368032a5f71b9437b92f9a57a4bde37286ad0cb61c3a97ac5970ba14bce2ce866908561b0c2f152f187961ca2977c293051a16f2976c59d0b4209ba42cc8590c29214e3a288530c29216642c854910571d0441547098de21c22975c6430ace4ba637292e70dee48be43c87451046221c91752e788be1984372867b0cfe1c349068548a5cb21f441252e388ea4b86239803288cf11ac2338032a41b483441252df868200ca96ec63b25b7221c3a2885d25b30c4c33c4847908e223296bc6850e194b562cf85a100654b4e357870c9003219440052d18cf24b3e43d887d10bd43d6145828521e94b36911885ca5971374297470987861c22964c88b0e7a2094443874510f2159c37b867f0a914b162ce92c4a58f195438652c58c3a16f2961c59b0c9216f2960c0d905720f2418052bf85720c0295ed2ad110d211e4398846a5770abc16d52b9854a0c2c16d485590aa185295bc4170ba14ad64248865102d4ace0808322a5630cbc1cc470d8dca1c32957c823255b222443c52ab90ca1ec2954c26d0cd609c2953c05504da19ac93952a590b61d32951c3ed085d4a8602a828f05d609b208bc4e50ab5045608b81150d454a7e19c83b48a271a5435085288a1f143c28986a2a53b4a7483f828b2119)) (q (ReplayFast.packedGroup 6 0x1b949a648698dd24da2432c6e72691218e371922090b7196495c4531856e14c2428c6e52429213e0d9928490870404192439d8dd20e722d5c5950b5517362cb85cc848300ec12042438076090a11fc03b047d0fee01e83fa87fb00f41fe40af806e02ba055c037015502b601b80ac816300dc0584149809605220a3c04b028d05160258144825700e409540c38092030a063c049018d031602480c4819301240644261809a0982131c04d04c5097e026825e825f00e409743ff807a0ffa096c039025904a601c81288837013c20d4419809e106220ec04f08391e9e43e87a6907721f441d474f91121d3a41bc88910851e1e4448786802b216c00a47f390b61fca3cfc85b0f3d1e5642d87948eb3216c3ac480f90b6213a3d9c85b0f651d9642d87648ff7216c40747f190b61fea39cc8710e711fae43887f08f3b21c43ce477b90e21dea3b7c8710edd1f2e3f587ca8f831fac3e047ad8fd61eb23c6c7eb0f19206641b8818900720dc401478b906e1e2a41ec865265520be43288628f7b21cc3de47f590e620f23efc7df0fe920463ef88108fff1f7c3ff47ef905e21423dac82f0f691e8641787a08f2f20bc3cb473790ee1cda3ccc8770fdd1cd643a87348ea321d43cc468f90de1a3a3a7c8690d1d01963a880648e931d3c03247478e92019239dc74700c9005639d80148e731ce400a47378e6e005297dc8930e1920960c4839b0d1a1b941ce86130d0e1834386888b10fa20942a8525d8dca49721ccc6e907310e6e374839a873f1ba41cf46ff8dc61bfa37ec6e30df91536373854c8aa31b9c2a845498dce15222a5c6e70a9516b62ca85ac8b5f16542d745b18b2a16c2977c05127dd4bb6029937ca58301449a152a98ae24d8a953c6ed26514a8e14692a6a53f015495452978b364bba94ac05725454a3633892c0a4ab014c98351df8cc24b4a08bc6ef022d464e378929e9b6b015c9464887851a4a52116c0a30459215e149929684db0154136426f80aa09ba138c05504e109d602a82748863015c218443580ae10d2217c057085d10b602b842c8867015c219472b8dda1caa394c6ed0e511cb6376872c8e4f1bb4393472f8dda1cba139c05504e50936021824c8abb1bbc2ae455b8dde156a1dec6f10779158637785608ab31bbc2ac455f8dde157a424c6ef26ad1c1e37587068467168411943f78b3e0fda06fc05101bd038e02880e28bc716742f1415180a605420a9c05302a5055e029815682ab014c0aa40e180a2038206dc05101b5037602880dc817300fc05c414f80a6053a2dec59b0b7917062cd85c08bc316742f045df8b3a177a2eec59d0bb9092e021824a84a7010c129424f8086093a128c04304a1103e022840e876b1bc41da43b78de20eda1dcc6f107710eee37883ba902b1b8c92a45bf8b3616fa2e1c59b0b851c1637587048f631b8c9f546f78dde4d02339c05525d911ee626867308f6186c30b8b7b186a312454286b928161c9c30a84331852503c060841700f245a477585fd01f216d47278b05058a442a30ac571187a15942e8cb050b9f085c985447b989230d43718b7b189e1c5423d85cf280650222e7c88f10ca21243d8861d0c2e1acc32f85970ba2104420b8c29095e02ec17182a5160911eea048c490d662dec32f86e3189e1c5444788651092165c2e791df0c3a185c96b8c2926ea215c443888910f220e431982d50c2a11ec03c928f183a15a437e447b8dc625e404180db0bf6025462186a50b561bdc1fc847b09223072339cc49186a1acc5bd865f0b2e31346da940d189e19cc97b888f111a22444328873106e212440a878b25f6179437085352822174428384d109a630f48c99177094a45a28c9cb7b150a0b5c8c95411989230d4a0692fb0b8e504c03c9410a8270554a068673150a504c1ec8ffb03ae088485d541387b247742548ee4a5f7502497d8a84a82309cca08540d986a312433684331852105c8f9872523a136d66248c4d281a36d4a048a85186a4bee5bd8c4f0b2e1acc97b888f10ca21242e7865f23be09544bc82d525f6310c2fd808307b24f9407d9405842e42ea97dd2f7111e219442b8887111220e42cb86e30c7a1a942d592fb0c2a0fe423d8459091e30728efc3d923bd36d637686b90e4e36d42b89413187a15948ba4db596f630d46248a85086630a406084171dd636d4a0280e2a8272dec1848b04a81b3134a0685e5282601e4139940b2821504e2f28c49186a1acc5bd865f0b2e1b8ca07940b189e1c54447886510921744208941104ea00a406d84af08de119461e92c9183950461ec912aa81f2dec61a8c49150a10cc61480e10182105c77547358e6a0052a06c5e5189a500ca05940987b2457aa01c5e50dc214d462485c7186a1acc5bd86e3150a0b5ca058c4f0e2a22344488873106e20543c5850709a2134c61e9193a3265024a0186ef042603ec0ee8eeb1dee0604946855ea327464c110940387b64324755940321b5502e35c86daa3273b5c8c980db005610c2a04ced7232610cc253919ca80f036ca02c09f01430284318412780ca049c3b68748a807129c2195401a8020c341898adea8032ec41848b58a7ff10c42cf83f50d454ff6351812327f14fee31582bf057a1a8c273c4e709d200ca9fcc62b0c52029c96a53f7a22e44dc1ba8fcca7eb42b48c083db22a54fce0e781c9012e) (q (ReplayFast.packedGroup 6 0x1b7435185e50bee17cc621863d0d4a1bfc4408879271e4c442d5934707f2303c27c833902ee0e4aa24c0bf0cce1afc376859d0bba17cc621863d0d4a1bfc43c93110a92134429f93e2a81302fc33386bf0a22177436b93e292f708bc1364977a6fe103c27a453f8d4614bc08d83dc8a571fac1ff44bfa5ca152205fc4bf017e11bca048848817f30f425f9409017e3124995852b189e30d423d92f68a5701fc35e853f083e14aa25fcc29281202fc62484bf187a4d942348977186a105c8f9843507ea15624bbc07f0d7a14fc272852d2686158225fcc49185219745429409017e10dc03f859712ee25ec9b28477289230d40aa86b3082e405440391f3027e484c97a8435089a09fc1f491e7097e511e1fd87df00c95026a2394492812313405f807f00f62a14a2685710e0e088410b90bb07860f52a26c07f02aa30d4040807b12f22a142c186b90a865132a23d409189a511c6145409817e01fc6249449186a05542a1944f189e160c97b888b0e7a502426f840909e9513e2a1808100fe01ec4bc8a850d7251369dd92810442085ca25d0d12192140c7d45449817e4f5e4bc86bd0a7e020403f807b09ba4eec940845527ad510e15c8304a87f19242dd540f813a036a9ebc4f90a5e4c9e088814ea4cf04641eec171029d02fe05f8c4907ba30d4993932b189e4bdca07847b91164b94a059375189a4dfc60e43dd950a02fc23d8c4924ce0f746275365983a12dc61452678d7a2a1499593d718522dec9b280c100ee038477b5053853e17f205fc47b06fe312454280bf189e4bdc2e8c8930e864f121eed2f711261d0c1bf93c4817f50fc61a847b18922a141ee8c3d0ae230a42198417042e43240bd8155044212fc25b900700f203ec07f813f07263bac7278345017e076405690530eae06c43b7812f1ee10f7635c943f186a11ec2a385810ba231341ee807d0722510c0bf43dda87e30d42a385810ba2313462486b308f60f7493345d1950a15949f585d116f550fe5428577185250fc6269447a6fe511625b8c1ca887500c2fe5441877e0eeaa1fc56d187a15942bb8c2908be085ca1d9347181e4f4ca1ecb7b26162c12a1dc82b2873220ca035437a40a212e14d8392900f117c269884510964b9440388190aa2127c0ec850ca86b0c0418182b704e150ce2839359104d50c615c83b4a85f0cac1cd526788f61ae436c829f0bfa499c1e2839287bb4dfc60e86cf0a6a2a142b8866d187a134c9ba8827105a4d643c687430a0e104410b83dd16f64bc4607818903ba02eca0c84ae87bb0dfc582830907b950b6582942b977e509611e92dea843027407145419ff6140c8eb447b88f61504a10932700fa31249958c4f25ee222c39e85450dc217f4a018c4d2816509461e54218a8211ec03e9421189e160ca158c4d26ba19242fe85450dc150ae62492f711161cf4a12c07d0a8a1b842fe9425281150a62b494278c861bf2a12c4df2847103427a542188f61ae44ff454188f61af42a086dca83f192c98c541d813a4b02a0dc09d01b9506630e935ca82f19bca0ac6b90e4d504e29a86e0a82311a42ac54038c924d7223dc47b1892500c9958c4f25ee222c97293e3186a5044626937f183a4dd4a075411a816503e61e940d88de2122a05c56523fd500e9f19326a7af19bc95353279852312461a8433264d4dd626988238ac64dd223dd3e327ae11ec6249403189a208c2b8846f189e4bdc44592450e0e2c1426f855f0302068c1e28c0f177e0aa4195839e904730d45428c3d0b06134c9e986b9181e1b740c48535042e4dfc60e85630a96208c2c85403986a2a1462493eb189e160c97b888b0e7a500ca04cc1d0ad2501e4318b04a80749840c08c4925ee222c9f7d2450346303c4348b04a7d715c49e98c3d181e134c2b281890a9649ac9579220a7af4f5c9f18586a7b315a432186fea683192c9a053d7a7c616046248c29186a105c2198a85042e4324a05822100f212dc2fe8c1d273f192c2349318a73b4abc37d537d8c86159c9be938da55e1bfa9c0c66d254d1c163268704a6ff19349ae537d89a6159c9bac45d0a914da63268492a6cb2dec54287270cda30a40608ef701c2038c07d8027013a436c0a7905903a640529b1c2170b214d5e14a8252a69b0a742fe534988be15229a1c119029d4d0620685ba8a5714ac29484e9029d11ee9f1847aa67b0abc1cf532b8d724ca6336872688f70c7423d522da6b2141a42cc2a5107912b631284ac88f725f423d88592459347e1f6843090b31ae436d85e5186a31245bd865f0b2e2a149ae86170c66192432687270bfa30745828079054a21642198c2901c2105c060921308b6347c96bc855108921662b88c3d0dce134c22e856310b148b69948b7b189e30d4624897d08f61acc2cb935d0c3a18cc3268c1d160a48b422e845b187a30a496b85e50db61a4c383855f030233941e18c0ea5af0a9438a888f2556197c2cb92d701764d3a994c97d08f64c1e30b935ca5bf1aa49eb52d78dca4dd295cc34126794ad601b939ca50b1b8c9c0526385724b7a929c6e926c948ee3719262a4671b8c929522780a2501a904c5972569180e37792088c03180c30052218dc648ca90ac6e5244d484e35992d6a40f015c90348898de2484a38ac6e50e2921f637793d890ef1bc49cf48758dd248ea439c04b26fd21c62cb938c90df) (ReplayFast.packedGroup 6 0x524aa5ac3bf232552ce5f084b717cd524e1df9492a9630ce49fd9192a95f117c332849ea95b0ea435154ab84ba4cfaa54c6ff294f4af492754a5a7f60eea307c60f0a91528e353949ca9431ae4395549f812a00caa4ec6450dfd526e35d85e2a71b190c9c6549982da053aa4bc25d05b552563228b26a6a74d4c1bc549386720eda42cc66510b1524609d84f8a91f0afc1dc548d8bca177aa45c6a70df55226060866505bd521e0ab925502360edaa42c74f10f1520e3a58762a9030cbc99f547f84ba44aaa3ec14326595196197839aa09749ac1cd4dbd82e60552347c7c10d1d31262328580950b0a44139453f8bca16f205fc53f1b7a2a14a328c3d017e14fc10b947d0ac630743268c490e7e0f0c1ea904b036a42daa3ed465017e14fc8ec83d5078646faa3dc07b081d5196a3280bea8f30c741849170a8ef04ec27b54758e7a1e22a39c6130aa151c618483dea87b137427b5407880613d205fc53f017e36f626f855908de11a49b240bf817e1ccc29f8c4d187a15945428dbb1b7a1ae410b90d323b251c461a84d30aca501c10b856510f24c442a58189181e0f2ca1e547189ba14f427b852d02ea04540a7500986720db2777d00903ae3bbaa35c16f029d4fbe3b68746a6c3068c997497b8346497a29fd46b189e14fc542897b189a137c10b9361186a161c357846f249e157c445818127dd4d8629f84df0ad61af429e8c2909ea13dc92e8139026a224c0a787430a5e0f849b0844d085e0dfc36f85f3081e193493081b90e7d51be3388630a497493c9258590a8db0e941ea546b92f63134a32c731017d25ee29f80bf150a1bcc4bd8732a8730ce4351497b8dde25f44bc85710e2e30a4a1c8569183a137c930897b034606840ce8c0f25aa1a8c193926103025194a2c5439842e50e426f87410b2212dc29a8c1d24c213dc0d881b9214d21ee43d8590a8a30eec15c83d8901b2034267453f987a2a1429f85830b0a51442b28563189a30743268c4909ba1cfc1e183d5042e14f427b81bf0372407aa28cc3d28a2307454284dd08ba313c35e853d28d63134375821728da062460783c30e7e13dc30c864902761a8c6218b05177e0cfc11e825121fd51b62a6882d10561e3444881db25ee04f41d0842b0a5d51ae29e86bd09ba313c964864325ee0e8421586690bba14bc28e85e518861a949ec8881271e16ac1fc84f9264f04e49935451817e5144626864d0e7e1374542853d09ee085c1e181bf07aa42d2a28c6f30e65503631e86a50dfd312632681890e12303a29fc0bf0a7e1cc46264a1f8786287a4bdc645160914fe54280bf187a159438f87170dda14fc2bb8c3512f6134c10b856512fa25e4a329407110221e4441938f26221d042a4854b0b2218143078181031214d4a068c0f0d663124582859d285a310ca2886a1077a51a615e9467857e4c0aa28c6a309ea0ce41fc9450a8cb1a9c3528bbf18864d04206945d8da250ee09d84fca81b1b9c4be8979280e21fc43c886d26220c9c2a581810312303c1de862b057a0afc98186a292f73074a1d93748a7f30f42b28c290b02117ca1d84dd0a7a152433f8b050c8a218c440938f096e307427a84f707f2103409d94511885147635d897a817f147405f940d017e14749b2847b88d2212205fcc3d017e1474a2e9231189e14fc61a86af08f6493aa2ed231189e30a49b2937f189a1594974863d188650b62f99340a4631afc33387269a8f191437c4615a4621524302860b0dfe4af4386451d8a3a18542b88c4f0ad630d435784df08de02fc2ce86bb10fa351c62687070abe2c141d48181181e0aa41ce93eba48e493a6a3c6150a3a15c462784df08de157c0c081a32486303a31fc5f30db5185605f851d150a30f430a853f0b050bde17b86308a7f137405f86c308562a1429f853d27c61bc42978c0f02e206240a781191a8d18562bb8c350c2a31349bf8c1d26ea4c4431f46158aee30d49f5861516f54f7e91185490c161c329ebc5e50db114fe35d859d085613749f1853d0a7d18fe35f9403188618fc38383c507862efc1958c0e8c7f4dfc60e863f0e0e0f14a16497b8be617742f086170cd64a5ca2e826c92ef137c27a451d817e1aec61493df189e1474377859d0b0e1394351897b28ca31349eb853d12ed5196621863d0d4a4974a31d2bd0df125ee35d85f30db214442ee85e10c2e19ac94b897a92ef25dc9f154618456092aa2fc64f0c61517611385bca8b7141c12a84110bc551161959458a8570fb421653df8a3a15b405f92350d7e30a42ce93df188650ac626863d0d4a21f4a22832724c206041d79459181d4cee09d833b267613eaa2cc6f928af4d2c1cd542ba6fe307431f887d0e0e0c9c58283a3181e0aa41cc923d078a50aa9efc6bf0be64f7ca2986d8a8ab06fc27e54538cce1afc22784570bb94f7e33386bf0be61b6c2ee85df052210b41fa83ed24f617041ac93dea8a316c411e8bbea89f137427a544983a63fea28ecc29017e16142c086ed0d7e199c28e807b00fe020421185e3289202fc35f86670bc648d454282f90442085ca26d0c9093a3aaaa24c0bf0b3a512228ecc290b0a14742c0544984da08bca04c4dd0d454d1e149826c8a3b02fc35f86ed187a117c2ce94090a3a313436c86dd0be613744bbc53f085225da28ec0bf150a1594a24851d0aca1afc376859d0db2)))) (q (q (ReplayFast.packedGroup 6 0x166c2ce806d00d617f26cacd9507b6361ab15cd5b1b220f6c6c15629852e093ab13cd4f1a920d24695562580fe01f42fe558d834206740195413a6e64e6c1f14521809614847444d298c2e187c18045219a52349c027804d1dd63ae429085d90bb61b6436d85192b194a0e11783428a43013475c804f1dd634a4693941304e200b411785212506054aa09c04f1dd6020403e94131de21464218802f02a5504e0268eb905220a4ca09452789ba138c0a945218a42149c351528380fe01f49415623852209c2b10c2270495587e35386a516d1587619f82bd0769586e2f193470bb958662e182990b75585e26284bd1721585636486a2ac2703fc249561181f6503ab07c05300a20842970c1a925c206a430183bca5c31a8497046038c5e0af415f8602ac1b134c2a8560b8286403ab04c29704a5581e2ce86c3281158163b28784abff1abc26995feac07518c3865601847a1a3aafcc4d32bf157fe2b28614a427165c90955fd82de0542afdc6a10aaa482c1de55f98aca4abe37f92af269157de336857d26014b3e6a392cf25b157d619486b70e9d4bb621594c32bd214cc2f192ed052600b413655f38ada1cbaaf8c73126fd57be0a18fa4abdb05c40aa4837906e21e2af5c077029d4b862b0847525c157a621586c30a51579e39e86f8abcb4af492e528b8b3a4a2aaf1d22325ed57869aa92faabbf179c32992d8abbb050c7f455db8e1a18341cc55d986260b22aebc6c30bb94b6631d92d888ff11fc16655d590a61e92347d50f06521a3aae9c29904a5574634984e10db2573e22a840eab9b1954a8e55cb8552545aae4c5f30dbd571e2b293491056220c37e55c58d0219ec33f937926b20dec285837f0a6a1b72ae1c417241157069cd83deab7f0c4c1ef55bd85520e62addc22704d9519e350958728ce0eeaadcc46908e6103aadbc3f9092956d60a18fa8a5b7179496d870cab67103432585c306d213eaad8c36909f956be2db84f8ab5b20ec42f55aba4461c32ad4c7ad10cd04ce19e813306d9569e325848eab4b137ca3b55a38bce16aaad0c1a924c1567e0d19260ab3b103427d559b83465666272925ea9631bc4a585597909a1f2c1be5595a5da564e08d811d2b231b2c351558f83b254aaa75c431085a4a4ca75558d82e21b3cac5c1530ed3047408d86a280230044004849d018a10643ff8768ab13175439d549b821204aa24bd49b0bf9124624b861d0921561e19f82bd0775561621c83eb02521dd41fd55838b8e0982ac0c02901711e8e2e38261083a1ffc3d145d58eee1d440a2825f03a20b4c06d45178baa145c218557f81de00dc02581090e9955f630f862f092512ce0bd80fb266112b625684b2a9b3199c39752038e921ed418c40af815e505c86d858f23fa480c18e91768ebb0fec3ef875ca407480c36b93e6a0b301f4a6c40afa0b2039408180ff01f612f42628ef722ee396c1868313010e02baabcc30d22e9416635c872b2af205f411081d103ca07bc82c557b853a1b6a82cd0591dee12f426684c529fe023c3b08755015a396c0e091c6aaf347f42c491feaaef137c0cc855aaaeb1d5c056557388a210caab8c66d27b955be34984f6aadb19bc1e7872caad7185c31284928eeb1f7c3ba556982ca54f2ab3d23d2acb1f841f052038cee480aab1c58d23fd558608c92ecaa2718dca89555f81020c8aaaed21924d2556e31b95598d4e1be2aabc82f0fcd5556141803b0096057495255538fa20e32aa8c6bb0d45552627786a2aa1703e4a855529aa92111ca9490b2aa9f04a4aa6c76f0ec5552e08f86a28f2f042409443618456093a11fc22b06c2092a030c06100ba018c11f87970ee61d6c09580090155550e030805d0016003caa15549889242e2aa3c0790bf955162ec85fcaa8702acaa0d4db025154fe114824caa7b042c09440afaa5a54c4057553b90e654e63bc95378eda04a2a9ac06100c6090c09787970ee554ce1ba822504c554ae043952aaa631d543b0552f825653b40a3552d810e031aa95c0c52a4a1d82a94c6d12175549e0868191028e1dec3c155258eaa02b2a91c7810ea5548604a80f901b91c3e911923d0e1d547e3f187e1248a488c387551d8dd25464a8dc83d0fb2223c38755198d061a2ca8bc70d248e0e62a8ac295049d544e96886feaa2304ec1b68371052e0932a87c32907020d3aa86c1d702b653fc08687630ef6051a998c0452661542e04a80b8aa130f4c06c83d4aa0f13942965505a71616aaa81c687073154060868144a9ff023c06254fd81ea03b474c54fb8e921fbc2f85089a112163c8b548718d5a4bdc4238870a9f30abc16f4d1f889a347aa7bc225047d53d635b814303be127428654f382de0552a78c0fb01c153be09594ed8eda1de2a75c6690c6153a6331870c9d3f076474f54e78f7a0d42a72c4b71951538e1a48e0aa9c30ae4a5a54df850a4a92a6ec3cb05724bc434a83bca9b71d643b854d980ee0c8aa6bc2b90779207e952881ea9ab050c35b94cc903f207c29d54d38d5e493aa68c11902a1533e342860b0a9153361c0832906f552261529488a997062491054c9842e48e2a63cc69096e316aa62c3d10e514f5e29a93d6a98719a4361842b0bb9530611e86a90b5952fe309839ea97b198c98754bb847a0d3aa4ac643292952e631e8645169d52de33783cb0e5d51461df833928a2) (ReplayFast.packedGroup 6 0x8400c817d0892018c7e685d722925b9c04180e5020e5a5ab73c10708a65bbc8a345d780c63f34025959322a211240be96cb1e8200e402f8021003200bc6bf8d81089e020c07292a50ee254f48198121023e453c22785110bad018e0178d7f1b02047408d80632292113cad74063ab264544224817d2d963d0402f81070042006402796e7228e114c0318082adcf046481996e92ccd5b2e7a0815902ca058c7e6914b226e35fc6c096af8d9e1da23aec4830eba5b0aac9d59300425b1c8a596f12d5d564e7a08d7f1b025b2c0ac81652b263f32b65ce2701e63d0471396cb2dce041c09487710eb235fc6c080ad011240cc090811f2de656448a556f3820e017cb3e56f188ae54e2b77d5852dd312048a65593ab26452ab73c02d009e01348a496ed222d5a7675e96e9229d581e75e80490e9956be28c85d7aaa210c2031c0e50e99017e02f91370516454413e911704ee00b46bf8d8100c6175c08a5217a42e0512a9cc17d2ce9018e02f8063067a0db2031c02d00be44dc14190e504fa445c13b824f04e2017c89b828b0be6454202fd5af22a20a14872802d04ee092c13b802d2b5e454413f911704e20a1487280210032009c981805f020e35fc6c08345067a04dcb4e960724f63d042ed812b22921dac0318259aa72452a031c7772dce3f34031805f020e0964b32849903a2161c8a755af804200640168027260609dc6bf8d81026a3d04b7791492dda445c13c90e52b5e1b34b4e55af8dae56bc12756efadce3f3436b914b0a061b5c8a5806300be54de083881d8a7654dc40e45d78bae09c2b76c5d904e15bae2288430add3129c06e56e784ee5ba489b81712dce0e4ab74c277005a35fc6c0827d0516445c8a896ed04e15b9eb73811d1afe3604b75911704f25ba487256ebadd64544b738d7f1b025bb62eb8768add75b9c08e8d7f1b020a1414590e5226e5ba635d969cadcf09dc01696e922a209fcb7356e99afe36043b4811102361b341b6425984ee1ddc3fb8107005a140c0a4841d0b8a0964b73c271222d5b960eb81d51f9a046481956e382fa03ecb70c1f104415b7e043808f1c4e5b760d99032ad8703cc24180acace359c427f95392296140c7e6914f02de07b40aa5671ad8e452cb3896c31f995b6e0f0814eadb3121405656d781e65b5624296c9811202b2b63c58922995b0ea9c851b02de35fc6c087692d86053ab38d14d2ce2451c2798f4102b24534b38914709e63d0408481290ed61ddc43996c71c4e5b2cb6456c783a203fcb6356c9a29a59c48a384f31e820424094876b0eee21cc0e887710eb2389c07980ad010e5b4475e567188760fac240967107f6126424e87eb1d7a453c3ab80fb03e20374a9080851c4e5b0607980acace31204b3856bf8d8215dcb3756b388761062a9cd6b302fa5afc81996c11f9a54e4b6481d92d9e3af2b69c4df0abd5b460be96cf81f60882b64d5392d7e40ccb608fcd021a5accb6480e501f603fc75e8e27011e5b2c056952b0ea612643c0914f03225b362a38580ad9712148a656c9aa725b1eb5996c582fa08823bfc7d10efd54e6b59914f03e645126b8c1592a7235c2b60d6b302fa5b0409a96c302a15b06b59817d2d82389c07f82212d8707b48a756c1ad7e02a40e656bfad6605f40d981b11c4e5afc7e694d183c25342b5fcf41229a05f4025810902b204a43b8875901e6121405680871d7a014407d81e3229e595c8a4843b2b0a1d348a38277008a114c04156bd83ce0882b5dc08701ce0312b5cc2f922895ade3b48150ad6b1b1c3b456b3a1025ac62c6914cad5f1b5c36893f4ad5b113c21656ab89020feab3cc1f52cf15aa614c9280ad4b1d543cc96a4ad4f137c2ad472d8cda1cb2b52c48707f6003405656a38032008404156a184560d0ab4fc017003e020ab4ec3590d455a260fc9688ad37121c056569980ee01e41ab8392ad2f012c0ac874cacc31da4b30569587de103ab49c6bd0d7610c2b48c04f07d6511ab47c3ed1a3e10b4b46c6690bbd5a2e0b0953c8137026404d8630ad131454b3c56878b6e103ab42c28d2c415a0e24e80c4ad03076416b80c2acff0764a7f474d80721d32b3ec03902ca111c3a6567b83f6503ab3cc17329a159de26e8532aceb00fc07f8082ace71e143ac80acace310e41f5841907f61e643fc566f8cda1cbab36c3cf04d959ae2bb94b68e1f0aa438753818aee4e02b34c6b107024db438642f385d20bcc318566782165612b32c503028d598e08582d1869204aa163c2c70c0e0b42b30c1730a2a0542b2fc04d087e171c3a487a104c55976219843500f600ac06f565b894e10b2b2cc279044a090ab2bc4a72835595626e853d09f1000e3f892a500061062b29c08f018559466bf83db1b1d543604e92d4a743140c074950c9ae304240a24d659aca4e846b8564f8ee204a2b26c0f9012a036ab25c0ef2c93022405555158b361684a8a564783e20c12697cd2f069235aa6b2c28504fe3592b22c7470eda04ba6c3c3672c5135ee04a80de9aeb35d46c3827b1af535d6144827f1ae958ce2279632ac53166c2d09628ac8748f43dc56418b523552b1fc15b028d58f606784b0ac7716742d082709b6f163c2c68db6ac73166c2d08299049d58de269854aac6b1fbc3a456338b3a167c2888430a7731ad4956825d277158c6257857eac5f222c922839aac5b)) (q (ReplayFast.packedGroup 6 0x59ae360966aa9ef09e4a7b565783fa595a909c65d242554b6073952cae3f0a5412654fd81ee53f2a4ac637292952e631b94b890e70564439571d8536210aaddc28d2b75148602485209af703e46bd54d98d7e5362a15c44d28554a8e11392a2a52b113494a48878086221ab8dc67101b20c12af0d5e125615c6635f961aa457165c91592f6ae2f048405281aeae2b0c34b87571383ae3b4ab88c30d2786556ab57c33d2d5d518ea319264ae1f570443a570d843e0874041570ba47a0e62b84c4690ab95c1e2ff86072a2d5c162bd94d8a6d70a6c9b55703881e00ac05c5701852a0c92b7fc86b0f860de2b7ec10d02915beeac0824cadf3012c0af874a848309fc2d4822504815bbe35d85dcadd3003406356e783fa506ab72c671095d001e01e87eb0e96001c1fd56df869204bab6ec2d72ca55b2e0ea9652ad7302940518630ad670d24b2c56af867600cab4ec03104995a5eb218350a8731bc4a1c56938cde0f3c394567186760cf497e5663833e066c96a5607861a19e290bc6930db90c0eb3f810d242d0bee181862705f556be32c82deab27192439f554ba32654ee30f873eaa6f224c987520991164914a3250338aba157c27285869b0348e43c6889324c935c691a85fc8ffb4b541f686a3067e00ca3d1c6352b451e5e07d941a8eff13942b685588a2f214491c878b112110f620b85e7241104762af81e70ab1018e11e90e480bf04246b8405d82b21e5a001c11d0efe01747e681111e82018c03e807900be041c0019149009e453c3a680f52dd1000e3bf805d1f9a04447a0805f020e5b9cb03802f00c6020400184ff2cb6453a20ec7552d91000e02e8fcd0006452c0888f41023a1dfca9b40038006452402e8fcd00c602040178d7f1b0256ba08ec02f00ba3f3408e811b0a2d000e02e8fcd023604746bf8d81000610f421f914b2b224542001d14f00ba3f340888f410efe018c0019117051a43941489137023240ccb31805d1f9a04447a0803900be013c3bf8771254a03d484081ed2a75000e027877f00ba3f340888f410072018c03c805f004e552c75e959301ba126400190e5053245442e3841d0ffa1fdc3f7873b099a17ba001d54b1d7a013cac9806300f2009c06e87a3226e12643bf805d1f9a04447a0805f020e0d240958771000603d4b3890808f47552c75e802700c601e4ac980db05a6037424c805f052e0a7c8729151044a1e8aac9c05d1f9a08048a7554baa9601747e691450406453aaa5c05d1f9a0464819804f0efe04447a0803900be54ec84096e501d21d2c3b1964aaa77018c92cc07d00f208823bfc05d1f9a04447a08d7f1b0205940b1914b2d5e44da02ecd7f1b0201740ac815d02be3d0489b96ef229509661c6877f0289047eb1a85ec80bb017427f811f04b11e7e216968d08610486090954a823f017427f804b00c6020402f802f0a0645248a7842d094a10c4b65965b1d7a111c3cf903302263d0401c874b0eae496408f8291053e5a4c2ef5259adca5be484045db890a049e0438126823f01748a78503229200bc031808109fe111c02f804b2d961e7c81981131e8200e4952877d023e0484218813d020e35fc6c0814527ee176c351479f80ba453c2819149005e018c04084ff085a111cb2d8ebd09325b2c025813d00be041c0ec94ff0ec61dec3a581450076439414b828d27ed0b463259258824f039c056405d80ba05640ae815f1e8244dc8a58d811afe5bba02ec05d026a3d0202ed6b12102017409380f301da389c75e952103e2453a093c0390096018c02f810705a21e7c148828d052644dc87291510692112409342d18ef21df43b682d08f3f00e4025813d00c6017c08381490f3e4fdc3ab829f0e9611248a842d18072017c16892a48f3f0174b58908100c601e4013887303a2037475e81d92dbe40cc0d98e272db24532168c063020e1124168405d8072012c031805f020e5a5c02e9593254a1de4224876d05a3454414c829f21ca0b4489b405dad6242040798e272dba5a5c3f8879f09320174083953a80bb03b475e805d00c601e402f802703a25a7406d914522920b4c17c96b92d66445c009825ead2f041cb275593820e052443984990072564c8198121023e5a5aac9c1d10096018c03c805f004e0764b4e8ebd2292036c21d95932d715a5e43981070292049401c96b12102012c09e805f005e048c28b874b0e761d5c3fb96971d7a5be68a681b31c4e121404380acad2f074424c806300f2009c06d96b92d2e4522b5cc13d083a5ae488b93f70b8e0a7c8a856f7807a110495256f587d610e41fd4063826a018ab79c44f0105592e04796828a2f10dc224843b22a2145c8a4535f811200dc07a815b03a6012c39d87470eee1e043aa8145028e06440c7964b015a134c9b9935f1045145e6bf8d81088e452c28b86a2ade31214ac756ef8d9e0452b4ec1d103b25a72031c0632d8d5ba684081ed04415b1eb63914aadcf453cb65c0f501e603b48408e271d7a129c0f89520ab271ffc03245d785ea18c2031d59322a21124031908101ea175c8a4844f2d963d0401c805f005e5b9c21684992dd23f3408c90332d2e3af402496e5290653fab74c0f500be041c025874cadcf14448a75697894e453aad7c11d023656ba2ebd59322a210fc027806321025b2c7a0805f020e03d43a64063ad96564c8a88f4100be) (q (ReplayFast.packedGroup 6 0x483496954b1878252c2c32c65525a560c6373870d111a60c444553ad8c6a0c2ca6093ad27d120fe41f8352ac870cac154823d073e590c1a955178cc60abca8b531b81b219c498d862f0601618e05d8304b0c348f441c55f3abe618943bf585fa48a5c5abe2c45f2f896176394872b30b719b42c055dba44648f4aed5859834211d42b047d3855219143e9548586565214aac56dd81d65b72c2bc22b0d4561560cc8116b0a706a408b58518d821a8ac27c70f0f4915be23785730ab9045e2b78116b09b198498f584b86ba1a8ac24c2212791611e92297e310a9525e1528309292d6116272856d0ac1610e317855eb083068c920583f8ae259bac1ed23d2e2d57ce36095f2ae9305b4ba4583b88561b0c334961ab073420c7e781d71d7d60de1de86950e5d52261849488b06b036417d583384ba4bd2c18c86d25ca183ac17d7072e6913b637b84ed0abd60b60d19708b0570c9c1cc4d978fae2234aed46098c2218226b1cd631b2d4c7e322960286370a3c18d41ad8dda19bc98f41ab835a06ac96a582988d21dfaaafc07b2abd609e2b89328b04b15ec3955823832e1602c10c3bf26c1607e0d1920aaefb15d41e681a92ef960761d58630b0371b042bd9300af5b15d40cc970889db13ac27697ad0c61606619c83bf2861605e7708ff503ae42d2c0ac2070e3e0822bd8c10902b25ec2c09c3cf302315f4b37576daeda586ac07c3092e1d56de05495b6a8630f2ca18580d860e6002c05c6670bb960261869772aff31b0433797f8b00f15ec39758058afa5362bfcc57b2ff1600e02280430b85600610b83e4afff0f3492d57fd8d8214a2bfdc66f2ff30f3c39757f789da497abfac46909255fce0d182b928815fc62cb865d08be20f2bf7c0a903955fb637d87c18f822212bf5c19707b1496e0cb949297372cac1848b9a8c031b8c19786b70c02496c37c57e9a47a5f8a971d2e32fcf18a435153fb8d7a0ce49fd9440a5c70cec97157e5ad5e1a8abf1c6110d160e62bf0c46f0ab91d6e1c6875b0159510619c9440afbf11243a557dd8ce212c2bedc2a52bb11d6e3e8875aafb30ae4bebc3c907715f561c095beafa71ad42e657d186725d4abe7c04d00920b82be6c6950dbd5f2e32585bcaf930e041ef57c7a696351abe2c66510794f06a7f816727815f0e1c08350af83195c61357bf80aa015c2f157bd861a1964bd594f903aa0f8abddca4b0612297abdccb6b06122bc2bdbcb4706122e9abdac33929ad5ece68f84aaab7f351c93495beaf6353bc0a245bf8c9616fabd7c5e50dbd4f062249482805f00bc01893c0af5b0aec15b8032a4a31ba419793730d6e494240cc50710321f6abd5c2af07395ea61fc80a909215e9e9a89212af4b00543be57a38b2e197441e561989ca1a8a202c031080a5862bd0c67108de18c2bcfc64d2e415e761ed90aa9c73120471c579b82025d8aae0d5c12e2d523632c92ab105e216ca4692d8af334aac41782db0cf2523612a948caf2f056ca935795855e0c34ae08398af27199c35f85de900f105c4039212af231d0c420578f86260f8abc6d56728c95e2e15b826b04655e26258845910795e1e2328492aa4b54943a35785805e06babc1c121035d5c4e563909b861a29827f1d09b2e263f8abc0c3cb2eff0ae41dc577d877a189c317872f2ef71a4c2b0448b8916123431854d78796535abbcc6bd0a595dde30b8625091d5dd6a9d83baaee7196433c57718be65d7e35d85de9db73b6c85381d71fd91eee3dd87e297672eccbaf8b5aaedf112408f576d80ae10a4019426f852209babb5c6250ac15da644382fd060a5d9e14a9756ab5b18d42f395df2b5a5302bb2c2fd05f619c4a0d5763853a0c925d9c31306122ecabb0c66b04d608ccae985de814b029404b8492a6474c8c317855caebf0c3457053258de20ef43518121035a4c92960c2fd25820c1206ec02b01b95d760cb83b8aeb718ec16657598cba105c40392f4aeaf03f419256198b8658641255755a6a24bd298dc67126355d4e15c83c9077912fe96984d3097e222aba8d2d910a62172ba7c37905b64aac3e3574d82e20542ba5c5e50cf15d260888150ae8f1ac4911923d0e1a183495857458c1a1c322d6c63d0d4a16b2971c6a1067a4b8c2b056078cb2581aba1d7412b1a156c2ae84ed08ea00caba0c4eb08e61562b9fc6352e6e1d14b8b573d8caa0c4cb34573b86120a949f45739855e4f549a592b0ae6f08f415495d8ae6b1be443c923d0d624ac43069602ae1721e4306970aae670624987924f0c1a182c3429252ae6311442165339861a4ce2b97c663061a5cb692b930eabab0c2c15295d505995cae152830b102a5ca69f497278f5a2212b92d559269621d2b8bc32b2b79529637894a4a5731a8495c522b8dca48aab78c62d2e2d518e31b9462903b059440e569188725a4212cc15d04b1597e13f965eaaa31674aa855d189de57429fdc6f127f54ffe02b93feabc31ac4af056078c6e581a181c1d906054d7e086935ead4b03b4b78568181de5a92ac7c08f2d0155fe073958e802303b4008551982b655fa304c6092a315c663339718adbf058cb6f564b81da592ab41c0ed2d055a3e226968eaccb057cb32572382c204a2a95c0e72a5512ce14f84b2ab0709fcac157058d7e5c12b80c1012e015c861e2873eaa970f04aa5568788aa5a1ab76c2932dd9) (ReplayFast.packedGroup 6 0xb0e16184888bdf58d42f74a91842e492a4cdc44f08611c7623785710ab11bfe35e86de821f1bfc63d84df0e3a266c64686a70d4a2f3c641813b09f62c54206864518b215a408786fc93371c7437f8c7b09be266cc6e8c592f3e51745e7840d0d52320a4cdc6ff18f611bc2348c67096e3162087c8830e82043c54882170dfe31ec26f84f70a6a16423f4c7e910cd1c7664586ff18f6498423497830e3a3234326921d0376124a38ec99b0dfe31ec9308997033a068496a847b09be1bbc38e8bcf2b4a4cec28786a318e2351c58a4c7198e221e491187110d72323a38ec40d190618f49ea8881271e1c7458a57838dfe31ec93084df09f606dc248545d8c9a487427d81c3092944ce39e93d89917637462c46ff99161bfc2628c58981b14f42c04b89ad725e0a37fc10f1522085c37f8565191a4dfc58a8731191e44cc64546ffa8ba2e240878a91042e30343988c8d0dfe220c44287410e864d8c90c8535179e51dc26e84e318e2055c0a1900f0e3e3fd2c6dc103064951765c4810f1522085c64798db08ca30341ea885128ba42d2c6dcc8f1712043c54882170a8e319c2c2925d08be1984869888b112212fc39e874118e21bfc9b184dd191a14d490e972d837e13daa2ec88b0e7a1bfc646864d31d24872899c65506265cb25c4c10f23fe2e241ea91da9713043c548821721ae11dca2e84dd0aee1b045c4866f181a1ca489990110a2a05bca3b8221179e01e41c08393233144ce8998ef503b2415c0d981b11cae3df40939831a9b60172899c0fb05f249d4899837523312e26633810f15222e2406094f11de951760878a9118e251748088143181951760878a91042e53cc86b5237813a06ba37fd40d19064d0420686ff0d4e51745e7471d87f2103491b8c82865b3bdc0eb9014822f198425f410f99160cb4633810f30da31ea087c10f065a319c38e811718e24dd4415889130ca323c2be89998d721cc499449958afa4caa196c4b7021f045c6388c59021e488c6459865191e57c438e410f8e3a31643f0810f2f3e163c5e7832d19160f9c1898b14865b0e04606410f8e3a31649bf810f0e62323a087cc8b18b2217438e86552f3e2c545e792d9021e179435498e2821f045c63886af258e22349ac8c5927ba31ec269850711164b9432a885d0fc220e40e88999132a636c437983110ca043c196846108c6632ac6dcc59132a2c5431d831325b217942c684cd26820f9c641838b071208f4b4885b08e3b3234c6d871d191e045c63886af31ea322ac6dc5690aca316463d93dd8332498238ecc8d191663e431b98fd015e63841e7871d17120c34c6d88812556131462c98e527b963e62b4856531f23162c70c6b931c163f608b8c710afa15d46338c7b31f7134cae358f9af5a31ea08bc117191e137429e8c0d28ee2c545e7973d191563de94a84f48dff1bfc31b8c8ab1eb4b1c445873d31b563ce2b2940cb1e3179436f837f07bd63be1188342b1db0adcbd058eb861a0f8ac74c1c10925639e39e86fc822f045c645857b0d826386b3798e0b1c74d0464141178af6045c0fb98e2a7bb12f49ee8c66b1c71b04296c4dd0a7a14b2c6fc3812e21045ebfc8b8919160c342bd80af0e3a637462c98df191a045cc7198db11024aac25e8c670962639605d95af054a2c52c71c46531c312f463341178aca045c63d58df99161cc405758dd898a322ac6dc863162963662b1854d241b483442858d7895612bc06c8582b1ab1ae439758d3810e030ac68c155029e1af43b458cf88a6011402880fd26d563360cb9752b03f607c44458cb802a1e140c757d78572065cbeb58c982760dc2c3cc37f318d528ea51823d30f221fac63c3bf02764022a37c2b928dd63162699348ab630b4420695b0b1870fe409284fa8b9b182c2e658c189fa138420758bf82121d32be3d7c726e562f622e883cb177134c30058b9a5865a142ef58b7878a1c1a970c3cd25c110163258404af431bbcbd0558f81d6563a008c43b002160963609824a9831904a6044b380a212ca444c3c30346628444458b5a502020c02884acab130134ac447fd80ae1ff2c59c21b24054ec632094c1047a4ec2c58c135068562be2c583e0b15b4d549b9580b8d7e602a395c727250e1caac55c649300562a63a28398b14f036492658a5a6964f1aa97c1092a5d628e92293bca8af515c37d48499092628630e873eb13f18bcb99589da6f2365ac4dc3ed081d52fe92292e5297d591e0f99646b13346642c6909eb12f18e45945895897a32fac49c5650ad22c821bec04d00960df2a5fd4bf0aa162463208bf6b11f12f42628c9a97af13145eb588988a613ea59fc143167d5cce3389888904b20949239732b11b4d5444987db1056134c386860b0aa1622e31782feb113036417f54198552621a2aed4190ab960be197982eb10f1954af058858e8a0b32c41c0b508d6124a0b6c16d02a56206b839602abaf19acaeb587f865e0e7abbdc57108de5decc13587d8236055ac3dc39926961bfaa31c65528c55fde0ab92552fed61e63de834eb0ef0fb4b7258758c6e1bfac39c05300a2081aa73d4e710fd61c615495e08c1f21fc43c886d2622183ac37c76902ad5d56baa8816b0db06642b7556183325582c35c2b92eb961a63dc8350aebb0f0cbae55618d8610acaf495610a65619e1498272a5c315d4970486f90de))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c2c259878c561a7c0e09947077631aacb5c1d132d635646ae99418a2a16026e3d9411b8d2806b16806b0b36167450289fd1402179c6d259858cb6580a6d8c49d1b6153460b794d08ce7014c08c8672b3071a7427b597b85164a92cb4d5310155527eb0281909b33624c5944d55940215945124d31b2f634c46aa81bf1b3136ae028949e9aab35542c68daab1030144cb446738b42167c01f988085db0a3c1768672b303166c2d08250b2ff022407880aab2fb021c055597b824a6542b3dc2f12cf565e60f48220b2ef013413f874684bf09f41ba825eb2eb065496a59738d521a9c5a853f980824fe2ca1c041328565aecb581d303aa3452cb8c05100aa0c12cb7c53d0dbd65b627986deb2d734e40ec8d16b2d301042d0859f013a044c01959678312412e2b2904ab2cb0aa4c3d5963852609c26b4c381047a35a203fc07f01020e4acb0cd571a96171c6af5925852e16842cd824cac530d8cb14417782ee6492cafc69d09e936b66e38dad0b5235cab20d6411abd64e667d99391801598e315869f2cc565760f79274b0c35304c3097169b7336fc30c873f0d3a16342c48d5f1b7206fcca384fb32b7114c314859b0c32167c249840eb2b31a7c2cd85a1078a5442cabcd071a9a0b146a4595585ae077aca9c43b0e99654634e84fab29f16346d745198b3a167c28c8430a7874f0c9ea594d8f060642b31d66307755906b208d48a7f306f40d893f8b297158c67a59458aca15a465a4cd58b42167cca246578ca6195c66a594981f2020a1a7c32b069d651e30c81c10e7d362e6b98d8b058a3442aa3c07b2a8d6516ac686f69b2b36546af5943837204d40e193f8b28319dc6c5593f8e661b6ab28d6511aa164f62cd85a12e3d64ee6af86771a9964e611e8b5ab1530aa419583db31524fa23dfc32b0d520aa411e93e90f7e0d3ac9bc69d2e47114c27b400980125c8aa86c1192a1964d6348859b0b3a0a4c36e993388ae17f29d6c2a527594ba631b92e885bb54ac16e5931861a457ac97d0d70b1e47eac96c0e5015964a61848313125d649e29e86d8b24b0d941c951ef9de612748f7591fa3e6127477b498f8d821394c8f44b588de12d241dc83b00ae0144c9284ad1311262e36084dd323d20eec928989324e269c41d898f131664a2c95c6432633159437e498b80ae014423284af08ca159430b866d0cd226ac08792f711161cf4a069319132520eec9389a7324a26242b5846f0ae2262c4d586af3252268c963888b3256185c334848f021e10344c985e7107564ae02b8051095d64a64c384c51345649e4d1853d324e13144c359279316649c4c989a30c6a64944c4805700aa0144232937f0d8e1cc436889ab0bc26194087888f0bce20bcc0496e51235649e324935d0d8e1b44961943f0e7e166c375802300d655241ae824a907718f4352883b0e7a16aca0683f90aca123c234898eb24b12f44d146bf8cce1afcbdf56358c8a58d2b54c0432d51648e095800f04854d3e152934eb2431ac49d5591f80a6015c299577d93ce2794019576b83525df434a86a12ed56476927924726795bce02b96f2b237097495b8845248a4f1aab0c4e52ac1618e12a9862b233617c44556e990ea1d14b9d47ff8dce571c34497c485c301943a587ff0ec65ba420d42d985c2183416c559787025bfa97ad59725e9642632f9908a457196c1548647245561ae1e4986ab22f101c1fb59159f4a1c7c7d4591381b6503ca47588d89be1c7225ac66d09695d16269988d297e0e7c4459744afbb1194bee591186561a9cc3d58458d021be295bc6b3256d5f96377862908ea5f92bf3c6ef2fce1582971c6ef09ca15b436092e33089643e34985550e4d5fa623880d50969532e3a2839ea6431ba437c888110f25fa4a65523ba6420e7a345c6890cfa1a0c345923aae6b1a94b9a590d8c6e1be2c85c82b112220b49aa950287e7178c2ef83f32e6164269e3825d27520b6ac83c2990499641619f82bd07795266001949927ed638e35398e2ab5719ecad559039db242840eb8fe8b2033fcc0eb8edea56f197495b453f8e0214fc33c461589a61abc30a5881812e00cab0cc6ef2c315c2e34686850cfe5c1cc40970b0df163fe021804106dd63f60cb9440b1f30c4c51b58f59dae3f9c0eb909eaed75dac39758b387c20f7c13d98b2b1d349a49e258e583a60f829a5c86926964f52301c68d0aa10ec61d88602b1c7351c9349334b1c3435c38f90d290b3165442c4c8d84520b0216fc659191a012416f58dd8c5e123ac21d1650b5243c218dc0fd05da0c6a3cbc1e30f2d60be16780f1059116b614185acaf4f03dc07982cca7bf4c449ef48598c822162bc1c1a330865102baad2bd261d0b0e30982c2ac6b0a9442a551ba5ee043aa81d30f249e1834a8154ef8aea5feaa65c2af2f89520e03d807f04411d6e07782190eb546868d090fca8bb04240ac94eea6534d54449925c88b71b94330845b2a354bb6baa850ca49719549874321861656ba16fc2af061a4f5419082de991f179c90948078d66201a646c30d0cb21b8c31a8595055e4f544408879110a4aac417883d247a1d0c95d94f930125eac1ef83e304fe03b424d85e929fe059ca414c8b8afa4ca2641d7a7105131ee358982e98e3220ca654c678cd24bb262cd3cb0ed5045e22f8116979f22044179606962b01fc03e85fd0dc1) (ReplayFast.packedGroup 6 0x36ecb4596330ed6653c3af8592820f04ac0b0813103760404698820108a613cc022869d0d3e014404a82ed25aa041c09181730a32020c255994f04ee326cca94131820216842cd971f1a6208042298045129e04c49b5805700aa011c029812b01ea653c095858d087635bc69d8d7904f23502098c12b129e0584698820109e616842cd971f02624f440978771193616346b78d911b760a0cb198daf009e10ec9524ccf887e4a9264dc21b0255253e0958d31040213cc482c58d1a65234e2cd85a11aea5c7c6b2480b8b3616841268d66901303f4b3d441d883a1d1a3d8c0fd2dcd002600480ac8d2f042c3a645ef853e4cc22c9c1d52c9512ae027804d1aed08066db812a826300e401d8d2c825734c40958131040206fc0ba80fb0442093e0f88d9e8403660c07d817d044201142798d0b0c5218643d88492826304c4095824f1a62333c2c984ab1b7208022c9c69d193508061008d13044207442c9806b00a601544698d151a32656402f83750726346a2c9c20104420114348869d0d3e1a5c9fc85ef0382164c9fe45ef9a16011434e869f039a02d496a81230b2707b469144ab84020114314869d0b42167c37b811d2b1a01a411042018b36167c03d8808826304ac09882012c5a3272100c201095504c669884550b36167c207812b008a18a430c80fb0262164c0be84930f6208822c9cd31129e04aa098c45509e6164a095cd310956093c68b81310256080634e86d109ed04c62cd859f025611542078051008a18a430c85a109e63564249844701f202540198107022204c409b8d39266258e40af8277053e0a4c14e8d491a9e352c6a6803b06ea089407b9588825704ac27993a48257357c2248d2b0256341c07982010bde058c0b28d4f319e35622f7c5ef1a920bb46a5804d1abe0a1401d87470eda202ca9e8d3e901703f4b3d8d52840304ac68380f31a56357c22485ef1a920a1402880453276655c48281c72a1a350469c412b9a5604ac0b181651a9e1b546ac412b80a2167c2d08045012a00cc0838d2b1abe17bc6a4869d1a4e03dc6a682ed1a96089410082d3101634bc095876b0ea2560c6928d569a5f5c74b13480b8d3a1a7c4058122840301442cf85a1008a025401980f90d3a1a7c6bd80db0402366c09142018c4218a42ce8201029a5eca693cd5f0bde352414284491a4e01442cf85a1008a025401981070e9a34aa693c69d009e012c6ab8d391a4b113428c84f68bdf357c02886290c3264946a7828b1a4a34acc9e8d0b0072058c24980f91a4e35642298d4d01ee64ec6af8449008a167429e85451a3e020c6ab828d009e65842f74d278d2214d436f4d25b24a1a44cb644ab849e12ac6b04a01853e4a62404c40f0c521864b0947b18b42167c02880950f6112ae6988a01101212aa3d8c0330d3a1a7c0f481e3024512ae30c84f31a1618a424980ff02fa18842ce853d09561ec2404c4f31a1605f431086290c32167440484930a7a03fc255cd1f095e5b842554a019a624fc450084b31a4d280634886dc929f11542c9c6290d3a166c30c859f081e164c27b48d38b3a014402a8d1d1a4a348468c85c71aa91ec630c84f31a1618a424986910db6349c0be80ff08a6011494486210c56633c3d848098c3213cc68586290926114c310862b0b36167436b934d326a349c3d8d5211af607bc17e4593837a124a127cd31101234bc69880bb199e1a7427b859d09324a546d880450c52166c30c859f08a6103c24981b30d3a1a7c24c86290abe4ec40918619092603fc054817d0c56166c2d0859f31060704ca380332a220eec3d896c50b4201ac2cd824f00aa1884315859303e6591c500845f07264f446b488d312b2253c33286412ba9527e0ac952e9ad3166c4668929122635a448b53f99b3608829d8c1ed328134be2ce8499252a12746ab48099a6220246978d570b3a4a5405d86210c5212c4b1993a59ab216246ad4d9b832665d2697cd310176333c05d8db91a5e07046cd4db98c4218a434e859d252a12c4b1984f6999f06f46674d6d82ea08826a0c159317d326e0be84f693ff49d44ff82209013326c4048d5a9937202469880bb1936333a697c0bb199d326e0e08d9c901302ec69888091936333c0d981c11a813446142874c9a171a742cd859f2e46103a667c6290b3618642cf8493081e01b4c9b8c9d826a4fe264dcd3f101618a42cd86190b3e124c20784530b123562405c1bb1aa1202631484110c4202ec25780450d3a18642d0859f0302023c2af8589101215a42b28c9913ba124cc418033020e202c0e0996b293e5a0a405cb2f0b36331c34f85a12a222f9412893a49013162434e86290302157c2088621017612bc2cd86190b4220246638ccb32b21cfc5978be504a208f46a48d6d0382656a404c5890d3a18a40c0855f0822188405d84af087603b4022869f0b3618642ce85a10b3e158c40484cf1016124cc418c9b199e334c4f58b350bce00cc09a84f7193a0704cc3951117d20944697832b0d524ec264ecd610da2357a64dc69d0c5206042af808f0822188405d84af0b3618642d0995926ba1cfcca3825103863564cb58d491a565a0c3b1876f2dbe1b546a7480b8b3616742cf840f193a326c65084550bce36e2404c08f030218a42088621017612bc076880910161d7c3aa964b015a07440c4996b330e342c6878d113313)) (q (ReplayFast.packedGroup 6 0x13e4037807306460c7c33187d30e16010c022803f1a36345c46d83d312be439c8aa92ff0b524b7201fc03f0faa27d4186866311a259a446a403f93ea18ec3ea82a5061a13e4037807306460c7c33186e5007e010c0228a0b21ca389c8a38d7d1a5608f42d4975108b211f44a1864d092934ae18f89f531561f4c4a6973d1a29282e18f87d31a56282c1e18d169a5734ec18f4a0b93ea1f54b9d87a5140f488c92549f589f201bc0398323063e62ac3ea86630dca00fc0218045141e27d44cf8d1b12aa240c1528641275e08f4c9498431c3243a487288530e0211f422c8495138927d63ea8663120661c44bc48558c6a198c99c92cd25ed0c7e18f84f900de010c0398855064626f487848558fa628a418687d4863f1f4c51487d5061a26f43e9885512b60c7c484485589f201bc03983230faa1f4c51499310e164ed41e9431f937a1f4c51487d50cc61b9427c806f007e011403982a50c7608f418f8a1322ca38dc6c489d912c6217c4e4847d10a92766021804530061704319974a937b1c2c39949258656545a48ecf4b0b163d223eac91d09f21f4c499892f0caa232c3ea83c112491f5627c891d119624bc32a804100861f54492c91530e2246248ec4f9125e13e448887d3126662ac493891d047a232a48ec4f900de01cc19184f9119613e4695892500860c4c4ec90eb0ac624722dfc043008a16fa4dbc4f9140e232a3e9c9b7098a1f4a4dbc7d30c6e010402289d92caa13ec4db84df30ca26f4445856531cd1f4e27c892f0cc61f4c02080452caa27d45058d2b1405281e97f88d4931b1abcb0147d3920613e40218a07125e27141688a0f0d4a1f4c4cf833931fe0c244c64a0789f2010c49789c512aa0a94168881506125ca450749fd8652229a4fcd2bd30e927c65078963138927be43c89c1a47a488ca81498d86fe4f0a4b8c31326da4c124b1c043008a192c2e148ed8caa19e2471d2230f7122aec8588229133195496c44f980e201bc020804500e601d4455965511c613e4c558d2b13e227f44ec89c109a62264906882291c7010c4b882d112c613144bc44f99156238c4818a29141e2264358804500825954021859b0b820b442e185f313ea271430d8a1d0cb64c7cc388a0b0d4e267c50189550672137cac884f891c723b448488e311f123b644c88ed260a222c449873d0e86218c4b5c31311e316341f148ed8c7619543588043008a284c96d85c091c7226432a80450082595402182d111da238c5058d2b11e1259e0258d40916b195496c92cd260922ae6a4889900820114b2a88ab12ce13ec26884df12d625e4c32888b25ca208c4ec8962915722643588045008259546a5888d11164d64972924527aa27e44ec8d2b09fa13ec29a84d1115627bc2858143116a23c49b9986b131922ae26888990d62208c4db947d09a2208c45588e326e6281c0cb8984940f13443508823130a5d4c45549f9808201145038045008259544fc92e526ea27644e44d4b90a222626a4cd49008a0104b2a8879244622644b3986512f1352644c8d3f8d62529a69dc3c3127d282e22e8567097d27ee3309602913301040229395113200fc02289fb0922273a4fdc8991416226469d895d0ac62604038804300e60e4c4fd8381146662ac50c93cf21ed34ee44c8041008a27ec51998b709fa1b5469749fb91320114020965513f627a69ba882b110664aa453c59526ed226635c8d2b11325a4cc098731114e27a451489d9097227224ecc03f008a1242453c8a713b212f450148a7808a0104b2a88a69a4718cc31e86373006283a453c03f008a229c24889af136e2714458c4d30c6e571a453c6430ace117437e8879262215242689398913334ac69188b5008a0104b2a88b100e201bc1108d3b118a1cc49e9937f1146229c4559375105a4d549b988989a77348c2b28d3b10c6226269dc56509a621e4988854b03024f2269cc6370df934ce0ec8fa49a630f1c0e74d2f808201149db98fe9a5b1a4c27d4d2380e201bc0e886b91a464bc411083cb296e0ae402280410cde00fc039807509fa071c36883252eca0c049379657301534ae02280412729349e80f8e9f1f39348e0228041272a348a692c2172b69348e00c801703a206bc038806f3091348615c88889a370f0499b4d1982ce3d4a68bc9913156269268ac971315625fa689c63d0c8a23e2685c64532c9341e04380e732d2634a429c59510a61e949f447dd8fba5c5a682c05500a218bc312830488a30a4c22895449a071134c4d4c9b834a0d04ba9494f89e21a8a482c3491ec1202e01f85a10b3e36aa339c10707f2657a28cc10707f26542229c6b1065e5d1213cc69d040304d427d41079936041a095c27705120a144054107820e34c4cad8200820f04ac2c68d310402253c09581070ce62414b45877104f21d842298519329e013c0b9805302c200e4022843b0b264a9469082773291041e095894f02c200e408382011a061dc46828d831a76012c6dd8dc32c66653c21d92a505120a1c6df86d31b2134162c6812a9a0704ac2c6894f00ba34ea13ccd310402253c095876d2d1613cc68584770012017413c89050ce6163469d4905825616346a142798402341468196891a1d00263aa876d001104c60eb952a820f34c4100861909e6342c31484931a620804279812b120a04c40dd82010256041c2c68d211a86) (q (ReplayFast.packedGroup 6 0x22bc4f382172496224c3a183e3062623aa499c9090b1a0884486492f8c925c82495c05700a614f435e852e924f12146fa4921a8061b44a1f4919a43a06ecbfa49118b0a244248ac06900ce0882488c06900ce24541108911115e27744f582170aca434a45bc8b70aca231a48ac06900ce088448a89dd116e085c48649158042007c0288053122222bc10b8ea721a634cc2b190251366483c0d7491192121634486c05700a23a9c24e90c49213015c02891ee895312a425186308fe314546de476581f649d221fc171029e05542928768883b10fc16f4419806e10720a3c1d3028d03163b287f1018a003420c490382125992474c6350c6e31121fec3eb08720ff246dc441007a03d40b3874691970facb5548c5806e039c39d48bf89ba1af49c844e781b219c41e49442829b005c33886c30856178cc5397e904d64bf4273814d0a65219e8e7849d1dc1217e07796c890a7110422491e08f4f00e401b8dda8b7f1af4c9344f98c765f6a23fd0bb07b646221fdc44307f50c7e0b898d085bf00eca6f407582de01ce08c96da80e3057c0a3406f8576035c05340458c0a1bf2021c2b905f90106988923d0a9d00d60db81bd2039007600b808326d655ea00dc2a9310a4f1a00cc03d09061104a234017806a13e40218045002e246448a8019124e170400e88cb125e4dcc2f987d9125620bc32989d8803300d427c80171232245400c86a52f8e232a00bc01b003a006415780171a4601d437c8681277a48f43f0806f07bd006e00d803511b500fe186911a8037010427c8019007e00d400d807300e22644352826d133e196496785e52f2624ea038c041054a0c2400c807100ea4f545074075802e21e4442923d0e860e641ef832706fe63fa038c2a50032191400b80712b7e1be41bf887931fe48f4c154071802e1a04bca806f86fe34ba020c041008601142e085e512c60a9418480190c8a00d4371899f130a19644ec92cf10be19f439e87a72c6a11fc37e40418032010403797c712f101be02180450b82179434093bd0fb217cc9a88979255a2872020c043008a17042f2830900de006201fc035003200fc27c8043008a24dc4d4890d0612010450c85c1145e1794037c65913b24b3c42f86813145010600c8035007e26a427c89372e72260201ad3b5002d007627c99291286240a00cc0170082010c9d9801d063e26944bf807309f2006c1368933007e28cc4828a232f2617cc00c8a28803b0c7c27c89330612242200cc31f09f224cc18684f900de01cc191831f007e28cc35c8a130c6a13e400d807300ea00642fe86672c36179418f84f9126600fc519801d3012217c43392450e8600d41bf86d3300226544624035863e13e44998017277e63fa00ec041003a011403a96550859006618f897f00e613e400d826d126600fc51997931446179c12e9118802f0c7c27c801b00e60b7c488893f0bca005c51489c90b7e284c2f389cf1445005e488801700e226bc25e89c4802f01c400b8903097a23a200bc4f900e22484371893f0bca16fc6898035002e01c4b9584bd13bd005e152893f0bca16fc27c806f00e60c8c16f801700e2037c01a801900360074021977d141e1994c94823d10a63ab422f80c114065eb445f493f922200d4021893f129a271448193af05a2283a4a6c93f122200d418f80431292272448493af05a2284a4a4cbcf2ab524fe27c8071124324bc25e89209277265c2f38990922301c425b84c513c9228e353987480e301c416fc03f145e0c7c51984f9126e00d4aad8881105e581c2f28043008a0b7c2e08a1885bf00fc27c8937063e28ccaad88810f565cec486407185be250c038489d8d724c0216fc07109f264a44814071806a0c7c27c807100de01cc19182df126628a444e839312fe0e0489c83cd2e2a269244ec2df063e13e4462806f00e60c8c0388221042e49f484142df806a1ae416f86372ab622143a183df07c60e0444e82171145227633684f90afa4c0448a972512bd0b7e01a86a705be00d41c0897885bf0f7c9e187e3226627c201ac4f91222227401f895d129224ec039801b04da19b40e88955061a0c7c4ad80350d7257dc49f82df120a2534bb889509293255425e8948913b00fc4ae89f5113a13e4037895512220c34039832300e2088410b927c93eb13e4488889d002e01bc06d8955061a01cc191803f12ba01c400c8ebf01822524b5f81511f9e075c1109082939f09b4bc947d3ae2e08f491e92de863f13e40378073064613e44e79929063e1f4c8a949cf92061f4c27c88cb063e26de1869152863f1cc418f47d3878a1f4a4a1c4f932520c344654905855e642247cc2c521f51f4e1e187d291ab4c1c39448d1861a423a3eac6a929751f4e18f86b90e6262ac27c807300ea05fc3e983d11ae11f4e18f87310d7201cc03883930dba05fc00d8019068662ac03a89950bfa0c7c35c87310dd613e400d801d00ea167433392312c36143c216447d920a45fa18fc03f31562864486847d063e08f44ae979f139e1314517447d807e2434c558a1909f224dc1e283c312ba5ba44d4431f807e13e449b890d06124e4c02190e4807f00fc1ca87d513ea0c3427c806f00e60c8c18f98ab0cc61f4c3858043008a0f4c873915508fa217446888f930e23452468c6350b52602223ec03f0faa198c911870f136d00fe3ea89f5061a) (ReplayFast.packedGroup 6 0x54a4fcc9f930c943ae1df89e4a1d30cac45350e7b11213da862c70d248e50ba80ec203264d3d4e07396489d3f00dc07892a49b7f18e423c883c9b7703ccb644db9a79a21424a3c947248136de39893809b6304340ec81909b5f0c4c1848b969b57166c3514d9f910a1d0c440882f061a63c4b034d9b837224ea6c4c651249e4c3c41594ce8b5b0a2c2d64d7783e64d6a328c891249e2244328930e8c7f1aec31f46518cc21ac4448924b1852362444892f724961c2c1d086bb0ca25efc35786b11aed3626448924b0cc61ac45bd4d838d7617d49dd41f98a5e07e445f4d7d8d1a0e6a6bcc26902fd35de61a814d017d35d615486550626613cbad4d71827624ea6b7c2af0cb20c3431b97990fb222046b4d3bd0d0264326b3c56505b5359604d80b89abf0f8c9cd88749ab31aa411e98a9069e60f43dc42db8d160abc37186370cb20c3437e888110f22214955882f107a48f43a195af05b66024bd597bd07c60f7c076849b04fe4f026abcd1f095d355610b83e29aa70c2cbb94d4f8dce62f26a5c05101f22802202c64b0de218c415f84050065345631e8d149a931ae436e4d41806e00ec18982c69a771c3444592450e7a1bec3409232931f0efc4c74d2fae8228ca68bc63d1a2e503246cc6b92d25211e4239212919f622cb72483f807600e446788f711b21aa4195883f0b6134ae39887069a4720fc65e45b1807600f435485b09a3719fc1a94d17a71600ec01e8d158d4a16c2689c1812da533969aa88852631335601882290916103a633c3752f612f3e0f598d0802f005c66a4a35802e4b8a519c0172fc928be00b970c9453005cb7943b1802e0ec2512c017303d288e00b98b4943b005cbb64a1b802e52c250cc01725c113b600b84ec942f005c9fd4a13802e6082508c0172649283e00b9742941b005cb384a0b802e5aba3fec0170ff9280e00b936093eb005cac649f3802e57ea4f8c01728d1279600b946693bf005ca5249d9802e4cea4e7c01727e5272600b93fc938b005c90549c3802e4ae24d7c01724c526ae00b932e9353005c97e4467802e119a4d3c0172605269600b9288933f005c9404033802e00ca041c0170105265e4cb8485090645824cbce31090238aa4c9c15d1165264672182c52209263e00b96632871261e3769850908f211c8ef4985877e0daa4c0c5950d520ca4435497f8d3a1a4c34c986e92f35d54c86496382ba0512004c0ef0011181e37196348587181c161495f8d4e528a47fc63511fd25763209736883b013c20e414d8af205324adc6f128dd255631e973492a303eccae43f38c4a0fca4a3c56b2ac12506232963c900f1974403493582b2526a037c47100dd24ce07496ca925b0f34bb544b58ae212d2494c0e731a5247e0f19610923715b44c7460f8dce183a489c2b72ec123fe329933891bf1b0c63348c98d52590a463c6e72f8922ee31d95d8917318a4b7848b3807a5a42454c01708ae0a749b840198906001c3ab80ad000a003400c489b8e7a491419595590c0e0e6238ac6bd281113e6326928a8357005c0d586f68697014402b88c9095a243449989370b0611bc25796e50c4e19a41a5893107421c5444592450e7a13e451688892e42268c4ac9717120d13e69ea8a11273e50a44e3434b9192015c02884ad126e160c237890d1152123c1fc8493126612bc328834b09f24bdc447938f11364e7c93081bb243a242c50b863b2b4522a602880571192243449984ad126e160c23796e5095e19441a584f925ee222c44d92452da6060426f81a31152269c41d873f037213da454c8a92e420e6c672832b122522a626289ca91371ab431b960289f324cc1a588c9126e015c02884ad0b0611bc25786690ca227cc35784f9144a4c7c47f44f99192015c02884ad126e160c23784af0cd2131444d89c286972324499893700ae0144256858308de12bc33486272dca19ec340834b125a13e451295171112043a27cc6a5098a28349cf89c28697015c02888c9095a24cc49b858308de12bc31396e5121a22a433d868106961a9c262891f128e137cb699783030264744c3434b8cf64b1c4459245069624d444497211236244cb8b88cc869719ec963888f0f561a0445988892e42545c46f8941242a0d2c27c48b38d0219ecb698181034664744d348a98cf6015c02888c9095a24cc963888f105e1eac49b858308de12bc32896e5121a124c054889b115224d4485863b054a0c2c1658679046a17942f385bd142d22a635296d30302068ca0f86810cf624a4c8e89929137232402b8051095a24dc2c1846f121a124c499889b2dca48740288053241e06ec0e083d7113f085c693489b9166015c028846f095e230c33488bb30ca223c9c7888b098a22b4486848f07f222e44639245241e5c8444d88a92e2e227a45cc637273e22e42f386a50b55253680881d91de9250e0e99010927f0f0cac9493b89ba14f427b4933926e014402b88c9127e274c2568583126628d49cf92612b3e243c50d8181269626aa499c05700a223242568583127e274c49d862512665b4a49fc4c5146124ee0288057119212b4257846f0b0624de02b80530d7a14f4965491180ce007c05c490d8c2e187425748c9922227b448688c89267193448c492b80d2019c4994911926e244425e88c2922324dc486c91100d2019c1108217121a161c272892a926f)))) (q (q (ReplayFast.packedGroup 6 0x1e346b88b3a84af00fc5a986b1258e222c39e92452662482a08fc03f16a61bc408f83392a961ccc6d4871516761e3492d8a46823f00fc5a98b010d624b1c446937915de64841c0811f04ae2b6c18e830d2271095e12a803f16a61ac496388930e86095a08fcb01007e2d4c35892c7111a4de4577992104aa0e04449874314321b54369811f04af263c97e411f807e2d4c35892c7111a4de4a6683813242224c3a188f711f62b6c18e830d04ba095c1f2915722ba086c0ad844b023d2866580803f16a61ac4963888d26f22bbcc9082550702224c3a192fd131e4b7c56d498f85725c6c3388a47301a0bf20edc1812d4d00fe01f873103b523f658988fd1449076e0ed8b13205e263c5778339296a284e1df82bd2a21263e5a68adb131e291c10b8b5132e64cdc3f183e3061a2d3a4c7ca1316862d4469081db16265ffc57799730df621e4988898f0af615f459d98c51661284e0ed8b1311fa28645238b012596284c577502f807e1c7c4c74d2183b62c4c8828b431a422d442b492ce9a43076c58988fd220a28945a14b4d83b62c4c5a68b431a42076c58988fd169a2d0c50c8a4716024b2cbf98aee969b076c5899105131e0ae41e58b01205e2cec2bd8a4724da2d34965cb51042e65cc90c93370fc549b6398803ea20b15942b18b51241e2c8a817cb01007e1cc435b84d303b62c4c5a8981915de0ca4cb99104969b52d45774985910e0dba426d567285d076e4c78b4f03b62d0c2b892fc83b7076c59d803f0e622d44a5c898f09a61594ae386fd166221e42be930683b700fc3988b512972263c2b6857b0aee2d0c5238b310312159422f926c807f00fc9c09302807f263c59d803f168615c4981403f807e2b6c0ed88d9148d076e01f8adb1602085c965818103125374589403f931e00fc2ba8b430af64b8c580403f9602291c4c28b31018200fc5a6825d109a40bc5a186b52eb24f8c59d403f930a0b4c91a81db07a24b8401f49859602263c2b8938113094bb6a798ffa909b2c0412e86b50cbe263c2b6857116762cc40a192b7082e4bb4426868d0f9652aa0edd23505a62c044c781db07a215ec2ba8985a5c62d0a0edd2351602263c1e68a47130a15c49c081db1685261691a83cd148e221c1698b0116624b8406080e31dae0e0457783391309038e07180e1005201e4136403f948e2cc406082d3160200fc5a7831d061a450c766837501c603847ed80272bd54b8658092e1079a291c59880c105a61bb48178b4d0b3a2d3c18e830d063e3f6c766942101c240f407d81d3211d00fe1698b4f063a00fa817c2d30b8a09745428eb92842038c070902f004e01dc07d814f20fa074c7e4533b8aca137c5a15337a48a1cf499886faa63f06d438352dd8786561a96dd2db1a764c7c5a152db96022cec26e83950dd61ac419786bd0a7a24ec96d9477026a2d3c1a18aef0caa08c411796692a2e0c1c56d973325f934ee69d92dd30aa2cea69dd32516a62d4499b8469164615a499d8b1330a634ec59d533ba4162c0296ed2dd2673187499bc1992da54b7696e8b53264b15d4abb52dd8e7e0f0c9928b129a771e3452392dd11161cf437e86af0bfe18143218d3b097e2c8c58995a116851e3635788f711f6085c927888d111622444499359248a1cf43a0878b0e861e345a893310b2214dc29c83e307c21bf437d80f7050e18dc321867f0d4e4a9440687cf29ea0e32998c5690aca2c8c5a192612b3e06049108b128f1b1e34997d32f169d1e36357924f111a4de43c68b00a64b4c94998478d8d5e1e34998c3c515dd4cbe262921d16454c96357924f11261d0c4459245263e50bc5a18b4f264a060410b8a470ade4bf298fc6af249e222c39e924525ca4dd4591931f0aca2d44bcf8aef0b1a1abc92788930e864c961f0838116014c7e9ba8b2310ca184c30286fd16a25e7c577931986560e6296ec8511601367e2398a329b0b15a4905498f969e263c5898d8516761ae4a5b8adb015e1cc45a894b90a7a4b745a185651b3e1bf24c7cb4f015e1cc45a886b9131e2b6cbfd8a4716020cbccb38b4325bb11ec2628b22931f23dc47d8d6705b6263c5a14d85a5ba2d0c5a786b9296e2b6c18e830d1b0a453c8ad83a310f94b765a780af0e622d44a5c84d30aca571c37e8b3110f24c6458992dd16014c665a780af0e622d442b286b911ee23ec6b3804115b65fec52353078082291a971c6b905a64b8497183d119164c0e5a792fd897a2cc2971c1db079a291a970c2d3169e4b7e18e993083b72cec35b84d30286085c0ed94cd26f21f9490c52dd89a61ae43988b4f2bee2d4452382172aba076a4c7c56908f62c8a3c6c1432999076e57783bf03b634ac5a841db877e23f435c898f03b606044f241db91fa1ae44c781db09ba2cea0edd7ff148e159410b854b105a1e340ed814316014b6e35184f525ab0fe408352cfab3e2c8a875d0eb28ed4b2e0a184d303b61e2497293750a962c8c2b2937f16a11c163988704a413482498252bd8d7253ba95cc07707254ab62f394c0a5330d040d283b6a517197cc195289846a0dfc1b55281989e498e2628c20a4672d6c2628b2aa41b09b414882930db511e632a82a91aea11e4a8e520b8d620cbcba3970723c321e437e51cf88ba63628b0c3130c6e195447692cf2b562172899c299053e0dba882c60f0df508361068211043a) (q (ReplayFast.packedGroup 6 0x14641898d370dda36946d3816f31a1369e6fd997f1f1d36960f581ef1bf63e3c7a98e869a6f0f540f58733202d02ae09d80ab1fe134d6a9c9476884734d469b93951e0d07861a281e102c604bc3b5875f061a0c5c7fc8da71b4a46a40b793af036a6344771904d03a2594a0f0c13b1ed102ae0b7805502660dcc0a78153051a49ccadd821f2bae108c041400fb18e04ec0f0800f1eae447c02e876b0ebe461c05583d5233e2f3e38f919a815707940f790412b1e3b52007c1e1060e44541a2815d001e01743b987d106260c5c055879d86ea0e32055d125038206d4711902d01123ce2007c1e1318e04ec79e8313062e3da47b08f83038206d46f28f13011202ac3ab877b0f3a003c38f8f7e801f0dd40ae83d507a607441698145001e097a0f0c13b03c234d469b8f0702de2f3c7b441e1868a4e4c18b8313068a058c097876b0ee21d7c3ac81e11f8e3fc40e081b51bf659247c74fc782de4e640f586b932de05520f0d8c703c23f1c7fc93a507a907860f081eb07a907860b791291b4e36940f098d0a763553409653af82de03eccbc53a583a207940f78f8f2dba3a1a9ccc16f0dda44a46d2939903c307440f481e11dc65b74826539982aa053c360833d28114e560b781eb07aa05540a786c10ed14e4e189831722fe07040da8e3d2082592408593918eae1dbc096538b9e56259c7d3498385a2103412384fb09c64ddc41d8a31121e1d144c1537788ce569a9b8d3610ead21ce43994ed00b94db601e9446a6d706fc49d51998dda1bac3995195a1a2162486b43eb8902599a0b6c08907d61d72088c11102d93a5e02680491d2d44668ca871f2331445688c9115051209ec88f5115a232445413f9140a23309f41458287223141ce13f828b20e541ee83d827d21394d9e318855717111dd6097877507f9147e28f897e85c3012424e843b05c14d8614597dea6774a640f3931fa91e00ca8f2d13f0cee466a753c4070065349e69381d503a639fa699d0251a663a9a87dcefd1f263e64b598f94a003056c0ac8f1a9fcf07bca784fb98c4a029a606d6d318193ce6c1880aa9c9b3ce472b84811c993ce6241848523c923e639886b911f205ec9ae86170e4e0884c5b807907251c9e39381f30e51393e766849d22d123e672788f90e621ae436e817d1c9e4d74a0186170c3a193468187270e525b4c9f181f30442160407d890c9c9f1cc498f48f98e621ae447c88d49bcf375c24e8e4e91f31cc4a01935d0d721b740be86170e4e07cc11080790e0e0f1412980fb01ca06fc37586db0c3256540e08d770c9a379c7f388f9269640041628f391c7e3ee2800c73111f24d2c7a8916502c64cc247cc8f922853f9e99d9001228643ec7f382811c7d4006800934b85060a1c878533b9efa39d478a8f09090a076451f500182c6400299bc485093a55fa800ce3f20024cc622080189c7f259c02e84410ee247947748dfd8eb2176a6f3cdfd1bce38dc71f8e4d050e11044b349919322454a3a2c2a926e61d1445d52af880600ca344c645054a1b8c22f86650d1220f44148881269219fca4e46898d1219f495747f78cba570a2fcc4070b81061634a86db0bf217ec0414183811e10e41f5803d00921d2c39d87630fee1cd4a7f80c70836060c0c2825d18114cbe269943331894c1e1548645308a0e62981c189262248f4a399228a5fb2144358898111154b8e918923503fe0f42229c18908a54b86114824aa5bf1a8427a416982ca05a40b58f1ca5b718a431084ae814702740518300a59f058c1a49922a2ab11240ad804b01de00dca8c87471e8613cc8ac968122a94b2e2db969d2d0d037607d81f12cb6129c06e526d8892133a923c1192e9944363b495fca217140c084881ca20f1b8ca425105a6ce0f840ad81690a1534ce0ea8d32a0373a3480d81d71f0d3d9e883918506923d9a857c67131ad40bebd281449a4300a46905023845e09c2748c13d2046074c0eb8e90a05712dc59947038e061874b69425986ea0962619c6b10d5a1abc6194e1d81fa020a6d4c0f301ee377a181d05d1d2a3e4c80c8375060534ee7dc8eb320de40ac88593a1221934a607980f51bb508461fc95cf020e00ba105d60f0422082c07d80829a43009c1a14c7b906216425a9c66911f92d3e923924a969b01541498082968707ec2584b3b845609423e9c32b0fa52cc6154987e8a5b1af42964b23a98e2c4e26284bd18a12c0681e867720b52bbe06c8d2895b713146494a478c3e185ccb84a19807a00ec01b8e1c86f31ac41bc498f8c82509247ec6bb0be662e247bd0b90b5242ba41ac5a9088a53ea1e0c33907825dd237ac6050cfe1bd42a4411f91ee23f45a888351686137c08f8b13007e2d4c0d1959f0abe2c8c23786431662579437e48f791fa2d4408f88f7162523f641a88fd168520d608f8b13106a2d441e1932e906b00fc5a986511056047c5899105106a06044c78aef14270ce45099440931f047c5899105007e2d4c6c4888b0d4e4cda47ec8fd023f047c523803f16a64b6c580803f16a62d4408f8a471a762d0c2b2920a91f71a9c63d411f872a047c01f81d107a923de2b4933b0aca2c8c4bd8b428f1b11cc23a80328e2b49547fd4257846218c208fcb4f007e2d4c58086b1258e224c3a1811f1626095c5a8871515de0e049e292db148d1c56589825716a200fc5a992db148e) (ReplayFast.packedGroup 6 0x282a316cc0d0b020fbc519461b860e0f5417d929f2dda0c04317957d2da65b942c0991f0626131458e419386de064c965861b0c5a124a311ce1f001e1b2c058813b1ec2057c27d83f9036a05f40e08457318e62dc2f28307043e5a4c6b18623067a3dec1898f75098a2ca27bac6371e06047c0c2883b11ce235c6c2890e9e074f5435295048c47115c5a6836f2266064c2db96a90c46125a6b1c2bb043e034c5a68fb905fd057e70f98c70162003c09d815f119a4f8c3658d6303263c0c7ba904d20ab0c34b0b504d8cda2654a624f7586760cf409d89d9058a00ac0e389f5032a3dd256ac313061a2b52816cdaf061a2b4a116c195038d057e058822d282e19bc7b0813b001e387c2a298b71ac6064c34f86cb02be115c18384fb1efe0c4481681c71f8e542c1f683ef2dca3032816ce1f001e1b2c058866f1ac6631c5c4982720530c4c805c4c51f0712f458e4f7f867a04ec7c18f7b038e0aec04e82ff020a2d32116c0b102be631c1164e5381a20412116c3d508fd064e3658457226655446d585fc82bf3d840078e1f08ae631c05898b7060e04ec28c84fb02be071c0cc819503264f8c36596931ac656447bd83111efe340cb4a822d0526394c802d8352a125b92116cd630bfa19ac2f18631045a11fa7bfc33b060e17cc2fd840704e2282c02882fb03fe4f9a7bdd5b31efe27620afc13b09f614647b0800f1c3e115c05898b7037615149f186cb2d26358c0af833d02a63dec7c183112a1608247fc8d651f8e01e41f6840707de175e2eb84969ff3189433896d30afd3f1e6b2809b1f43019c5054f83ab660b147bfc06b1ea617f27bdd873040e3dde162950a9eeb0f44394985b0e553d8690f8e1f001e04ec1b982990676115c7b085fd0b6e13ea7b0c2990be609327a9c66b2f7d3c0e1e9847e9ca715fc9f34e1f816204ec90b84f68163003c369800f0da202c2481c62f27d90c462d9864e816302c41e2800f0bca04ec70f835d062203c42db84fc862302c470f835d12061bb4007813b0d8a0c44ad283c5318e394a050c5b5048e02840194e5d910e17cc9394e538cde1374270869d09a20a6411a86ed0bca13f41fc84550b6e4b2c443824d092e08a4a1594eb302618cc189811f250a16bc58c8b49149a4c0c41c4e1f82760dbc35094769bf70c4c1868da7898a2b4a050c2bb01420bfa481c0b1078a1cca162c33d0d4202d44ec415fa2660dbc2f285b708aa09342fe8cd50cd603c6a0092851dc502c6007921f0d421b44a3b400f860e04ec00780b102be2c044818677068a39747c180f1021604b43b887592c920b1488983632391240e33b815f1ec207048e4415f8cee057a293d79f2b265bea188d49125aa1a8a0afc9031ec2003c058813b068a07341b18e230a4e1b5407b815f1e061dc43ac8da71bf6259c1408311205265fc70f4dfb888e130c7298dbb20a9369e6d38dfb058a3eda0afc0f71bca3dec7838f371eea12140258281058a057c22392b49c471b54a3b452782f6149a481c00f0daa003c7b080b11eee3d4c07f81c101ee05ec09d834528ee55bc27e8f030d421dac1b88777052e11347118fa104f6240c7bf912e920749d40e88903225a4a8c2ee92729f43042402589672cfa10ec8f54e23889a03dc7c7900b021640140278e22889b015c22680829ea71b547a94f7f934a089c20595109ea705ec293947681633d840da8f530cee003c36a80b09e73132c4b340b1801e3d8407b8f771efe06cc0da813b068a51dc78184e109c61dc43ac8ff1009604247d080b11ca6388e18a967c816303dc79c80b1010a12142618e2312ce09ec8984fa181ee0c44b3e91ba9eff04ec49d94d09eef1b5409d8f7b0b123dd27b0cf610cee49fc2c692009ee31bb40a987190ed13da614b83709ec33cf436a800e819f015c226942b0106041404e80cf035d3d4e33b91c89e7b19dc79e90cf0b12435279ec58d0b1e47e278ac1fd246d388e02a8e229e1304bc49a816520193c0e097893502ca402a771c313023d3b760248e82829304240a44e59a85610b41fa84fa807f0c4c01f4e47810e3ce2720c1d72025388e5058033044e0dc26fcc08703ae37e26d2c16502b23e826a2c1d71e0534de78a8f091eee3dc49d08e74919b0c4c18688cc81571bb40554ccf809e333a69ad6b500c12f3e09d956f0dbd10de08c8152801f19dc00741e18d261b6a0a8c5190e661ae436f854512761bb4b5b4133ad6a0542051c69500c1003e05183c5001e467c8c38bcf0e65003e05183c5001e0f6c85c90dd21b21cca055d6b502a5028e8bf800f2f39018636f85450a7a054a007c13b068a003c7ab917f038206d471e9041232e03c4085812d0ee21d64b6a400f81560a1c007813b068a028c1e281c1036a14640f0813300ba1dc43ac8313062e259c21b8d3528ee34dcaa1997f00c240a46a2905b0d8e612a69bc1c1078a3974399871f1cb134d602a86a10d26138426e836f2546089c93995bb134e1774037842c82673e0c7bf871f0e65028e055800f00aa04ec90f813306e61a54350833b25460a3493995bb0bba108c05182f91ec201743b8875906260c5c720997d1db9028e183813b014607867b4805d0ee21d6418981e0884704ec8738d34814704ec05184fb07da00ca0f0ce4732fe4132055c00f318e04ec1a281e10846058c09787710eb202ac1e281c1036a))) (q (ReplayFast.packedGroup 6 0x17bc1cd945932ce1f5c33f867b245a33722f7cc6f1a4a302a2dbcab520962a3a2dac3d522be03f408081c707fa56e450789f530ee161a1fec5832ac6436a116c5fd0cd608b420183ed07de193c24b863105ca0bd48af41938da256441b78d8d2e02064a050c5af0d961b4409d893b001e17cc2fd80a1063a168c22b8519068a36348a18f5102c604bc3b887950fe616d427d91650d420ff49ff91688b6b36342d183450b6e55248789023030b596488d40a18bf617cc2d185af0d9615143688457318e04ec49d8519001e0d140c284fb0d321a8427084e309be4ffc1b785b5048e188ca0b96930cde59849398b89038e5c04050903d211e3f6c0e985ee8c4708b42c1919d1f0247cc8f381630ee908b60e885ef006608b404145ef80a60154033832522863d4488d8c671fb506162fd85af0a8a1b44c63813b1276146400784070b6610342db836f0d3606143378fc7038e5ae43118a0a830b16dc1b785fb0676188c50581850bde02cc1ea81c713ea160c8ee462380ce0c9406545ef94160614116c0b3045916be07883c5318e04ec49d85e50a32003cad2947709fa55bc36e86990d4213841fc845522660dbc11a85b72d0e641c44385fd004608a42f78213145e1ccc33385e3285653ac31986230fd21e3c3a285af10821fd43d688610cf2183432c82c915bd1fa6781811f0fd20aa416487a50f5648f4440990d0d0256f23f4cb8718f2159498546238e6608d4bb4871f2fba0bc4311878f0fd219e430687450b5e20e4420923d0f5a0e64164832f160d1d165a8874518891e3e6438a950b5e5e446aa46239e06047c31182a905921e943d5923d11024c1a311cc790aca45c22f7c13b28ee1a841b784fd0b6e641c114802908aa44cc2fe888709c25a1c27186992ade1b74ad280f1078a631c49d85190e66199c2f1848b28564a4c0e381af300a15f45a140f182760dcc90f86a1067613ec2db9906819b423c8ba858b22dd032e84780b18b1a45d2007c0cb019a003c36b95a507220a7c05898b702760d14a3b84fd1276138c22a84b302a603c4a0088cd2cea131418885651cae3bd47be812729b63c22188c313061a2b62078c0cd001e1b5ca3b84e3072204ec49d8153019613f4259845509c21a84ad286cd053e0dfc05898b7060e033cae896870be60dc41df80f12d26084c188831307c229345948b1916921f842b18040862318dc18983e10fc61cf4c4986fc81e3347c0788583095a1232078cd1f043e49bc246989f2009033e09d84fd08aa51dc27186a1081a17f43358f532cea55f417f888704d649e423380a7134d032e066800f0dae04ec27e83f9016262dc2f285ef0196500431b878e819717bc1df80cd001e1b5c09d84fd0196260c26e84e30d3a1a64ad286cd07220a7c05883072d2619bca0b858101e2071c0678b891e2a2432078c0b10196003c06686cd2d26260c26e94170dae569409d83910d321a7427e85ef0cde160424c836309c6054cc5b8345037603c4ae883112a16168c2f98d650136347c03389a7044634ec14082430f2a1dc47848d371e5917be066800f0dae04ec27e89830d3a1a8434c8391053e288c31188cd0bdd032e05898b7019a003c36b813b130613f422a83f90d420e4414f85e50196500446686370106188c3c7cf031dc656c46fd4623839e0dc405b92ca819702c4066800f0dae04ec4c184fd09c60e4426e81530d3a1a8434c95a50d9a0a7c1838a2306c6188c0658d1f091a19c472998d7120617ba065c4550d423d4cbc58083134e032c08246238d321a8434e86d7027613f4511836305a6138c1c884dd02a65694c5b8345037603c4ae883112a16168c2f98d1f091a126425686711a76160c6b2809b0502074403380e5134e088c121878f0f2a1d7c3b880c91e1239d2246c57f0c4503c622a840d091a03c48294a2388aa04ec0e783710b6e414ca88866b19a9260e066800f0dae51da41dc45507da340c2f9842e8c4747cc7c0901523fa186e21d910a82bf2ca45838b49239e2d72078c6a12f16186a066c0b1316e003c09d8e1f08ae057c34c86a10d261a7427084e309ba137c277836f243e44cc2a280cd038203c47268491205903c618380f113fe443403380e501f6188c3378e5d05fe0284a9f46238b06396c7c09015062a38fa078c307043e28bc5a6805105f60c4c0f9890b281623d2066ce1f02be1a84007813b06de13bc27180b1316e179406688cd01e2091c9bb8dfa819b387c2a2815f0d42487c007813b22660dbc26f84dd09c6115cc6380b1060e033431181c710760c1c5a680832d52014417d83d5250e505c17f85810c5e5b92311c1bb035e0274082969e819b057c350813b06de387c26e8693318e02c40078307019a071c311883b80ce02cc07c8a228c475a4c2a2836f046a44cc22b8307169a020cb4f805300a2008c41d80b90412641c7fc82ff05460c4c4c1988711ad033670f815f0d42487c2a2800f027644cc1b784ef08ae0c1c0dd81950c46019c0668a23934e08a4123822705fe19acaa34623860e2d34041805105f607fc2488a232051186e34e86930d3219ac7a989a701365ae40e3415f816262dc00785e502763d8427d83f902be500431b8f031dc656cc6fd415f9c3e003c36580b127c604ec7b0815f09f606d40e098c70c4627fc03c806701f6064c19d861b282e18b40378a0d30ee) (q (ReplayFast.packedGroup 6 0x75c7fa85db1be503260b0812f0ed61d7c064858d1dc1032625e80c885270a4c3c7c7a71bb63bf478e8e631e563c9c2ed844900960574145938285270a4c3c7858d1ce11e3e262858d097a54ac6f147758b1a3c123a2d08b0e8a3f5c0eb8ec88e8b058409787710eb21dac3af8e331d921cae09384b92d751b367e7915d22720a2c8aa8e288c471dc40b091791c6e3f6c224804b2a320b7c14590f106c6450a2f7c1af0baf137c69785588b6f126472c45af8212112468844b380723a6c73b8ea902c6012c49a828b08924fba1fecfa5126a1dac3af89291c2508b60248e411bf20a2c06384bb2549083e0b3815b1e0102ce1e7820e812f003c05080cd012e210c06540979086025c1e286d50e6602cc07cd08b01e316348b840b38a8a150c07c81bb0276146449d822d302a1bb436383c50e3e1c6c07883fd00ce02dc05984b30d420d7450584fb0bf20fbc68184af0c5912ce17794fd0a320dbc3519549134e089c88a8455091b3e5c948896688ab16348ac43fdad3e02e40419261116e4562116c5450155025e36a809681f3014407c8082812f04ec0e4809704590e46796858d1ef90bbe7a5858d1e350bae0288f76845b04ec1b9921f0d420cec27d824d2682101c7d089ce819b0284007813b068a5694a3b956f0d42138c26e86df0db20e3c1c88153019a0f141df83630e660bac0e3822d00a2027478a81af134e07ecbfd98d529b209cc3138232845b04ec1a2800f014251dc271956f0dbe0e3c1c884dd02a603341b182eb045a10748438e991c123c6c7cb908d20be112c0738966845b0d1409d800f014251dc271956f0dbe0e3c1c884dd02a603341b182eb063a0b4c17783fd1b4a04bc3b88759045a1d642c484c51c22049c75243fd82c204bc3b5875f0b1e163425e8eed2a5a3942177c2ef1e4e162479242ef8b1e16347b942eb89fa5c7417582ef00720ff40259001126a1dc420e929b1d32423482f80ed254910762c7858d22d50ff67e985891fa90bbe48e8f1a85d7014407c950b0812020a173cdcb2db23a12149cd451cd908b68658ea30bb6383a0c2c18521e1065614a829b06dd033e09d8f69243d0336a3b86a1027613f40e781c906e2033c04b80cc832739e4743841d1d05057e097841d0ee103c6693901a819b033403d8409139d033e09d802300ce54449a089ce819b138404189a7016e091c20740a18276003c05086d3053e0e4436686d709fa033425998db027624eca3b84e302a613f422a86a12b4a0d14766916f1ea23f6c78481090ed61dc43af87770f021d6406780f1207a023c0ec9665031e45a41ca917700ae50ac517904d0b0503c60d992791c6e4b2c23b8126819f636c766947709c21a8409d84fd05a6033cb43927724f238dc81e81d91251033605086d70da6003c066831d01420a7c09d800f0da60e4436b84fd127651dc2718153019a0c9407e83f909c21a8434c95a5316e1b341bf85e50a32288c1df971d01e2071ca0b96930cde16040d788b90e522e2401484af0c6616ccb75815f0bde0f7c3f3938f0b561a048ca858f05cd057e1fc8f03023e0f7cadf87e30d021cf417385890df903c609d80a10da61b5cad2893b07fa04ec05086d728ee1a8434c84fd0a32288cb8e81c703020a7c19280670da60e44ad284e308aa24ec0a983bf06c662dc36685e5032a269cbc582b7269a4ffc11995b1091a0bbc17598d708b203c40af863b03260aa4ae684c51985064e64a8c5d1822473c63f40f1898a03c462f8c03116a2c2a078d1db24866512050c13b1276003c1a280f10b5e115c36885450d9602840c9833d06760d740a9829331b608b48a18f5121e23f6c906934b02c65b7c068911a852701e4149829d13fe446c8a18f511fb60744633422d85a6636c8a18f5121e23f6c9a5803902c65b7c3b987d1071a0dd48af911b2046215c17c8b4d0b8a45a476680e505c1064e07880a1036a07042d786cb0a8a1b4409d8519001e0d1489998db1b1a450c7a891751c6e40f4aa481630112459409784872cce1dc48b48759325a28a2050c5af0a8a1b4409d893b001e0d140508277052644cc14e833d2286423c7a8911b02a6059c0978fdb01a31dcc1ba9552814302842d785450da2115c09d893b001e0d142fe85c5032613ec35084e306de641c443822301a20c748a1908f1ea2446c0b3812f04fa1dac3a8826306ea054c7ed40d18b5e151422b80a10276064c27d86a106de641c0118083045200a444384df09c617f436586d101e20f14c63893b0bca19ac2f197691cb2034417f9701038e12447268181035e5a4c0ff91ff045a330c60f815f28323172116c4fb09be1a84942994522c2047a0c9c5af08ae02842fe85c50a8a1b44078813b12761464007834509de064c19e833b06ba054c116826d063a446c8a1908f1ea243c47ed827d2a66059c09785b58eda1e6a116c13b1276003c28c85af0a8a13bc0c9833d02a603c419d83270d36115c05085fd0d961b4429a83c5318e17941a2866b1ea6020c11685b50e5648d41738f7f0c9e5a5468185d685cf3d4c33583f905ce040417581c70bc606049b3841107da18cc4fa85b70bde188c3a2839b0fb21f5c9c7882f26b216ac33c867f0cf61834305850724a633823a2cc111a4a31d2311cab9152a2acc543839b09a61adc40c45ef823e2afc6438c45042e504a2dbcf030b6e) (ReplayFast.packedGroup 6 0x57c38d862d141a12ba138c26d04e20b4cc0585b72a59057e0af80f903b23f5a146c17d044238d471b86d502a249c414581f4815701f4066800b014204ec00780ab039a01cc146429b852a0a6c1b9428d839a09dc03e8079068a08840e881e7071e0dcc14a828d03ea3d34149c25f01f23ad473d8c671d75097e02e812f04b3058c7e540f98ed61dc43af87590e5502ae05580f8825b2c047a8810b025a1dc43ac80ce83eb07d46ef40f981420e3c5e740cf9d9a176c8ba40ab801606d406680a1001e04ec1a280ab019e2c047a88ecd1c6e45d408593910bb5033e03e807900d6020409d80f8815701f403c800b044207440da83c504ee0334050800f02761ccc36a893b0d8e033c05582591dfe3d3c7a58ddf1cd236a479f804b0892176c01b815d270509663768277010214641a2815f021604b43b587710ebe1d640fa8dbb132e13bcaa4984b06760a8412c84851d8d096607396532d760b4c24c82751cb2602a0facdd11c6a37bc07680b282bf3a3481d8f871c02039c05940cf80fa01e4005822103a209dc04080cd014204ec1a2831d052a0a3c16997fb30260f3c0f68e59019e057c6f084cd04b207d472f4259821a07d473582591ccd07d6b299531098a049a0afcdd91df63c3c7308f131e223c2c01b80f302ba171c17040cf899a033c085812d0ed61dc43af87592ca6057cb6480890986259c173415f9b9e374c6338dca819f033c0fa8f8f1f123e147c6816302bd07d649a876b0ebe24a47458c671d1d033e6f48dff18ce380a066c00b01fe070409d8099019a5e7c29380b906e2007c3508422819b002c04c98db01fe06cc0e080a1001e04ec1a280cd16023d44085812d0ed61d7c0c2947709fa1a8490f817b24ea3b3422681d1019d06160be8a290442074476680cfac9645a2066c0ff038204ec39986b9019a51dc27e86df0d4205ec067840b08125604a8840cf81065a7c01180b926825442066c0ff02fa1b542a1967506e65a7c01180b92682093204cc00b01fe06cc0e080a1001e04ec1a2808100d6033c35082c509f65c0c2d1824906e60a4414d8e2316023d44085812d0ee21e540c2409781ea03cc704400b8142002c09d8097039e0f1404c81c7013a028c06681f5001e146c0cac3c5014601ac09d85190e661b548cc825f0d420cf419d835d13b2282c27d82a10bf20fbc1f6864f301609d433782f6814701ac09d8519063a0a540ca869b0d420cf44ec8a0b09f617e41f7864f05e5026604b80cd0132002c051813b039e071c00780ab086d028e04b813b038e026408c800b01420a6c0518194848b26a492640998276002c066800f01320912116c0f50459091603e807900d6020406580f9832a1a5400e40998276025c0e783c5001609dc050800f0e6603e409d8097039e0f1439980cd0d8e1b54050831d05a6026438f82451a520a4a122c097001609dc0508345048a03d4064c21701910bae26284bd1531091611684b3032654a44b3422d81e603b46e6409985a604ec28c86ed012e071c09081cf077e002c03580a1068a175cbfd81af0f360214266822c812f091409d800b01320bac0ca80cd001e032c0558096848b04ec005809905d6542c04a8097037601ac1c88245071e0dba1c8c9a709f6048c957425f827601ac36a91990d8e0dbc3518245134d0266066800b012e026412f800f019602ae1e2807d02761464399893b0155097e00780990196003c04c800b012e0f1413b80a102761ccc07cc2ef29fa0ff407c871f08a902660058081019a01f403c806b0276065434a80990039030e8138eab03b23ea204cc00b051e01e4035813b032a0b1405c8099063a028414a80810d4213ecb8185bd0c2e0c142d18085067a1a54169829b012e06ec1e2834500c21ccc38f825f018634cc1c88763099a17ba061c161025e1dac3af82170436030c3d3425f82763ca409d825e8bdf030c25943918ede1e4c02e90fa812f01e4035813b019e0b144e7400b819a028409d800f012e073c0e3800b072207d4bab851b9ea20d148478fdb01ea188c49a41f5813a01441df81192cf25a240fa851b0bdd0e46028813b039e0f140e380a1001e1b54399893b0a8a150cb3c808301ca03f41778391211a3e5c94e80b28723003c2a1854500a2020c07e84550e3e03c2005c13b012e003c00586cd01960d1418e83910e8a0e44169834502c204bc3b5875f0b1a12f472b952d1de91d1670b8fa921ae3aac3d689348d9b002c04b80cd0276071cb4490db2d12558a21bd68922ed002e09d8097039e0f140e380cd0142003c1a286d50e6624ec2a2843700161b343a28f4c8d9b150c2a281050106015488a94fd0e3e3d0c36683fda11a3e5c059c44912cd002e09d80a1012e071c0e783c5019a1b5449d85450a321ccc37686c7024210dc2a183bf068a0c7419282d300ce039400580b30f36175c0d78085045b08b425983fd1c26434c7f18163025e1eb66fe8770845b00e40b0812f0ed61dc43af87a7018608b47f147a78b1a3bca3cdcf2904bf16347bc400b85a60d1438f82930072002c25980490326056449a8771212642e4a94997a8327012401c8deb1f4e3e8c7cc85db02c64dc2005c34502c204bc3b587710ea21d64064879b0f4e074428c86ed024224ec042800b035e137c43e92a9309639640c9980b20463b3c12f8eb68f4f3b84b6c8dd48f37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16405180f9039e071c22a8193041e04c42598363007608746e480191cde12eeaa483a9078d0876024874b0eae0872259c4b31eae0a1479844b385060a2c79b41318986112425d8e731e0e04c46f243639e6a39946ee8049006e4e0c2ed421d898a16340938de28327028c3c740f980160fbc0e4884f0b1a3d72064c58d1ea9028e07680f51cc5016639885450daa150c368800b030a028c06481cf038e08b40c984550996087402c836301f23f941428fac81f301743b880f91daa0b7c75740f983ae03e41c1c58d1c750d8e141828b07063edc1b18eb0843b00e44b3821d06923f8473e8df10bb601249c14455852a092c18e83c72d0a0adc33783a5060908764b380391bda39e47d98485009200243a34193845a064c02e87710eb20a4c10e8437a132382c2ed8e9a8527435475485db1c29064e11681931ced032639881012e020fbc0648293108609dc21b8449089b11f4881443792ce102c211c58d1fc1102e1a48fae852705947cd8967089211f483640c981da03d474e40a38daa1cc42a285430da2002c20581cf038e08b40518293063a0b4c0644293874a0f1a051c22d030a04bc3b887590966108c14984c5024e028a211c4c30892049c70a440b830a04bc3b88101099a102c265858d084609dc421442380724a944b380491d09102e0c2816509960a4a0b2c27701aa05921f7c31d10860f1c337828f05720f2c182438f871e40d21c8cecd207a07647ed438f83b23f3a02dc05b01e607d21b9d08f03a63f6a1b1c1d700bd0d7626284bd13650bde2c7916c85cf3b9485d81d71ff50b862c791d6858b16f4b4a429b89065b0c00c87570bd614aa149c967049a097e0248e76849b00e4b2241fb8d2a1b720f4c1691a31078e78d9071211a09fc1fe409d813a07ec0d7419588821d720c2c16302c205647cc4165a0e641ea043c17d0442020c0e8805100aa0a4c043415f82ba00620a8c0511c3904b6b4f80b881433d3c6ef8f3f01423d1206fc0390892259ccbb8fba81ab015404140cfad2619bc5c440b38516236a051ce150516382a050c1670516111400c4099a5223c7477e8ddb1e563c840ae82c4810b1a5436d4081842e34ca007c7330d726042005c00f01460204005917500e716248b7400b82760204ab784fd0146002c03980fb00a202840078345179e05ec93a895103c607c40f4838f01061024a8581cd078a1cccc0897fb01be021409680f301321dc40b28f4c81331d6426280ac8103002c03980fb00a205f404085430105020604c8277001605f4051807301f60284007813b0442078c0f881ef03d207340408f511c6e45e47ed80f3016502061e281d104ee020409d8519068a06548cc86d50e6600ac014808501a6035436394d9085e09d4150808706ba55244cb80cf1dfe36a479f8f4713263d12067c25f0ee21d64b6040a3801601cc07d80a102760c74902832505360f1405180d326b50336224843b23e902ae079825f0ee21d6405582710bb6130c4b38fd481573b2c0598e7a810f377c71b8def1c421b546338e2480e7002c05598db019a003c09d8087039a01cca3b86a1243e0dc409682e1068a003ca3b84dd29a205943b88759019e003c0bd947709ba53441a2816502be054411081d101f1057e76285891d8d0546033807b068a003c0b287710eb251dc2708699027613f428c812708ee103c49782470b721ccc4d381512d7104b671885891c5d01ce005817d0276033404381cd00e6003c00580ab31b604ec05080cd010e0734096834502be07440f381e51e9a093436a8184849b3afc07c825e82bf04ec00780a10016033405598db010e0734096815f1ea2061606787570ede01747ed415f801605f411080e500ce04ec00780a1019a02acc6d8087039a04b41a291990daa06147a5815f1cd10616043800b0156636c06680a1001e06147658e7b1d760876224828b12cd061609d81cd0016636c0508519001e0d14c638373243e097c138869506761dc44cb824d0eb224bc20385b90e6627d45c481518e36176c8b8412d82fa38d471b807303ea0a2c36a8e24810f002c0da80ab31b60334007813b068a04b4a3b84fd09c6137404381d1043a087c226815102a604ec00782e1001e0d140c28ec51cf6186c761418581f20592043c00b019a02acc6d812d28ee137434c813b2ade06d40508519001e0d148868185179e49d4072808705c33d242c48f4a810f05943b880870eb23a34b6a8ec682cb017409781651fa5021e04387710eb202b43b5875f0bb612e47ea967f20710616050800f027638d40fa8bcf050a0d8c70c412d836a0284007813b068a05f409681d1043e28a40a8818505c2150c0298082830b06d4007813b068a2c047a8810b27620612170c0a1001e04ec1a286d50a86020c02a82931e9639a46d4815f890a09c20a8ce011ba2377c716810b011e4ec4b41412d82fa06d41e280a1001e04ec1a2822100f6019c072828d02be04b436a815082bf0f14050800f02760d1409683450daa1ccc8cc815f09de265c1388e691d9639ec75d8ec108920564162c28b003109c601b8049024e1d5c3b7825f1dfe3d3c79f815d26c1057e3638519068a2724c25815f1cd23b2c73d8ebb1d5a097c22495550ee1057e27d86c71276057c7868eff1e963d34b5284990c59057e19d84fb0d8e24ec1a2825f0ed61d7c13891152d1e) (ReplayFast.packedGroup 6 0x5ac404a412f84ee588488a4127888211248b140df85060a2c8774099898a2a7a04ad091024e420202cc05900121cc436386d50a8614f4368800b012a064c10780f5030a087433b8fe5231a012c08484410e9a09dc14091152c4243e204ac09501320f6c177409982ce03d400584fb025e1a8427084df03760264b4283c7222a1e7ca6b80df0cee0c44a008565098a478c45991f081bf037c81d917322ce0fac8b140df81ea112406f89670eda5a2c7c34095a53a4a4412f81e301ee025212fcf1b0cee3caa0f1d38b0cee0ff202cc0090d8e1b5429e86d10dda0fe4083954900b2078a10ec58d2279078e0f1822b07f2041c376800b04a2092c9a085b900f2359438d91e483c7083c0c2819301ea078c0dd821d045b19dc8bf421d9f96438c8a0804b0b5d083e79f86771ead078e0c9818503c619dc2c6919683c703d47e590e3228240c4025828508921a5a0c9d07f0cee427202cc0990456078c02c412f832603d433b8449051604ba0f1c22b07f2041c376800b04a2092c9a085b900f2359438d83db01e10166005929d2d0a094410e93412a1601620c9d79d22a104be4b38fcc824f19dcbce4099813203d409781270cee11241458f2f12ce3eaa097c12f03260f6c7ec419383260f6c7a74193850603d479c412f81ea19dc224812f0b1a3f52097c28312ce0bba04cd29d013203dc33b84cb2715026678d8095899a0ff202cd4fd03c619dc9c5404d820e073c25d81c6807723143af952c806b1bb435181ad31de18c2009c04f009a3f02004c7310a8a1b1c36a85430a7a1b4400484f109e6004c01d80fd02a2028c13b803500b204bc211844101ea056c00c838280b303d40b38059041e059c07a8ffd1f7e37d47ff89271fd60134224841903723e2a02cc16701ea064c2c680591012472a01ac1c3006a16348be4035812a059c0a8827701fa028c07a804b006a00f4220858d098a22cca2383e90f3e46ca01dc01300161bb407c803b013208b42c68241a1ee0a148cb422d85060a2c093c58d221d026604c8423143203d4025815b025e110400c80651c3638ec71e87df0b5238e41ff4099943203d40b381270132083e22080190b1a37da04cce811bea3ffc7fe80490131049e0b380f5024e064e220816580321634722871f1ca9049e025816701ea05940dc81930e961d5c262858d1c96049c7734193889246ba0b2c58d00b3478c725805920a102669b087570bb50166224935e8077004c00586ed01f204d40db810107de028c01d827711a64acc04186a32f02008c1a1403b8202016401d858d21ed00ee211803b014603d4025815b013204bc22096f70e8e1d2c3c287910ec61634768911d232e3a4481f893304820434047980f031d02660ad804b0076028c07a812f08821d1c3c8858d223a02648cb41318ca610f2097c58d2315016600583ef0202016404ac58d1fd901660b380a301ea012c01a96f70efa163482291231db604341ba8962806b16348d6401380161bb407c85c100b203f40b280a30026124401a90991c1642748309095090a16a465c988f0aca623465740358b82002c01a815d071604ba01aca192522025426680351bd600647cf40959c0a419c0798018806b012c94884cd03261d24032874b0f421f7c3ab8095214606e401a40958032120470383ff1c2a179ca9940359c1a5b54810401381fa070c8488f9b02ba02540db92911f36012c01a906b20ce417480c803d09020dd408684cd2b12004ca234035812a4a4401a90ab20ea429c851810d06ea08942d484810baa1fb41ff40c98f22090a02cc00b0dda03e402c813101920a0c145906c81f3545414a98570495032610785c1026203241c580f8841f012c12f4131a5224264705909d086e418484a84850eae16a429540c9943208b494880650e961f7c3ab8293032604c406480191c09064e7088019217d032606481319c1a176c75040f9943208b494886ed025e03e4025815d02621d243a5828f0fde1d5cb1d82930d46408c11785c5254217b447b906481f3124484c8e0b213a418407c9094826305743a487d103261e7400c9078825f12447d18deb1f4e3e4c7cf80f9890a16a45ee4059801606dc080970107de059405197931f36424474b929102ba3a7407680590076019485590a721461f7c064c5a909020ffa051c055051e020a04cc5a92cb101661818e9509321274219906880131cc42a286c70daa150c29e86d1001601640a88277052a0a3c004809901f204bc05181c710120324404858d1ecd032610780c901ea1dd479995550f9e1e7479d412f839220247ad40f98882112421d8f6d2d1e3dba04ccefd1e3a3cac78b8f1902ba00ec1ba822501f234a404c965f2d1e3c8a07cc00b01463c7a004c151051e0a5413b800b030a03e409781310146071c40484cb01ea259c00483491f61002607a80391fca37c47de8fe132ee1214004413181ea3ce42058fdc825f03d40a8828f04ee132c2c68967049a01347e140f9843a04c407c812f01e6259c7cc83491f2504bea718e0481f3061401c812f0ee61db43e8819301e603e20c9cdeb1c161e747034131830a002c051819302610876948844908765a3c8634193a1220d248314131807204bc3b684cd01f3259c9c599771f29028e28c86ed03760c74a8583c70cde0ba4a6b848b276d016628c87310d8e1b5436886ed0016)) (q (ReplayFast.packedGroup 6 0x1ec28c935b0dda07d49db84fb29ae27c41de871f040207944cb8127227e3d345db894500320e1c126420184260804a008313061a5574567420182fa088407d80e526b60a34093913f1e9a0e241c5809483eb55241a0833f074e51844d480a704be17e4019405b8da2016a0f2c313061a2b3202dc53d000a05f4001822101f601e403d935b037e06d40e083ff001623e402d83c73016079433783cb286907960be822111f20f1c36380fb00ce14649ad821303ea1c7c00381e509de124414d961707020b7cc7180a283eb1464c8281f50b0230344e28a1108e611d41a0803283eb63540f2956b053610f41a490551e99079689f86770401028e25e8c2a800700140be86ed0016087c0f281e70e3e1c5c2be857b0da2000ca2986bf2f26602c51780a31b6a50ac216826907ea00bc02d83b90c3e123c043c29b2c2e021c186844c80b706fc72c400d841e5a846d54003800a0ffc0f281e703e21c7c38b871b0afa15d42bd86d10a8623e402d820b0866084c376800b00065a1417d800d03ea09d41db990525320ee4a308b3b0c3e0afc0358ea70b7509d61509685041e13c42778185222a4fdc7ad83170cee259c7f841f583e25a1417d81e7042610dc0fa83b7320a0ee499d89e5167618bcc8b41f584ea07d4150d34107f909d649c84551781000e00283ff03ca079c0f8871f0e2e1c6c2be817d0da2150c47c805b0416087c376800b0542015493782752f020c0429882bb134e00bc01980030cee46a213ac2750b4208bcaa485c108fb45148d08ee288ab2ed45dc8d6716bd0a8600582fb054228bc1ae84bd268223ac4f0892312965cac4f5442389e606f42488278860b0c5c33b84cb0845082e00283ff03ca1c7c38d857d02fa1b4447c805b0a86087c38b81f103ce002c18380a3063a0c94182978100d60a54298861f0c5618bc15d85bd134e00d409a8213001613ec1fc820b08621154a0990df1eb645ecb6f87710f2a53dc8904455897a2f1a218c38122f5082e47481f517822eec2188bbc83eb12f46138afb2b5a3092043c4bd098a305202dc54303e2079c10f817d001607040df83c7320a016c15c820b0601016e13a831d0016016c9a0829b08aa0c741508a2f119a113421b405b863a445410f800b04a20a8451788cd00b607d41ae8477086e1134043847184e239a221bc4bd12c9082e0519646840346448cb8ed51fca410499b8e3c83cb0014368853d0a861b1cbfd81e52cde07bc00986bf2f2628bcadd826730161afc33684b12ae211c496289a91a06269c10041e58d8e150c29e86d10dda002c0f2866730164c0421683f5005d079600284370d8e5fec47c86d1041607940d996a7229e11b618894010cee15948e041e5aff6084c23683cd03ca002c0e684f309220ff2236c72f2ff655ac13c420b800a150c21b86c72ff623e436883ff02fa002c0e081b5078e0f34c829301041609d4ab582a108ab08d421ecdfb0536585c21e844d870244e221ec2df054a22ec3d588812ab630ac25c8c1e886f1b1cbfd831c852713bc14944318bce3c0a211c47d1e6e259c7db440b8cee11321ffc3ff000a14f4a7943ff8da200140f681eb0dda1b1cc6a86211a690ff614d8b232c2e0c346af40058daa00121f7c033134e0fda13cd617061a4512002c00504f21454088800504f21c5c1f7851502e6054c27184fa87df1bb41fc81070ed21b4403043838c6e18ecc4b4279800a05cc376853d0d8e09e4c6a86212b1509e61c1853d000a05cc7b8827902a50fae0b0869687071b1c29e800502e61bb41fc81072b150d8e0278edc860740d40e98fce85d30a1c4b342df898a2be214dc4bd17ad0a4e017840e850315ec2b681ae84bf0fe4083969528bd037e98a94b7037234b200cc01901bd09061e5831c845b00acbc24227875e1a8a10ed64132ae047a0c9c465095d061621d885282cb0904141828b221d025e2dd85c1012e24320afd64d0afa35ea097c5630ad22ae2050c61f31b900be2cf802e80b30c34c7c404d845e00ca009c66d096212b42368430801b012c0094009a9b219bca1a40078dda1c641d186a2800b002c36886d500120134002801900b203dc006800680330a241408287025e43e2006c6d50da20064220800c812f092c01882270f3d0066006801907b619dc7f2401982b600641ed86771c7900361ed86772319001e02686d125221b4436a8059009a001407b8009000e003404b86771f4d025e94e801902ba064a006c6771c29001e33b90c0800b013402c80090daa1b440058097000a389483f913b1f96450489e80370096056c2229681030a1d1a002c00900b2025c050804d0daa1b4400580df132e057c0b38127000a05940dc9147007a001ca238757001a02b47134005824e012c0028def1fb20a6c7e8416582ce265c10e816702c908767158419206d057e70490851f2e4a440af4185850a0872050c04d00b2002436a86d10016025c0508f3f22763f2c8a0818500ba1114025877112ce0b7c10ec12f21c502860048059012e013436a86d10016037c10e8167024e02844b380951bdd08762468f1a83c70e8c1e340df825e037a04ac96700323f42026c0590e621b1c376800b07f213cc026405980121b543688059038602540f1822d0439078e36886d5001201640e1809507b6078a107cb3b04a2168435141e38da21b5400480590386) (q (ReplayFast.packedGroup 6 0x1ae400586ed2da25b1403c80ff07d607346de811509e613c4351837327a64a0c1a1823105fd0dce7268373061a0ffe5cc856517290fce2a285430d72026400189952d260fcc0f981cb07fe122e08092b300d600721ffc003136e585a1f9c6b900061ca4310899501325a4c2a286ed07e6072c0e4815f022a054c10343f38a8a150c10f8279003a0d96035832286b3253482b42f185e236aa150c44d1602074c1508677202d0bc62e08359052e5182096d449209d03e6394985d0c4a5b4a04cc12d09e6000c35c809902f21bb42a180f911f24d741ff86170c321ca408a800b063a054c1b282f11096030c120ce4d3132299c1c08a7881f313c42a184f30d7205e4376813b026a03e412085712da61bdc43e861d0c4a170c39483a310964a0c36d83f32699090609d86b906ca617412083c686cb1ae4b49831c82db0d9436d4099825a13cc2459749000612ec09d81bf0386393427784c328060f0c2c6844d0bca026406184a7217a385c81390c302da432204cca67013228fcc308a8a89df12cc86b84cb0dae62648ba8e5720ae4044143935e8987000c09684bb2ef606fc09d84f1091616340018d610d721bb435186b90006078cc2e44bb825a122c35c80030b02303438186f70c4a21f4394835f03c512ce8ba8677240112361e683c6891704b400181bf0d72265424596932c2e1634abc448b8006265435c969311a2585a1ffc10112220072061c0c307fe3a4c0eb8f9088fb0c34ad743eb8b3a166cc998dc685bf585c589829b311e0c343df900a825b1ae40018545025a0b7cbbd985d00160fac6bb884b0db65e6c0e3446d853251821ffc1d503a63a22097c12f1546159454e43eb825a0faca8596d1038d0fae09682df04e236f435c80032ef6617424c83ff08da45d4a7e84cb0a42638482b8f7d062a0faa236c54300161ae4001977b0cda1bb4065846d078e4d74a01861f121a340c9db93ff08e20bfc2ec8d7888e30c442b1902c88db4bc41e1843687ff002c2a286b90dda23e40e096c5078e01e407292f107460e4caa483ff08da0ba6265911920220ba47be446d9c623f5481c8ec7132e55fa1ffc37328020c4cc4943739d9a38dc7ed96a5207906160c298e085bf000c09685810e061ae40058c0d0a32189443e81e30e510a861b9903c84b304141ff89a50db506164a19056825b15142a186b900062654b49800b08da07cc1028203079a1c941e38e592806071c12c81850bca0a8409685f705bd0a8603c849704aa585c589829b0cb20c3443a93a925750616150831d02fe1134580827729fa061216fd61705be0a6a236c0030d722654b49831d3262585a16fd88f275a131416f93b9164911ae04196a30bfa008c1a18daa830b061482a83eb1ea11156ac58206889b49fc84740abab0e02aa21ec465283d10dea0085650621108e232936888170d0c81182b705fd100e0d19822814f11ac05343ff969a0be408243fda5de15821b7d27320460dba1fac6190c52123a1d3c6190c5212521c4c2b701bd0d8e23392af07dd049e28c81268677587494c931e860b13145e24301839e0734162c17d2d790a860258362853b0cec1b7428dae8208b20a8c29d02a109d610c88b284e358cc96d42598dda0f3414942299506179c540420b851e408a100c44f0865049eaa48490812f56e427d40878b2a165c67b4019853a5d5a009c22904a1001632a865680071b5429e800502fa1b4400997930006088403c80190dda021c27881b12aa208bc04b80abaf0209b204bc6d100265e4c376808709e25544117800b3161021e005800502fa1b4400997932d0a602c333859d0006088407f806711f21b1c2a1801907fe1bb40e68e59311a025c24885c10c9e2e2405583cb08da05f411080ff26b6265c0434097802600140be86d13016150c72c84270d8e167437680190006088407f81cd0242002cbc980672a9208bc019819f1a41025633b94011e063b8a043c17d044203fc07d80e526b60a3402d82711d79004e002817d0006088407d807926b623e436385430da200641ff800b010e025400980970e3e094c23e40ab89f6073428c93b7171227c41da409582fa088407f80fb00ce01e49ad86ed0866025427881b1193a1a8c81180ab2f0226ac2c084912c2e0c348a740ab801605f4110813501f64d6c1a182310156037e33782fe815705f49ad83d1084502560be822101fe01e49ad800b09f6073427184df0b0202ac06f8273222a05f411080ff092203ec072935b030a585c186828d1e9a02544b38258815712440d780290496049a043c00502fa000c11080fb00f21b1c2a186d10dda002c1fc84ef1a3e041c3519461010e19b4257890d08ca0b12043c003000a05f49ad86d10dda1b1c27783f9020e1a8c110807900160ffc00c80ff09e60734090902301f6019c05583af033e587417d80330806021a055c17d26b61bb436384ef07f2041c351822100f2408c88a9461024203fc07d88f9068608c410084772ad60bfc055420189e6049a0fac9a9095d02ae279817d044203fc07d80e526b607d40f2828d015611c20fac30500b5049e14d840b00b7439489b83491e810066002817d0006088447c86c700b619b407d81bf0a3206d40e083ff0dda002c1e3801908ca55f424884af014e13bcaa483410ff900660be82210d8e23e41e386d10cda03ec072806700f2) (ReplayFast.packedGroup 6 0x354a1d2c63908f1051e0ad8146854310e4465427184e20a820a4c15902910e2648d8a3486e715d449643718cb25e621b3c6a113b103be077841886c31b0c50e435b8dde13b21a1c6f10ff90c0683e8fc903ae3ae2178cb4f07350ba62bd92a685bf1b04c0342c5853208ca160c47f22bd0a86314862109610a4e2bc84ac84f31bc4a564259a006404c2e38fc484af023c6d84241a6fe0f1a11fc5830b0e08b623796d2844f015c01989a707da13ea0ffd6951a0649320f1d2c7259a23b20dbc30d06262b5a0d5d21d2a15060e3c696d282ff2f742f38bde809b015cb4684270099057e31a863b023d016e232956b1aae124200ec01d000602ba01fc16102ce3d6201ad3a929f1007600e805b036e00d40f1805a806b1ae400e805b0226000c37684f1006a6204351803f0cda15c439483af1e2900fe00e805b006a06e400181790f2e5b9c3d8807902760e4c9fa403580b613c43768003003a1ae40d5815f02fe07fc392864f006a15c4138822c806b1bb4001801d00b61ae40d5817f0c9e057c39281ff09e2044c2c0803f0aae167435f927b2d7218c40c1813b046200d416041ab83721c1a01fc05b09e600740af81ff0b02155c278820107ee00fc0bf85430bfa01ac39286b90dda193c00b89f504ae1a8a0c1c1ab044d05fe01f805b0dda1ae42788dab003a057c1d780030b3606e42f9872503fe5a240d882a10ae20bacc8090ac82bf00fc2a1805b09e213cc35c801d00061bb491a87290c2e1884336866f0d4606e40af934d04f1057e2fd823f0b8500fe02d813b00061ae402d86db02f2212c02d801d00061ae436d86ed09e613c4178817f02be1c940ff81b90e0e193c0c18571007e08b635183af1711060e02d801d0e4a07fc00186b902261bb42c084031b8e21f4c77936682ff0d9cb04415f8006007402d86b90db61bb427984f105e20dfc39486210cda19bc351835b08060b7a093d2e10c610416505837081bf340cb4a84ae81a313ec8738292819f385c24290d6813b15a42b18ba8807f35fc6d6803e80b7007402d81b30006096202dc05b02fe0074001800b019e02749bf8d30813b1bb400e815f02fe016c067800b08ae1ae404e855509f60a4c0bf801d00b6033c00581cf0006500c1e3409d80b61ae40af801d0dda1464090817f019e002c39281050dae1794b4480030b020274150822d171217cc48695cf08a209040688e4d31ea049c5db821701bd049e1c08c1b30c2300a068ce4d31ea2b9c1c08af8819f0e940e7405b82fe041435c86ed019e0264093941f2afa00741d786b902be1bb428c81210a8a35dc47c87250dae115cb4480032da20b1403c80e52a8e06d4005928306c2178c17f8e590ae2016c21b82e880b73d0489b805b1f9a445c87282832dbe058c06840cf803a146447c815f08ae1ae400186ed060217cc0c1800b27a60a4c9db887d0c9e033a180c6b9003a1bb40bf8519024215146bb8725020a000c0c193d32da20b1403c800b0542102c43e42a1860216020c1c15f003a05fc2a28d77020a1b5cb448003030606d416280e505410c061168b8913362432150d15308e20ba20c1c6b90a3221f41d783d082ff151408286b90006617439482a10c2e19bc9ae801d0ae2060c201817e830715c49ad81b504f1041635c8003003a07fc394861726ba079c0fe9693032e0c74082800b078e0c020afc01d0006060c0af8259837602820c1c18302be073a0c1c0030d721b6c2a283730306057c00e86ed074a002c28c812104b215c443e969925060f44425834328360e2212cc6b90a8a4eec3928581013a22e411681af095e00a43cf899b25420964971437382be073c00186b90db600740c1985d0e52188443e861726ba088e1d48357078d060e00186b92d26057c18e844d0b1a12ca0bfc00b1a61057e00e80030d72002c162807902fd037e84f8fa906ea41f204cc4691891025623296e4803b1ae404a8099030602dc00189ff00164dfc00e815f27a60f1c050d0ad0b1a470a00ec09924c202542c086b9030602dc00189ff0a8a150c00584650cda4dfc3768271095e36f402b801d0186088c0e484f309e204d405086a306e64f4c94180de86e701640654223878e032c9e980588307002c04c9261012a000c9bf86ed0d7261740c181e389e612420c1c1cd03c6049a04ac57d01324984001937f0dda1ae42a185452d26002c1b983f3012a13cc278813507ea124435181bd02be122cbbb87292b160f349418343005e008c11196ad010609dc0c186d727e9060ea7e84b3089a2c0421b8fdb22363b348b48e4f22ca056c0c140958a860264001800b06e61ae4b49854526fe07240e687270916185c312848f283e0fe48a9867501290fce05b821f03950dce2a286b906e613cc0e1849086e74dfc28c848d2d261bb4394956b0382057c22a42a1aad61ca2080c375231103e61c0970e81330fcc0808dbd0ae2000c04c80f90396548406182ea81f31ae408086f710fa0fcc00180f90e4a151400580991aee5b4c31796d12d8a019c07f89ab039a0f4409a928305fd0406001809923860fcc2a2854300160264001870706e6072c0e484f10d72000c37682a10202122c00e93d300d61afc235817e85435d2409780c30542352c9fa43738132000c1f9858109321ae407c87250a8a35dc1b944bb9396158c50443eb8ac62d221b9c0030e0e)))) (q (q (ReplayFast.packedGroup 6 0x1a440a886db02da212a0a8c6730c324d74095851902f2115c0a88dc30b7606e4ca186f7097615944df43698d66661213ac1c3074d08760dc86f68257264c4c1810707f216742cf86730a7a266c2cd85a109561b54b158d950a32265c2dd812b04ea08741b4825084eb041c13a994e934b1ccc00e8cbf138e159400b8cb2932f070c28c44ab9326041c1fc83f50d22166c36d8dc71b8658a42dd84ab196d264e33986d112f3370c2c68d608efb041c1fc859b0ef912ae08393a31ae50bb64bc82ed0955260e07a80f71a9925e602780491a39259e14c9932919f19c4467477d9b5a362c08f40718efa01c24b1c0592f750a76add829d268d2536145827d050643824a1c9a709ed24e62c295990b0d0c0e1819082813302642574933a1260dd483b4101a25604047fd492da38616248de433b8a7a00720d3c33b034e00ca13fc27f199d24a68bd8fe906ea4482493d3e522bd247629784f59a0613d2488c28b050a43ca481c6bd32dd05a6378981c82c305840b4909702c6059c79248f78d624dec93248ed9a0614ba1a1c291253d07e629e84dd0d7a07e40d3834283cb0794bdc429b853652ca469c0792571049eae982990c96049a396c57d001e1cb2468c23d0c820b3a465c2a510c31ad432f8860918b0e04bc648b9a7be31ea45bc8b3192e131466248b3897a5392443c6a90b71155e2ab93bc90f712dcc4a460f89a6183a43acdaf164d21c61848b3c90c3097419483812e9d217e35b89fc90a7197ca4b449f882e20149a8849f30c64ada16bc2d7295d0b3631d830b054a0b32427c2a9055e2b7233ad5cd01521164249460388be180a15bc2b70ce9108633484210bea5bba420c2690bee5d7a23ec2af08f905c60b8958a8c07642c30187d2906b1f649de48198152124a404c6b704ba4d4c95b45998b3213544364123826e048a401c4e1280d1ff61c0921486f30cbcc4e83788fe74f5437c8645023d1fbe35391068fd31aecae447df8d6e0cbc43647d3ac5e4c3a15ed355110a34e2119c2bd067e08ca3e0c6a10f811f46ba383812ac900ee024803a81cf023c07680e704ae12dcb3947c193e20ef23d8c13902760e4a3d6c9f30abd1e9ec6084f68f430a1c144917e8f3f0a5c125479d9dc23fd40ec904889670bac259479b8112023c6eb42bb8576029a3bac77522e11e5639f873281cf039c12b96052cfd1e4e4d3940700651e3e1a9878d8f821be23bad16d0b16422a3b9d68525c25c6a1f5d89307d636623b7d8a12da51d7632697f4883b10748448589210d1b1636286a28e97137c27b474998661c3223fc47f0b851b0e59f8b068c731b0c2c48638892f1794438408b811a022c41e42c5858a125a366c63101363232361c6390b1a42ca33ac26b05fd18e68e9858f2169188e35785e9b232493a2ead4cb12b904462ea85e90c460444361461b8c3618e2088c73f0c3e187430b921d2b26065c1dd81c903964b7c08881ab1a0658c41044623940617a62ea86230d9a564c90e85e90cea1c9656d8c5e8ceb1c9433a8749161e31cc6298c6f17920c4c2b1823d229a4d5c87f47498cea1a5c395c56308ba4dd425f882b0caa2244393c851181d1a5e5858c5b178a5cf4601467598fa131462a45e98baa1cfc319921d0c461b34ac987250bd21c9c34b85630ce91a5e65d8b2b19821a5c5f14727969633cc6768bf50d2f0c4c6ac823d0d2d17a62f487270ca220ac40187490e4a1caa3a4c56308ba208c2a684d1030213d41fc97ef09111cae58f8ca9194e5cfc5ec472799be32941d28b388bd31c94357924f11261d0c445924525ca22349ac888f105e1eac39384d326ea1cac3a2894515ce2f841548869062635d445d8899220a0f8c11c85e901dd1d1637490e88e571cac5ee47278d5e493c393874517e60e9457647458d5e493c44592452e2e13145a3472bae2e047a393cbdb32322c82392d4770276138427e947b139d1b3699c873e8bdb17b433a46c38b06175e2eb91be8d37134c4554699a16e47542c591d88c470f54850862323491a5e831935721011a0e35381e88bab1ccc2ea91c28c431884c974677a48a1cf49834675a36e163c85346398c72434a2f6c58d0bd9195e14288348c73163c8fb462d89be18ae11f855a8c47162c8d146218b1a1624868461b8b1a162486645fda0b2212a2fcd2e72bfd17be10b85168bdb162485245d7a152162c8dc45d5a37a162c85645c798d612dc62e45c3998212dc66c45bb8902041a1ffc7d70f7a0ffc3ec45b9911a1ef444783ffa71e08f465e98c306a5027604e83fe8b6f1914154923a888b111485a45af8aca32ca222cff503a6412221cc107088a10e46d9456191361f8c90c4557a6aa54da2aac05100ae12b2298c45d245514ae10b89c1262501162b280448a4f0f34c12451b8dfa1bd437d45158aca1452022d70b1b12642c44585490e7a011228ad2e7245e1bea278c3811b7113be4458d8889db342cc3d863d023d130e32087d289672a8425b8aaa88b7198432382a92e2e116c9aa868325f50bce23282f32fb912360be935a8917194cbe0447f898a12f465144798caa59a2238c63725a234e2235d0d3201e075c779445590f61bf21c7c38f1d7d11363aa885e828f04340a344278eaa5b0a20cc30d12090cb619690da881703cc99841e98caa25e20b0c16103d1100e37397f087ef18f478143f38c76) (q (ReplayFast.packedGroup 6 0x1040c586af258e223420a85b10e16059c1ff85830c92187c26988930e8622443c5888f105e0f0c10b85a7030248e443a8af88b4f4de402086af0dca561ca2083bb04a20c9cc3e85e929aa050c5738bdd1a7a3ed444c85a710d917a65db88a7183516c63848166882b059c020818b07fe1abc963888d26f2223c41783c3127e1c2465786171642577c65886bb291a2e54beb800b18322a74a6a8bda87ff256c444418b82ce0104357924f111a22443c5818b17c20f040c081971542085c91c8c1c8317271c5128cb309a61abc372893f196e27f460e41678d2e059c02086af249e222c9228b2726e630720b3c69700160104357818b17c24b1c447882f07fe062c0208be10d5e4b1c44987431116491444787ab128a2b9c077c2a91aea0c4c43488bb07be0f8c141844902ce03ba1ffc89915cd062e02086af124a0ffc963818b1116617c56943ff8d5e17a4593418b80821abc1ff85b10656576c3f08d9726b21c2c32a92c7218a222c92297172632239447082a30c260acc15a8745220a1dcc5908825097e062c25e8b1d0ce223f459285890b1a142c28384f1082a40ba3b9c6490b523e0a3a2c8e111ca060402084d709aa134c39c8b210f065a9c0c881d1047d16c665b811f32324b1a1ffc32b00821abc6cb874509a2134c1ff8b270b622c821ffc6a906560ffcb8b45b180821abc1958d970e8a134c26a84d72e0e1fd42d8870b0caa4b1cb9f90c5111623940c092452d4e4c6415982b5047e1ce40e8994c8d2f1a5c0058c5a852b1dccb428295306924461e18a792fae2dc237bc3810d4e59a41ef85ff2bce1f8a218c15702361bda074c9c1113621e44459248808324442188cab12d632b402089791536065c4c180e91725260e98e857d116d25e65ec8217182e5574654404197b232ac3538c53182e0104c868ca892d710c46558bd9163e205443c922310a2305a218cbd9086232b46548b1f2e7a305a4a7c6550552547c4b5443181d22e4c2188c53163e0cac4bc8a9b042e56f491e87e1129d10c61e183cb086125e63988978929f5e3c654447da496489443a40e985a61ae423e8cab01d2253c654830d2ab6221445b87432bee355454d447d85a632a45c9830d0e6223e44bc8a9b042e0c7484740e981d232aa20cd2450e7a35a2074cc5317260abc4dc89b5182e0cbc95887d9247a4aac41787e1130632a4bca841931d611f4b03838502ce03a4bb74983982e2e4cb9c8c5292f3265445b4967aeba256e1e1953a886324445ec8ca9163e0c4c8a29205182e212c218404192b632942b2804092b721e491e93c7172651940c088850e861ae44ad404190f248f49e38b930d72010454d9813116d256e4dd84df29de157c54d8d9f278a0e045ec494f97b224460058ca890fb4fac9b94875842e5e3a2cfc6bd0b3d2106442874311021eac164928907bd202e2b2939d0a911f1682a8875096e2ccc1848ba08f5b1a9ca7388148f2b2f741d28bfa8efb2d1c00e8b4a8a7f22ec11a853e8eeb351c18993088ed3002c1e340c581da127406244ed909e0cbc27646ff882e4cba37bd3272bda0db2366c3112f6d049e3e2887e802f005c0934169802e05a20b8c01702e11b1600b986e8d47005cc76469f802e1b1234ec0170d990bce00b82f284f3005c13c4691802e5ada003c017000d19ce00b984a8267005c0994405802e101218fc017063d10fe00b843e8953005c2544657802e256a318c017130d18a600b894e8c33005cb0c45f9802e63422ddc0172d7106b600b81ac8b53005cbd045a1802e50e204dc0170135048600b81208b3f005ca04459d802e1da22cdc017244d155e00b887c8a47005c4d74115802e045228cc0170a45143e00b850e8977005c31844ab802e1a8a241cb27260a2be2240c6450c862caa21cc5e506fe1bfa1facc833189069eb0e81a6874f1a9c3528bdc86cf050c92a8fa485db01048f042b79dde43320fcc0170672585480441a5834a07e213ac6630aad09c629a8774849f1eb4991421d8aca17e20bcc66b056d05b6335884082cb159c96492c70cf61174342938d0a9104ae37392fc823b64547ce4107867a0d9a026c695009902ce14192ce802f041c1fc86290d3a1864059801702ca1cfc0958495122a04746ce8151897615942b489be825705e40594017816619cc0be801726b6059428c824f1939005e00b81650ce605b40a886d10d3e04ac90f998082f306f428c412b8c321e5408383f907ea166c6ce812b0006120465b4151820e0fe41fa86190e7e02cc0a88519037a370c2dd89911b3105b633986d70daa02cc28c8d87037a1df20b2c0b3037e1462095c1071ad616a46d040b38a3204ec0959515016619cc4bc86d102ca041c0b68d511b1e36844888d0902ce102a0b6c0b302561464339810707f20fd4a8a89790da2059401e859b0b3a167c29e81351336202c17682711aa2363c6b58da101ea059c2d4988f0cad059633986d512f10546348859b0b3a259c36d412b8ce625e405986d52ca102ce08383f90a3209d428c859d0b3e19cc29e899b02560bb4c9e81070c52070c0a886d50da210e40b2821d02da1cc418e90af0afe343c6c98dc51aba5a04059416d8ce604ac28c8151327a16742cf853d13360bb40e186d50da210e40b285bb134905960dc81071ab636440b28d0d1a86059c24180ee82a304ac28c867302f2) (ReplayFast.packedGroup 6 0x10e635c94c3003a1b7a1b8cb8d061a30441c08b1907be18ec15287e710c20dc408741278afa1cb41e784a50016049c21c8b6116de1a9c1c095bf15a114862b2860e8873007421c98df0a422204c468bcb0aca218c57245218cb24aac182957101764d3c5724439861a2ed4aad88850e860f8c18e82f6824f15f4376833b0a5a22fc2cf813d082210ac193810f08722d845b783812ab61ad409344398ca612bc5da971108722522257c6b504ba4bd2252c57d0cda2272250d5e527b1113610095730db1103e20b91d0875b1f644479502869349ac2a7882b18e10b8631d82a90cea35d20b7c11502de14b215dd21d2b26103a145c287051619e2150c3c3143e4874bba8695089909fe92295bc81370b8485d406f813601ba08ac1150c92193429e943d027204d435e814f0691045626e83ad05421614257853d287a24dc37586bd022a06fc2cf81c30576129421284a1097609fc31c44af8a7a0a841d68585289e14840e5943d02724874ac98d030e7e187430b96cf095d148690e95931a061cfc0d5890c875b1b041d6871f26fe500c29e844da87a40741a4440ba1063afc0ea9034875b1b0439888d4872324ec993853d0693137448e42a189ba157c375862505410aee993852e8543498492084dd0d7a167c29e89371276513c99381150a5e060c94a883b045e5d7a13fc3ad04620f5c037803284fb0a941c1416fa64e24ea0aed46b29e61b042ce415b8ada00720a4c66f07966352077c65501de4b620a3c0d700bb02d415d403980d6017476b8edf028e0524755821702923aac10d80388293017476b80671dee49d40f98ee4828f05dc73a403980a63a240ad803900ba3b5c02b8eeb00aa3ae40298e8900d201ac1c98345126a527c3b8850304fe3bc436b8ef881635004039405d80aa014c744869100ba051c0a480b11ce9052609d814700aa014c348893c828f008c0358345029201740298e8902ba0d2473a8edf037e070c0dc8eab1bae3a4c0618ef50f36051ca9387790ac611320a4c24b1d6501760a4877100a63a240b7805d1ce905be0298e8900ae3bac2818ef100aa3ae413e815d0a4213cc77482a10f32102c46d8dd7037a3aaa0a4c0571dd610ec02a80530d2222547448eb904fa057429092a5099a25f2073c1f31229032e1918072816351740a4407380e6032c058908f0a4a05bc073839101f635b2292c0b1211e22247a880b1211e05bc0738073207a0e4407d80cb2d8a45d48b795690ee21d64b6b4073a2ea1494058908f02de3f6c0d881b31ea238dc0ac88e50162423c06591752da201ca292c0b10a4a423a073d17500e645d407380b1211e05bc7ed81bf11ce05647a840e791da02c484780cb11c245dc24280e70a2223dc7668e4f2a5523de058908f01965b42073c0b1211e23b406580e724e921a691a820081cf12148bb80b1211e05bc7ed80cb00f603ec4348ecd01ce54ac81e84991c9e06c472c48ed91da454a434c5470b061c1c00e886891db02c4847816f1fb6450c0ae88e78162423c06581bf03825b447a88e370a4a23962ed8ecc91c338dc07f927490d3159456345d38ba61294ab940cb90d2032a1afc35f0955231e0ad95009113222471b4869a2be07cc8bb452582de3f6c086810910d240f20b7c8c702de36340a794f322ee14942ce48c783da45da444c1c122a521a60d88f508bb755042ed4835853e267a150cef505423ba23b9ced3093a463a185c2a506160dc23a2c1a303051c56cb196230dbd1a5e33787288d233ae41ba8e888c3319b4bbd990f0e3917a69f086908b6319146a397270591169e1ee97cc806b00d49de40ef874a03ba2adc9392e11154635e86188a7f48f40c48d7d2605120e15793210cfa1a044638834872f0e5c2a844158d4a64321ddc40d289d0e0e31d83130f5620bc29f437986260c34569837916560e0c1e78307077615f498d4383862628fc10b831306f22cac1c18483164215b427284150302156a20ac31306f22cac1c184831642139420a8b0b0d822be447388c515ce367c3bf44838626105451f8b0b0312085c57c88c50bd11056189837916560e0c1868ad32cd63e0a1c1c313147e2be41868ad306f22cac0208143082a2c841c1848316160f2c38a94dc8907134c35b8143065e0624a5f87890f8648e41ed837a87070c4c20a8b2106f22cac51f8af9061a2b4c3988b290706366410b82ed2aba2c2cc0c8ae6882b0c4c51f8af906f22cac2418b0b082a1cc459482170ac217a220ac313061a2b4c1bc8b2b082a505a241c313061a2b4c1bc8b2b03464c7420ac5711f050de618984151616002c5738379147e2be4195865507025d1c90488f70fc263921bcc313082a2c2c0058ae70caa0c34569830715f21ac41c095e106f20a8c12a97330775105618986f1082a01042d383c315f2120c44693790b6217a60058ae68b631af435894cd027a13742cf95930a7a23b496f45a786262ca40058ae72ab621e49118482882b13fc189986511161cf40b3800b1652556c57343bb86263e0a0c5c3290d2d059e02086af03164b1c447882f111a059c1e186e5082a134c2d886170c3e18cc32485a7032e5f5cc7e83bb064e1a542f4869716c62b9cc04948d02fd1a5e37288a72e7a047a2d3c5b10c92010420a84d302ce1abc0c592c7111a223c3d586e50b4e28fc54f800b14ce27f4b9d89108b4f))) (q (ReplayFast.packedGroup 6 0x7c028805303a208840eb832d01860a04125c01d0c41075e034806703a208840788021003e014402989e70aaa15c40d780c2835b011c0d6805700a200e404c991f01ce075a0d6c04701e2015c028803903ae015c028991f0d7e12f451089a3118615ec1e789f71262646c4be40f181e206b4191824b060212f4491424b864603c435f824b060212f44f1424b81e2092c02a947e864703c40d6824b0d7e0154510947f126103c612586bf079a0f2c1918a2112620974461806900ce0154028805301e10c8e033806b07960c8c1ae424b92fa092c1e580cb122d092e4be81ad04960d764668072860319b415dc6b90e5106b66828a4703590ade486935c852715f42aa424b80ce0d920ebc49d23a1064e269850682a3088404c40f184420c0204cc05100ae513401c805303ae1274803404781e21bcc023873281034f741a54047808e015c028871f010215d425a856d013200740348067044218e204cc06900ce088402b8021003e008c01280512efa230c10b90b08103011c38d871f01e201a4033808104420264502856503250266034806704421bcc0288053126e02640a89817098a22b204cc05700a202642c0419380a2014cc0b88c28103011c38f80f10af61bcc007808112fa25a44b288b112d90206379800f0d7e064c4f389dd13c6275435a80810413556c35383290a41064e0c984bd1409064e02b80510aca219a078c1930e6208240238a31004a008c00f802101e2092cbbe40f1946203c450282b7138e014402b890d14620d2c384829313461a6c4fb42b780a2015c486979f012a1c244ac8931134609661958274849712dc4e3864d2f3e1c244ac89a3120e4ca4b8b420d940e2172104c731097a092c262820d00a2015c4868209012a1c241e94209898a12f4104824b93da0d74326870913120b844754209841208364e9893702cd08260288057121a48741a59787038206ecc394193808e28b4399871b00ae014425e84c513d6064c4e540f18ae60d2a040c00b129501b6387885d1131011e078806d00a2015c2568053041227ac02388af122a02041068989034627742b2846a841b014c0288057095a22bc04086bf13c60154010801f072a06bc48d89d512ca050c1b382590b1e1b4415b404780a2015c256820900da27ac078898b13aa08344c4824b0aca011c0c09637105a20ac9aa88832441011e44b80470042007c01180252c1e0f3c4918d672ef908360108051079a065c106424ba64a2772104c0f1041224ac25e93251409082603684bd1212159451640f18e6601b6036805100ae12b4078873113d903c639884bd146101b603680f1041212f44ac406d8046009403683c5125e04ec15d93b72a21082602b805123de1984385834b00a6129412582090d561abcb3b88ef129e27da125c02300d60d1412588d712c20f0c49f9101047a25d2252c34500d2015c028806b07020e4c3b9420980a2014c19590c50e1a576c0c0888b0fc2082492282132e2e0f841c088d681e3014402b84ad11d61c2c1a581d100ce014c03589e7064a002c18980f112965cf48458fd700be453c0df8f4c8197019c03582d3061a032a24ac1a32d4d10e62b6847b0d821bbc29e85570a5a22fc2ce85a7107625da1bac6b525150bde19d86b90e621b72148c31d176601ca138c8711749049e2c49170806b15f44cc800e8037629437d400f8afa003c01a8009264a33c462684a519222ec42be866d00362d64a009373120a1f6c67e882b26ea339c06ac42b117d006e65f894119220cbc5d8849903a24ef43ec87d7247a4aac9ac87e1024e084c5ac9401063a214ca38827119fa50b406a8cf919ce190435b84d30036142ca95837505b1049ea0083e2806b4c9401a84a50012049c63e42678cbe12ba093c0090aca129401a857d171651e458b40358012129433686ed006a0a44b9c93c726aa221499282f708ca099c43186fd0c66049c08f42678aca099c67542f785ee15a42d742f7a78e4d54442942710c62c9a148c0090522623461e4291801200d42be856528f22c1201ac009311a2e9c376866d094a2dec01a8b970ace190c37e8879247a213c958403588ca159401a82678c96049e20682d10d3a125201acbab0d4a13b2004c57d0cda0cec148812704ce002425280350016587c1e382f70426175a17bd90d110a1d0c3ba83e3159e55740f242918afa003eab683cf001d00d61868034845f0cec17b4009845e0c1c2be8291079e03645778009252e60d2148c22f061a19b418986ed002e369a01ac6370dd200d2117c267024e18dc374857d0cda08bc01ac659055e0a4437c867d0d0200d49de80bb2f121f62148c2af0cb21ba44408879255648f4ad797e301765e22117c12704ce08bc2be86b92ff64cac31b829108720cec36f85e50b0a623404e45859a7211c443c860d0ca648f49588b78887319b4376801685230dfc36983df0fc6491439e92210dfa0604bf09341013908be2be866d31aa1ae4bfd86371ade5dc42f9843926820dfc14883df2cda1f8c117873d0aae027437e401788ca002c00b42678e5a0f3c2be84a500160c74a0082668843002c5fc4267878e453a0a5ca0b09550356c1d92f30856108413380d502964f6a00bd341002e0b422a7c42b0a390af615482bd0731149635b852086e314dc39d41278d721cb41e784a50cda049c1b8800b17a5) (q (ReplayFast.packedGroup 6 0x24fc08384192b0e487439f97750c660c74128832704b62efc5828c430612018a12dc6630dca1ac497f888f111a224c9bc874306fa10ac5a38af112022c9c08f83812756533422e859513fa096c41e84d909a6136c16a82b107ca1cdc3bc963e88574bfc4478663054a108c5f98bf717c216546a744238d621ff220ccb6b16f624fc358832917562b7435485b9249d1016262816687df5dd434a893f020e48742628167054314f415084f50a510ec68a2871f229d0d1e2328656843b119494784ba81a3087406884c50e623242068c477164600d41d8856901a2085c1a394271106221426384c1098a1d043a189a1133a16441f08387070a207a1e9c4e530b2007a1a3c4c5181d034606889e9069908763379415043a15c49c086b92d260d1c1d8c4c515250d1e35c86ed0d8a0d1c2628c72868f0d1c1a6c4c518f90d1e26286b9181e4dd40a18217104e3ea4ae288f926fa324210ec477164504b60e88181042604b46de809a81a3137c37684770d7208743988d2b316e1c0ca0181b901a21d2a10ec477043a62342e342ef8cba5e8c151849e843b190cc4693250ad2087425b8a8d05de002c63442ef978e1bf443f937929aa301210ed325311a10e425b8c608153159428d401781ce143a004cb8b001202a45c1801715a20c7418991710af20ec2004c0a91706005c0048b8f30aa2e142b28563171a2dfc375979f09ba167c29e8ad116c20c9ca118b87110e492a054c009171e1abc5c59865111e222c3d592e50e7a0f4c5c284d326ea2dfc0548b8d043a63cc5c0843d170d02a60048b8f17161b9490e979f15a20c745b08313097a2e0421180a90382070cbad82c705de18441a6834710d50f4e5c58017033215bc1d8c4bd17010e0e1898322802f0f4c52a8017170600245c786af249e224c3a18b8b10ea2b4200bca55002e085c2b58b8500120f5c29e8383022a0c745688b8b287a0c4c0d8908287072e342b2873323b5005e00483d71b461af40048b8f09ba14f42cf88bf0a5a237c208859d0b4e125c087400987622e0400496bf1b6e003c1e8400987622e0433686ed17160e0c3988b8d0012295410b84c516fe002c00b961f0eea2b421c1c3ef16fe1ae41d88b81191629543368729171600741c18b8517061bb436e85e926fe2e342b2840510f24c44b1b8181030a25441ac440587622e041c18b85171a19b437698f3002e2e1a1f7c4c517150e0e1c1857107a72e041d8c4bd17150e0ec46847b17022e2c25c8b7e86cb12f460a436382ce33021aec383111d09fe10b88750eea1f8c340827e835b52dc1e581ac86b70efc0eb406d8caa01b2124c5fb049216f21a5c89b0f850b6e16d830d08321f8c478432d8e622362192c6810cf6572a191c31d00e505ce11a88ba826705cc0994301b19615320a5c30d00e5007e00f814a85f7007c3a241a7803e069a0fac01f03e90be600f894285e7007c3e0424f803e093a16ec01f0f25044600f81108307007c0c14105803e0412166c01f07dd0b2600f8362857b007c87542b7803e10120a6c01f02990a4e00f88a8850b007c5004281803e367a135c01f145d092e00f83b0848b007c50d423f803e0d6a114c01f142d088600f8a0e8413007cb3a41d7803e280a0d6c01f13e5054600f89f0820f007c4f240f1803e277a073c01f020d032e00f89c48173007c4e14099803e148a049c01f08cd020e00f89a68067007c0194081803e020a035c9331f3901a6806858f1f51019eb1b854d08ba010202ac6b70411014e0238a871b6e0074028c73111f21882023c6f30cda1ae4033805131aa5054029804700d2015453e4069803e4bcca61842b05f209ac368852909d2091202ac0510c6e19b4379806700a663541e58a770dfa21e498880550c262194c468a7e80ab18dcc88805480cf2a1c2bb857114fa29fc03389e914f1019e2b88a7f0aee29f42698a8700a218dc45088a508ee28ec1898863110221e444187ab26221d042a588650c26182c04982c92eb65e9c23882850996549402bc53904321642028c56500a215c453f405394a60c3432c8499098a29e40298a3b054a218c23888810bca1eac9559793059a095416e40558016298a029ca830ca60c3423885e5268208a2028c5690aca29e423d8a7e808f19b437698d5079629dc51d83131506194c15e84710d0208a4262877514f208bc32582f2807319341704025822a08fa011c6b110f90086972960c803f014c023802100d2011c02980210046007c01c863700ce01ac192802500e60c4c9c388f48073007c02380530042019c03580f08047014c040801f808e014c01080cb00a200e4033805700aa007c0358325017201cc4668313119e0bec475991f0046039c04c8d0681e30c94039831326fe242a034c06700d60c94487831300e50096033805700a201ac1928073119a0c4c04a88ea8047015c0288de6804301a4516805700a20adc0348a2d0042007c01180252efa4dfc25b89c680d328c4010801f00460094078977d00d2145450284b727ba271a034c06900ce054446140f18aaa03c42bc834a81e3155451889f70d5e0d2c2b98a050aca134c9ef887910c6241a029c047035a03c402989e70526230a029c0af03ae014c12541d78aee15ec457405380d2019c110857b003a01a4033822100ae014c073857d1ff647449c291d681e303c403480670042) (ReplayFast.packedGroup 6 0x65204fd31d01f6038406d866d013e60da1e9c66f257d0d5e1ab84aa86931b4cb77430fa43a2f1215bc57902290a4e54980c118d10a2e32681fa851332f4adb88d08497131481540df8ce201ba057c1890aca0d22022cc43015e011462380df187215c414940df84962a040228c4701be1714057896f12e612f461285771862085c1448c4511d2159408f831310c6220443c8883110a133441793110e821d0c432805707ce182c145976f08e10a260228c47098a57c460d424b808a092c62340df808a311c06f824b806a0a4a06fca81008a311c35c824b01be085c14496252a8e0a4c9c08c31003a0554a2588350db90a4e25e8c24851316fc0228c470d72007436c40df8496037c9ad8ee300e5092e5408045188e1cc4622821700162eecaad88850e865e3c08f40af808a311c057824b0e623112125c045188e1ae425e8c25008e0a2425e8c25052630e42378045188e1bcc35c966f001e19b437683d1049612ecc16864e8527011462384bd184a011c35c86370aca0bb460594b716ee173c08f4289a96e302c13f811e808b08b408f804518160e9401c8c1a845b002c5dd8683188901160228c45098a483c60d40978f6213da022c0451816025c1448c39034608b2144c5651b12222c39e8863023d025e6128097187252e49c34097984a0114605870b0346025c2508c1b27ba156a022c11f008a306c2b489ef10c5011614493dd008a30e2144c70b150248fc61c82890ab606049214289950248fc61c921118621abc927888b248a1cf4983811e812f1a9c5dd95a509be04ecb698543012d09ee1de81bb076901a60a1806884ef1b3c25542718af222fa136c5e50ca65f4a12bc3a30aad009601296a6844f1c7c819998884136514ca58cc2840b165435483292b2d080e225881c83f7119423341f987f24cca0f7c5e703c5079ec1780ad059d074e35784d327be21e437e85ff0c0a12fa0e6c13d0176077a058c31d016107161e3808e837b178cb9885de836f1134803417ba1ea25348c340df82f6037a0d9c6e90fbd06b6358984c832b1bbc1e94185836e09c2023c035008d05f637881f880df16ec0374053806a014a0aec6ed02b905d634981ac82b31bc40f7414f83a6231a09fc6eb09f1046e29e95e881ff061422240ed81260ada040c5430a8a0202072c19f0065037e0be8b1481bb089c16440c583f61a5414986da8143053c0aa84e9023618c2047c92d00f3471c1018ff300f23d8c0848159011e0314050891f03663b7c72185db23850316047853504063fcc03c8f63208e031485681d32d1621cc02f876b0d6e16343af878101ba3b7c06f964d0389037e10291aa81bb074c07a859304ae4cbca7f40c5a08e023c0be80c501ba07cc8d540dd84063fcc03c8f6302120564094876b0f021d7c43984ff208e0734b268edf01da53fc12b84992d9903161018ff300f23d8c0848159009607440ec8edf235659347f38d7712a2390c2538073230203cc8da828732a5023e169808f014203141018ff300f23d8c08481592dc63b7c06e81d103ce411caa7965281bb01e47b182031fe61234b62807301fe0c3c7238e42818b03d406290ac811f028406282031fe601e47b1810902b2012c047874c818b039407696c503e23b7a047c5430a7a05f421d84b5089211048da91c92362174ca158d1f01ba1b5c2fb863f0bb20bfc104957d01bd022621d80c480f313b4287904701120394050810300e603ec76f80ff1c8600dc04791bd088e04fc24c807b093a46d4216803104063fcc0ec807902ea594cac782d304da449a0bac0a1011203fc72184ed0a1e411c072810300e603ec76f8037011e46f4223813f093212748da942b23621e6c2138760827f080c7f981d9021a59fc3b1877b2df25994144827b236a472442b9126811f143c82380a1011203ec07f879b1c863b7c27682031fe613cc8d88e4d2afe126424e8195236a0fa4b564089a38e470c0448edf01da143c823808f125a080c7f984f3236204fc27a8e432d36548c12b413f8142022476f850f208e080c7f98547027e5a9425c413f814224b40448edf09da126424e85810afe46d40f98868811324b41018ff30a1e411c08684ed0142470c8e381f1037a13cc72191b10922393404480f308825b0c02087530eaa1e0409f81910a8e1c1c097413f814206f4721803702ea080c7f9804b027e1d1c8d582771aee2544040807308ae1e82276c92d0a3646c405091c3238e14448da81b1037a411c7218089090e03cc276969a8a3713cc496450f8362028227ac1bd0141080e10191c6897306f47214203840607b43f8892c840742b410184b92379080e8d582030fe113b63ab87eb2de912e62c591c2896b112422391c9052646f2257c8371a8d12b622f84d31015129630992b11829127e2068920892f16841ea428f863a636c147964688d71cc447c833b0c41119e33884ba8857192c1a341a7a532069a20cca75047a293a1f7c31319b10b563f0887485231ccc14842a188c2118c39a4015802a593a0f7c4e3068212aa0d5c25b07865f644b383cd2eea1a54ac3893f0782094439f861d0c2e1c1c083921d03de06ac1508bb3063a044436a923325020b541f28381226d0f962628be285ab30040318cfa835706ac39f861d0c2e48740f982d483df072c0f981ef05ab12c423f425b87860f040e897d907de))))) (q (q (q (ReplayFast.packedGroup 6 0x49140c0942e819f084c19582a9073248f43f083e1070202fa037cc93009b085c27880be802708a490883ff02da11bc195801306c6193402682a907321f649aa938f0f56224c14481ce809b4874326822902da11bc37581130ce201bc351823f033a06e406e4013819e08a490883ff30da05b43758477002609142d4804d0e02542c088813307aa640a122c32b07ae213c1cc87d926aa4e3c3d58893039e044c6ac8cbd11a2121c85a411396b6096456e404d819e19c42d487010099004e19583450546004c1cc87d926aa4e3c3d58893039e044c5ad94d31679073e24e8cfa8227356465e88d1047a121c835404d819e08a4908816d0dd6073c08881cb024a044c36386d10c5206040d0804d285e0e849aa889325ee2d6c4648cfa819f08a490883ff30da05b41a2937f28061c1c1b18245030206d40dd80cf04a609f410b8a4b1ab22af213ec27d14962af411e906e84fb50bc3eb935526f2224c05f94d510a233a2129d3572c1213ca067ca93042e033a122c22930da00920b6d88d30da05b41298245149e0aa419583ff068a009400681810baa2b02129d86d02da091419582170a3600940c088c51611091632a832b0fa6090e0c0802484531cc430c416d87fe61b4908816d04520ffc004830d063a01cc121873107ae4512121c3ff00120c3418e80730e622a5c1eb821721060704262875d0a4108a60048659061a0c741a2870b07ae01cc11480c9228a09f45a9888f2a3508a651e82172e5d05b611483ff02da2c6c3988571282d05b6338921130da0ffc23782f702da31dc54b87c729aa304a0b6d38f07fe0d1437582f718ee2a5c121810f0d7623f40b68253191208f43628c1307aa050c7d842298ce2484423784c502ce193490e82290eb9090e1ff8b1b255a322426286492b261484bfa8229837608fa106d2f724960e820f7d3e30b7e0a7c3d841958ada06520f1c21708ad04fe35681ee81eb022c1e1808d0012022c106808d062604fc1a2973d01e904fe335808d062618ec11493050d62224c0f187430bca12f41f1858d078a2f1c182975f027e0bd4172915884530f145da408d862618ec32a82a91aea01b41d2951f2b9a5784b9f808d0bd60f7c3ad83e2841b11f432a820d05525784b9f83c514c5083623e8a772e7a0f1453240f5976a03d4603814d02ff12f460240f5b0ca223c9c787ab098a12ec60140c981161c2c169838301ea1ccc0bf83c305a60e0c38586bb0e66492c447882f019105fe16983830e161ccc380808b10aa083408783a502fd083616983830e160f0c399417f811601b4b9f82e1078a05fa07ac0f505a61c2c045820d045a1af444c865510aa0c4c262924b111e222c44987ab255649143a1973b2f9e03bc90e8243021e05fc12297eb0451090e44787ab2e760b4c38586bd1132179431d94c30616032414d862709720912116c4c5243a059a064c65501920c4c31d888f1116224c3d592ab061649143a1973b2f9e19a40778b132f3e2f1a07ac2d3137a0e0a064c6e50192223c92540c9854a4aac42c849b0641022e07a83130c760114b9e93050d62223c446888b03c61eac9bc873d089213241169463011634e46a089710d020a9c2428387070a0df406440f5808a08b4056c63b06261ac40f19305111e11244498743111a4de43d5973d28c6022c6a0897107c61a0415582a7070e0e1407a837d0e8e1d543c880ad048508b6022973d084203ce022800b2e7a03cc262921d17b903ce32a80f3045a0114b9e987117f20f0c5e642c7862601b4ae08039051717941bf8902845b0f14116930511261d0c4459245111e20bc3d580f3078a0efc50a80ef190d03ce145804501170c4c31d86550dca22d44b893050d620e1c447888d2c061eac9bc867d0d023504bad837d01e636fc04593612ae903263a380c9058d0a2e1458769054a0efc2a284ed16d1151614582a30e1615141e48197045a0ef445a89710d2a17941bf993e8a8b0efc23e84ed14dd0a2e15282a905460f0c00486eb097a1314632828b18ad14a6002920f1911146eade939b10e9001618984670482011415482d1285a10f49a08235000a179445d95a925b112761a28825093a493c90886af19c5119e1c095c084830904af8846705ee316c398851a85ef1cc41a282f68a370fa406883090645119e398930c84831cc41a2839508ce090438242f7862601cc902884b05ed119e154873111f2500c98c87d70fb64de4415846b196e188429e8ce326ea33ac233851b157907860f0820e8a33564c29e84dd2e5a186a288c6ad255a4d14963422b8d7a1bac2f9852925861464288822b0f3e1fa2294c5f30bc25a1496143918d7a483c1c8404d809a177208acd9b02290036324873f26ba1bac01284df033a06e43a586c70da200349614523832e4b72290c16718bd146ea6a80be8a1f258c03944f98312213227acbe118b632dc2618b2686f30de459344f387aa0b02276d73d0089127624e8bf083c35824ae981e089d30c74366807282970c740a54039874a00e40b344bb847a32f4bd482c684b7065c12d44b9b1fa0f62121c243058d0176069805c896b2f3401c879489431cc45fa449d823e31e4b8b923d0fc221d467544718d661bfa233c5750332157222bc32f09a60624a5f878924710ff607d879707f911163308602884f002c57143e981a200220cac6c12e82) (ReplayFast.packedGroup 6 0x2f8c2628c0082630134005972119822d6c564861f26ea313cc7e882d315a324a095c53f05a901a6034979f007257c457a920f17aa0aa4189864d17864dcc3ec84bd0f562facbad8465103101a6bcf80392be23002026c00d009a01a4bcf812b2be22fd2095c00d241e4dfc3988cf3169633b4b9f8c8080d30034034873102610436679800b17e901a60348145001a62dc2358bf280d31bac1a2800d009a051435c81e111f213fc086877d09d20cb452285e900d22bfa086c6b9001a090417b810d098631f2086c00d07864bc418e86cd00c50136324804d021a04ac9ae8731028b0034098ccb5098a33ca095c5a3001a4dfc3988b4b000a33ca086c649001a500cb9084a0809b013449f800d1902315439880d109d10136006937f127e1cc46404039809a00e427f893f025604340b3412b927e50b49a0843d021e179497b8847111e2c34417889918d100e6026803909fe1abc927888b25ca134c411816726fe4874385800d2682103421e857f0da203bea2a861a807303bc02686af249e222c92280392e2e00345a3888f09fe4d44202800d285a4d0421e8b450bca484c5974039801a00e45f940ef925e013204ad257249d013602684ff001a0254907816701de13145f984d3104620ac4488851177d03be005833909fe483c0b383c30d5e0034927888b11224b943c593752a220f042918181187a532455b4095809a025407798650e4d03be27f800d11164b94077979f02ce4dd40058c7c81df222c972888f105e13fc0068ae517962f34269882302ce48745e880c92bbe073a04ac04d0d5e13fc375924f11164b94922809509a6208c0b3864d2f3e04ac07792b126e64f1c1518af1159a12f40fd8ae881df03bc32a8bbe82571c2c08f84b517ed03be357924f1116491497284d30c121b94446888f105e2094095886d02620e740a7984708c2117c0c68335066e4d644498743220a013c41187ab271e062c077883f05421cdc3f687f90ef20514996850d0a6e0fec3d1841a83171184269804f12a62bc415087372f4e1d4c3bc81e7028a08e41b8932c829f057cc488af08263184c1cb412b864a2b8a04ac0390d5e493c4459245001a2d1c9b98c3c807313fc006800b00722bb2026c6af0dca00341a2804d072a0cacaed8d97249e5c1c3f0888b248a0e6cb8b9319023e20fc04882b30d52229c2cc84d309ae23cc39b87390f062d1c0c882170a560f8418b83150716132c3a3404d812a043402684d3104620ac328404d801a13145a3804d174e108c61e404d801a0f0cbeb804d156d0436006872b0699025627f81670452134c326920f0e7e04a409580950b12303c269812b0c9a6194447938f021a043c09880f515ed04c62c6972e821b1aa409885110f4607e4586409589fe059c11484d3241e04a4095864d0e7e02540868655181d043635784d327be20c402b870b097e21bc22c8463021904a608f80f31909045e0858c590251043629a864d09fe00342c7849303860704793861b021604a42c1876b03a24f2a04ac231022e134c3578a911172086c283850b082210ec04a92d3097e21bc4468463021a063c3c187850ef61fec0a7818b099d025632a866318d22a4c00480d9012908c6409935925ca2234432860b25a508a6326800d241e1cfc5888c7918fa0324110d5ad039f03d4087416d8d6e1aa4b00404f809e012c2864013a14245ec1ed9144801b073c0098221001a22da009c01309fe05b40e784b702cd004e0e78013033208a41e2876e845313fc0b6816707fe00341148b0d178e31a4b9e8c0484531314599802318510886c2a8012839f4f74009416d802600340b683ff03321dbc1e281cf166e31b45f5813308ce30b20e7c4b700264f74c2a816d097a0d8a0b6d3250025049e093916c82670fbc59b4013802657c4009864d001a24642ad4113aaae21d2037c8d324e900b6a30855680531ae439884c30481004e1ff8013001a0a6c591806f06565c5c91e80290e621ae44c7824080530034037801305360ffc591971726aa224c375847f0226139435e8029041a492c115820f07aa5c5c9aa8893022a43f411e925d199900a6006801305360ffc591806f08fe044c2a884e5044200a4016855925060f54118862525820c743e2915a82275c5c9aa889302ce492c22d94d31989004e00983c51091004e00680250b0e139400986bd092e0a041e2855f019e03760d8893a819f085c850406f84962c7425e8b26804b1cc4c5b401380261cc4c5b80130d721cc41ff846b2806292c5498a7109862af2009c013078a0ffc006802500de2a345558a41058e29a2037c00d07fe004c1e2802524ba222c92284bd14962a4cb8b8a70804b2abc25e8ac88027003490e84b2801b6234009986d07fe00340128ae514ca2f5423e8bd0804b004cc36921107fe00940058181017e324c63985ef1525004ec36921100266234037824300162cf452580bf0bde2d6a037c013311a61b4908800d15d628e457a8217004a060428b8ae280276234c369211001a004c01c800b055229d443a87e3248a090c1ce4013801a4844c36806f07fe004c6008ce9078a02fc1ea84312bb9004ec36801280df2b24009c023017d00360b6986d07fe4844114800d15262b2455886231495003611483ff30da0d14006822924220ffcc36816d00de004c0678b5b167a1abc927888b004a)) (q (ReplayFast.packedGroup 6 0x14400640058072001459e846b001b001401c802500522cf411680250052001401c8b3d0caa017c575800d16720f0c5878259104a1c4c56b8a43111a222c9bc924526320a8c57e966932420c1c12a84bd2e662cb202fc005005200e4026c00b167900a6002800d009a2d1c0128005001a01340148069162235c402f8aec80d3003490784c51641017e002800d00be4c1457f405f800a00340e88039111a222c9bc9245285e4c640488aff0d621f44bcb94cc809b009401480051ae2013429e920f0dd613742cf84f7289e0c9c092840d023e017c5728b170d5201a41a8838115ed01a63dc9223260a2bda02fc11f0dd6167c193805f15e21aa458283812e8e61a202fc3ad271e1bac2cf832704ea047c29e944f07f2057c925888d0f7a01a4566805f097a2ba2034c6a906a20a2c2d5404d800a01345738b2706f21954b348af8809b158c0028069098a2bc458b832b127622ac6c481250cfe22343de97c3160900a60128005001a1bac026816f0b3e00a40c0832716220bc45a3404d8dd6013490e853d022a50f429681390bf1013600280250052013451f84c5149501364128b17098a2c2a012c00500722d040148b1b16b600941578ae1009a017c25e8b3680bf14f4a27827101b215e420f85192fba07fa026cb5b00522c6c49d853d09ba00345a58a4f0312085c2628b2b243a5cb40dc8115204900966b88af50a7a24ec092802916361bac2cf832709ba00945959423023e1aa458483812d2e4ac2012c4c516b5001601c804d004a00140058d7119d1001601c804d004a017c04384dd05521ba400686eb0a7a24ec2cf944f024a0c9c1fc8005180233cc0368cfb2b26508cb9681b91982022c323845d19fe313c28c937308ce0adc3ec97a30265001649d800507ca193490e81c3097a5e1c5f540058dd6167c19383130a7a513c1fc893b024a01b4233800524c502362628aa4810f017c5f78ce90626119c61b405f80be31dc9078ce9098a010202fcd7109ba1bac29e893b0b3e513c092832707f200a45ea806d1912508c39240298a7a513c006893f072206940d540258072009401480518e6223e429e862080531cc4986846b18e5009601c87311a564d740128617282a00a41748114805311ac0148bec809b01343858039001a0144bcf813b1276337c1b18c35239e21440c0888b078249149b98c7280a3013401c870b001a014466f805f18e60f0c034920f0b060d8c2b191be80bf008c61a40518e160034375893b0b3e14f40928327289e0fe402883c3037e017c206808b0742021c3ee8bf30a622f82043cc7d17a2316c97b88e3010d022e115861a810f158c323845d0dca165c32d92f7111e222c400883d25ca0b0c68d882280bf0f0c29e944f07f21bac2cf83271276049402f8bd1025201b611e86a91a45017e49d83c30dd6167c19381350e160aa41cc935511264bdc1d0832705520e649aa889325064bcc011925d1851014629e944f0dd6167c19386bd09ba1c2cac9921d0e7e083c681861700a2017c154839926aa224c10682112ddd017e0068c7d17a204a462d823d0ac643fa028c0690721013602880390016013423e805f2e7a29dc49f839114f9017e5328a6b127e0e42028c039001601a402f804d1792131403483130c762f14187937f0a7a0144a27840d025203d409f810e809b013404680f2809b0aa432a870f00da1e942f2804c80bf195402f82a90e1e01b4b9f87a50bca0134045405f80d25cf4603973d0dd624ec2cf853d25be07bc2628c03243a1034028805e80d3003412d405f844203ca028c655054a03241ae94bc809b05cc961403980a200e403480ef00be01342628cfa809b00e402f806900a201343739375104e134c42f84c5189d017e01c805100d203bc02684d30dce017c65d8b2b0216308202fc03900a201a4077804d09a61b9c9078111010e1aa402f8b1b1826042e2ca816c810f14a408f405f80a20cac01c806901de013437384d3241e044404385c500be047c2ca8b090d6e57d4347838110be1ee43f0823b046e0d44b7f97150fae50bc1f0968b0b6a098202fc039009a014403480ef09a6483c08880870d760cac2948313047a0aa428d895d30c21efc23387a90f4a17941bf838b0fea1ef49ac923d0dbe32f41a9839f0a6a017c08595850a11021e19584d30dce021c0988b5724a2312a098c64d0d661d3c4358839108a04c4ad685288263047c3d18c8f07f24ccc59b411196b6324c67d85950d52494462740ef89fe044490e800d093e10f4206857f01dd044608884ff06c604c449f8c5e82632cac1898467184104460269375098a2d6c4169355127e324c9b98c4e80d31cc4a018039009a0144398930d068a134c3738069022204c49ba8829104e4e3c3d587bd10be1ae439881450bca1b6c1bf8b050d5208f4b9d834f07d10516a608b04826301441a284c502231cc49bf86b90e0e0f0c23584f480d3090408f405180d200e427f814f0a6a01441e2813b004a24bc08887a702620744a414051828a0144600414588d605120a7c14f03a2013427f800d02ce160c0a283c5001633042b18c4f0862582a0b3c4ff004a06343988d2b26ea158c0b383c3105a2bc45e89355055248a20a7c04d029e158c0c58025031b11ac5f0418b82622f8a0a7c4ff029e0094398816714e200d414d4167803a47ea0a7c131028b) (q (ReplayFast.packedGroup 6 0x13602682ba856f003c06795f329e63fdc35c983f167a12f459640cf801e095c2b68571056e04cc012871b0e3e011c067821729e63fa40a182bb961e158457542b785860b1c15b815d001e0b3c0a181d51fd21c5c15d42cf8ada0132163c2b70e3e1c8c04782bb84a606d4b6942b78ada003c37682b70e461b1415d82c38016292a15dc7230e3e15c42b682171f52050c59684b7008201242ab42b78ae20adc3908717280a011a15bc56d0dda1b1415b8697063a501428742b78ae215b4007871b008e085c7ce81430099033e047871b019e011a159d2692435095e0d186b903ae095c0364289a64a0a1e1438aed0d4e0a244428743001e0e049e28a45168e00d425e8b2e851364345a341ef83de24ea143c00b168d098e2b29158843315dc25841d9811e3fa438f8fee80374f1c241801b0fb620ac37a41d589fe050c97641a1800a09c4274831d00e6061414481e4830f050ccaa933e81cf42840e88ed9320607549a19042802b4c641f082b304320052063d2e50e7a02a2025c56514b5011e15d86b931aa011c05f81ab0096155c19380c70ad22a84acf8049273e49845498a71157a0604353863d28b1031e35c80bf0096155c01680c714e2012425940c7817e0e048c2404b8356160455b84dd0a7a50f42b29477024a29c435397ed0521011e025833b008e137c027d72d0c71012e19d98d50b02137427b8639037e011a024d2610342039a01ec00b14d100ee33392350da65d7a000c2170c8615a4a13868b096e220443f88791106221426084c5098e20043d592ab26a24d6491e87870e821d0c2c8805707c20f8c14380c7007614143f7804f000100ee321850d03be19ec34380491a1661ec9de8613240600ec01e848880030a1c0258143071a1f343e787510f664a9474f95552dee000424482630c26182c1ce82cf03b20b8c18c404f850e190c359850d009e050c1c687cf101e4a9474f96f71a2e12242f885cc818f19fc346850128ae342c9de81df030e0c643b380c685570664ad296a72da61b1c12942a7980603a614b8c5f01d20a9c62b8d3f27a90a9e14b8c5f0b4603a458580ad18b5048e19e8122852f316c00580e9178a556c4428743097a314401a829685430dfc1f042979516486c601414f8dbe00b436c410582760412086c10d029e33cc5a586a72faa3102148c3292f850a2ec82977f07720edc31382bf06820d82144c6a72bfd09f60df808e84eb2d1c2b2808a84e308dc191426182be31a46398c7d0d4a18f4afc425f82be0cbc0c7425b822212dc0c540d181a2316a082c247020907d629781f50b0109660a89192805b00b436a95a484a7154c1404005800a0a42125c00510f5091600286c2848700141f54241800a426a04ec005013908260028208847f001421b4223800a088a051c005014508ee002825e825f00140974239800a5c4a11bc005280108c60028a26845b0014608422b800a30fa114c00516d908860028ab284230014635420f800a2ab2106c00517d107fe0028a6083f7001454341f9800a2ae20f9c00517fd079e0028aca83c300145be41cf800a30aa0e2c0051529070e0028ac48383001466941ab800a2b1a0d2c005174506460028ce6831f0014626418d800a33e20c5c00519ad05ce0028bb082df001466d416d800a330a0b3c0051a0105960028b5c82bf0014648414f800a33d20a2c00519e104fe0028cfc826b00145154133800a0f1a098c00514e504a60028af2822b00146504111800a32fa07ac005173103ce0028aa281df001460f40e9800a317206cc0051651035e0028ade819700145a440c9800a2cd2058c005149902460028b18811700145ac4089800a193a043c005157d01c60028bac805b001401683c70d92155c0ac833f05f501b60659905049e0ef42398475068200ca017c6ef09d600ba016c6d512ee01fc36a874b005a1b54369805f036217b202fd2612da65a5430e85bc80a30014399402d852e1b2401640118a060042023d1a50b12468a01cc1f324e90046044801100e100a60028ccb27aa331a00bc7e908a1003e0028017001e2c1c01c8b050c6e0144023921115fe00a4b3582ed15ed00e60028017001e2c1c2b4856515f260a457f4017800a2c1c00b8b09010e2bdc01c8afd00da2bfc9088afb24ba222c39e940d023e03a457184e50276567402f4017800a021c57b8b071612022c0748ae300722bf40368aff09ca1bbc2b4921115f2156ca0894770342005a045c03915fa01b4c2a8afe810f00e457e806d15fe1394043888b0e7a022c4bd8af88117001401c8afd00da2bfc2728b0727b21a9c35e85a115c5021e01c8afd00da2bfc58492f71606251c92e8afa80db001458385651612021c43c940d023e01b457d843d15f205945824087800a2c1c2b292231b1101b60028b070aca4ba45824039960a00145848b0730ca222c39e806d001615a42b28ae315f22bfc074959f15ed003e0028b0715fa2c14028804700722bfc35c84d30aca003c00e86ed00da21e49889637104606040c48af915ee1b1401483cb29ae1e7406b80b880db001458388a3084d00e601c8b0480d3002c012405f896e2be2028c4bd15f500a60028acf160e00a4399803915fe002c2b28ae3114622143a184bd15f6011c10b98ea807312f4c468afa80532c140a58ace804b00140e2400d800a1ccc0584005800a) (ReplayFast.packedGroup 6 0xc435c923503de1ca43368201003a036c000869703b6103ca3f8c2883b7619c54286da81b748d40f78031003a000435c8697063a01cc1848b54806300c435c86dd03de1bb406d417183e253c2018c00103de1ae4394866d0d2e48d4b2e8435086655cc01886e104de557c49340018d7207bc000801d0e5219b491a86ed089a1b7406dc1710a824742000c6b90e5219b434b9235175e2e8406d8001033a002206dc173174e159423893d707e9000635c86970e5219b45d09235175e105c0b981ef0c2e52842ba8a5f000247449038b96804f009c06d41c3832e06be1e4990519360bea08ac4c501e712f408a40798daa01e2071c3bf11a5021e04381e68027023c00980e30daa468a071c58f2141021e04380e3047206bc41781ab03fe1314079864b25561eac058863b054a0fcc25e85e50b7a08d4165952b2b5d021e0718239035e20bc95581ab03fe1964043863511fe19e40e185e52f26095442d80b0838b1ae41e8983e835f1f9c07181ab0016090409897c903f5038e07180f3098a06aa071c1af044206ac0e28139270215dc07141c5835e08840d5866f0932011c0f7871f01c7000c26e80e30a5906be0d781f909be06bc0fc871d039a06aa0bac17512f506be0d581c5026207ec0d781cd897a04e20e2c00b035506be26986e7035602c4189810b08ce021c21581c4833b068c0364139841e04e4555816b154e00f455781af0b0e27e423d8569153100f6555819d007905ae0e68aab02d6567c2628a98839b13740b581af0d7207342d08a68839b06bc0cecaab02d6083c53d98df14b20f2c0ce41af955604e41078aa90aca61d443c9223155e4c1453d4139955604e4107419d8cde011a0b5c20f151a29ec0ce8a690d4e05aa0cec00b155505aebe38a40802b0e0400a829082731a9c01e4121818e13ba075c667008d0256c6a86b92cde1bb409094d9012902962a184fc812b189430b848f08f6189c30b92952ad602940d782c9067e09ea026c0cf042e025402683e0812b06543f187e10e7a488c924404d819e06541bf804d023e4f544408879110a4e3c91187870e8616b492e871107c6492c42894bd012a05ac09c853b1042206c3da8777063203ac0ee96fd03bd04e6225844307ed025609c80f706321edc40884cf24da11041fb404d833a005c02681cd0a6a02520e6c0510db9025600b8195273e14f409c80410d5e0de404a419d8d2606540678017009a067435e800f0c56060428b9243161d067600b804d03461af43164195819e005c026821716b6003caae800b15e904e6321856908a9005e07380cf0272159405780a9018e1d0c4458d8900a2023c58d83bf002e2bd209cc0e7021a04e4445873d168e002caad8aec8273492c5a340e7800e033c03a8565042e02bc0548743018e20cc9b180e70a6a111c58788dd0d72134c4f48057054e2c5c31b8d39099a12f44408879161a4e3c988843d0a92047c30584610d4a076c9b682a12f5e16aa073c075015204e407340a9905a22140544139800e1ae403a85650dda0f2cc0c80cf001e1b140358aeb02863fd2073c743019e039cc3c93c481cf01d400781951aa9005e90d800e800f01d406780070aca085c0578b17098a34e41538879097a1e1c586866d0aee119410c81cd0a59001e06786ed0b3e0cfc36084dd0b4214f4003866f2cd60f2c15c80e704f25cb40bc82fd0e2a09a400b813909ed005e36080a1072614bc00b890282f34814a1b80a11206006444f40e787965e040bc9205283a4d6c0734179af0205241e583d30f2e5b9c4698012800f033c0bc800f0d8213742d08075063a001c1d8819583ca1594035c2b32915001e00786c109ba168429e800704f25afcb96806b01c74c9c27b406b913e038407188d3042e01aa0bcc6c102b213742d086ed0b3e4e049f193d3011e0f744698223074603844ff889e81ff0d64a7880fe819f065451f81791486033c9ea811f268250b421e85e51492290490993890339033e5258879262206745208195147e10f408f86a50b2a033c527807502f2290c26986e3001628e4afa800e83b71a9418a85eb2a2506760bc8a43019e293c03a8565318906560bc8a43019e293c4f4807482f305e431b8a4a82f3292c0678a4f00ea159437e888126a205e425e8a4082f3137452580cf149e1bb42bb852d023614f445f859f063e003c52497cd082209b2067c0cf147e190c0ce8195148a4bac2b38a410dfa05e443c95e31491033e0678a41087a06720bcc54f02f1067608f93d510f2488c428800e819f1c2c0678515148905e60ca8a4502f2290a0cac70b019d05e62b281d2819f293c00780cf147223ec51e86a70d62567c51f86430ad252a2067ca4f001e0d6c51e89551b0a047c9cf8a3e80eb0a1c144804d84ae003c067807502f2085c0ca804d06ce57bc85b90db30fa25fc38c97e6832b06540678179042e01d412b8133215105e6067800f04ae28f40bc84e5282228fc2b4942710f248f40ed946482f3095c03a80cf1496007400581330bad01d6007821300ea05e4525955d003a569451c417984ae01d451e8213019e003c2729411147e15a4a138879110a48f43a19465243206041c48a3880eb033c12b82b707a20aec27286c1242261641fe96a7033a01d414680332a0e14cc227848d02f210ba15dc213019e003c12b94f3009a050c7f781b52d4d)))) (q (q (ReplayFast.packedGroup 6 0x2f9c2cb865d2426117c96b404f8c8a049416882350d4e0cac3c74031801a2bc45aa8b33167a1a9c195835326de484a017c2d1048e00c4ace84e3005d00c61688247026e00be049941e804314f41dd400d806206ac10b818f005e0514006815f0312008446281f2804335c4010403183a2013c006815f004213fc04d86ed0d8200d42bd97f9031605cc0c793c70fb2022c0f9803102763d7ca4f8fef03d607dc0e4408b805e051404d8035031600340af818f00425fe40b993c70fae4de43ec880504be15ec1c0852d117e04f420880f905ae0dda018c02109ba4aac0b98665005e051422f86e7046204d40f983570ce60d7c045831d046e43b47a6934f10b24e5c89f803105060894a9a8163017a1d1a04dc167001a057c0c780230115013e006815f005e0514010804f013606ac0c48217203e4dac821409b81360084b82813f0a7a137401097f902e615ec00697fd2ef2104409e818f04be099a04dc02100a2023c29e84dd2e5a026a027c04f03560604006815f005e051401080c10af615e40b38445031503068d381b50a7a1a62027c0c1042e428406e8020801b008402780dd009e1bc4010800d075e167a052c57701a9003605281f3031e0e0400681ab042e008484981ef0daa18e2060cd9b00410296378802100df0efc19c84dd243e04ec13b84f6809f008405286c1009e07cc1df833901e1013e02780a50796063c00681ab042e0d141c080c10e3e0c7411b927d00de44fa060c0a5031e0e0402783cb02e600340d5821700424e040c5808b046e1ebca4440a5801a06ac10b8167031e514427881f2809f00340d58217292607cc027816709e2063a027d49303e600840c78381014a535cbc086a10a7a013a052c00d03560084b5f818b042e05cc18e8237018244e484187651d7d0036010800d0af600ee02881ee801b00840068051079a5fe418e823722b50036010852723ba0f24006402f814a036c0c0803b02ce00842b5818b0cc200bc05f926511164914085946502bd042e0d180db804202942b5818b09ca497c0db40a5814a062c01084e5282206da052c03b02ce0084272811b027e00bc052815f25ee222c9229241030202fc598808a814b6104010403b804200ec908818a807712640178439004100bec2a8021831e06440178021035602940b38373028a134c37383cd006a062c0cb97ff320a022c0f983290702042c0c6811102e60c7411b8809227204fc01d834301b504460178021035602940b38373028a1b9c0c884d301165ffc0f9810b031a0f340cb9905006a19bc64d80ed04b50296385800d005e0ae401081ab07920644052870b0d6e014492791dd111a15fc9bc84e704aa4eacc7e81f2814b00bc01081ab035206bc385800c805f00bc0b3819102be1adc927888b248a0472017c021035600d40c5819102be1adc05281f3070200bc0a284d308be04440b09379275614dc29c8231026a1624c62882d26aa1d0c9b993c7316505863f28827315e1522088c191028a134c35c81f3004206ac01a815f0dd21adc0c9866701b606344c082051026516a06dc5f30a3a5dc4a1596850b8102960af8021035600d40c586b9005e051405285350276036c0b0858b0ac613f427b931702220fc4206818d0116504c9b982a90c8208dc3ec84030cde5a4c09f81bd069226120b0c191028a057c01081ab006a062cc62882d26aa047206dd42b09f9029601081ab006a04ec06d942b014a396206dc02f032200840d580350316064c333813b0d720d1435b813501b6602c2f185f70bea09ac0ef841303c65a4c1e783491eca42cc8c1816104360e1412641e384aa04ec0af825f02e60a74157866506fe08dcba741dfa39a47a438f91ec832700840d580350316051422f819109a6057c374825f0d6e04fc12d85973236105c3fb81730326179433783cf102e204c9a082ef10d616940c640db8cce1ae4c0585e30da21b5cb49829c805f008499281aa804306440e8802102ce00bc0af86b901b6078c10b8145118a155c0f9988d0092096a0dbc4b7022100be0e8802102ce06440a1802f079607740e88217036d0776c3e925529ad06de7ce94e103e60e040378fde805f00840b386b9032207440a18173005e04fc12e8217036e00840b386ed03a21b12017c02102ce00bc0e881910286077438f86ed03be0c7411b8fce83bf147cc3e955083bb06440a1802102ce1ae40e886ed0d8a0c7411b8fd6805f07440108167005e4f4c13841b7863a08dc7cb8fbb24b209ca010c191004206dc385814303a20774c6383bf28a2491c1ec8fe883bb064435b802102e6493c44592450e1607440af825f08a64cf40a281db830218b2010c1b700425fcc0db81910e16050c0e883d52b4a36f40288ffa836f06440db81f2804306440a2845302be0ae40db81f32882060410b8020836f1adca6a9379111a493a010d2391b021e24305802081b706ac0c481450302623406d818a823b4dcc04540dba4c2092a017c1910d7206ac0af80bf005e609c0f18144805f1ae437680db0356064405f815f2462160410b866702861ae437685571b061b1401785e30a3a0954a40811d0f9209f43c593b7247256e4689402f885a396409d802e81b706ac0c580bf0322050c09f84170d8a06da059c4dd117e14f4c7b40318eda1e4405940018d721a5c191800103de1ae434b81848003) (q (ReplayFast.packedGroup 6 0x220443c87ff26220ab415883008037001400d805127c5006e002853d09ba01442df829f012d001e00680150aca001426e80a9018e1f2c422812115921bb436080bf000e04e42bb80a50a5a2b0c09e93270a7a167c45f86b52caa17e42ce85a708221094a6696250b660dd45388a5f01be007a003c00d002a15940028121159202a49aa801b15264dcc003401b800a003400a85650036048456483cb14be1a24003401b801a0054063888b01521f2c2b284dd004205ac28a8ac90d8202fc04580eb0cde2b0c52f825d0d6a006c54993ab0b4229c2010d6bf01022b22002c005156200bc549800d002a134c4f48aa100422af43528601017d00be0028ab1009202fc00680150aca134c37189e90dfa2a8443f887900424c4455e854b10be06045098a70800b003401e8005079a1ae41ca8015006a159402486fd10f24c44017818105e6168402b8cc5186a2cf45f683290702257c67180211165015e00680150aca1bf443c9311018e20cc02b886531f6118c6148b3317ce045c19483810f590126006809b297100f600a800d007a31cc0549355167a4dcc61a403d800a00d400a8547001a27a401e8261052e0084642403d802a001401a800d13d2134c01e8c9f004233343528601185100f60068015095a63ec35286450136047a002c015001a1594002812119d1001600a800d13d200540068565000a1a940e9803b9982008467d400580a200542a3800d0aca18546608021011e47fc2bf803b19260efc002993907920a54888403b801a005430a86fb10fe01446e084d30366313a00ac0d5002a095c01e81d1002a035401d8022807b00f400a80d506e600340608051011e070c002885111161cf41df831d016e01cc35381e4807b030400680d5002a095c564885111161cf49ea8abd004250a45504023834618b200ac0d50076030402f8023002a0b4c1e881c5009202f455880eb007a646c56140bd80920054060832f00764ef410b87d70fb648f49bc878b0fc20f8c99a818716790126011805f0182005416983d101aa071435c86ef007631cc54982930286085c3628f9d1fee05c473f401580be030401180d50076003400a8c731526002406892610042060464294c928ea4f5200ac05f0182008c35c80d5007600342ab80151562085c2b08bed311a01244598cc4802b008c35c80d50aae017c00a80bd311a012401e84b7154102f600a80c101aa137c01186b905025b4c0c094650fb61e2ca64401580461ae401d80d50dde017c06086c5002a29c40a1813303b1005606a800d0046030402f86a701b6230445e80bd1542226c30086430ad24f643f184d509ae644443f8879056a1ef491e801481b7030435b814307020034060832f06960dea011c05f01aa0f5402880db01ba0304564802314950376028803b0182003406e8ce903b6490a06ec14303aa3fec85d9255025a413a06dc03b018231cc549821703aa42ea049c00d27aa509c642802101d1017e06d80d503321bbc01d800d09be61b4ad293dd055604ecb5396d3264a14d42a184fb0c3a18bc312825304761aac35d86cb0d9e170ca4a824901261d2402f836f04d6580c4468247038e19fc9ac81832a16210c09182ff00e604f4285818481b70354060800d30da4f7499285c301b6003447d920b0ad22f8206dcbd10d4e00ec060800d18e6324c07486b730da190c4fd8c6881ab037455b80f118fa0354bff80dd156e035406d887f0f7a00d466480c117e60ca41c08b470faa33ac01084b719650356679803b19be003407c8bf30d4e035443c92230e2103e667980f118fa037455b80c10076337c35b80f907922e9ca74888b0e7a036a07cc0f118fa037492d8ab681bb036c01d80c110f2488c4288cf30d72074437686c5247a21fc9bc8cdf028653540ec8bf3077e037463e403b8182003401d84dd01f2042c55b86bd0b422fcc353838131d20352085c03b021603e426e8b47021e04445f986bd0b41044601d810b19e603e4060800d0d4e1bdc0d68307251a3322087c03b00a213a2085c0f90076137406086c12ff2606c2d08ba70cce2fcc6778b470d9a232a07cc03b18fa03c606080db10f248f406ed373168d00ee01d9855311a10e2060c0c11879035600693d50df233ac32180d481b700349ea942919d603560108cb2818302fcc3693dd26c902f60068a9306561a9c3859261030216dc0ca40b7801a1be43f9809b80425252049c6610cb63342045d6bf008d020642880be809f038406140318346093a017c54d2c6e117c6624021a6820b4414c8021081a13f404080b70921008621e9341273e50b401085e5005e2d1c5aa8b33167a09d41fa402f80620b44017934108da4e7ca1680210bca00340278bed17e62ff45f3845f100e165c909865d14e221140cb97530c0e2daa027c00d0c8a00c41689341005e5a14236939f285a049401082350d4e013c1bf878d06a9013eab981250bca022c049857f074200343538645102a44d48f9888110f2172c2e493512446580c0278ce881271bc435c86291a91022e00686a70c8a1bc434f881509a221fc3de8353065230a4ae38c3c809f00340278cd906d23342027d21323be33fa018d42d005e00849a085e5001a00c40878bd118e62c5c63492130d4e12ba018d39f285a04940178021268217941688235001a1b8c01886450552013c5f68bf317fa) (ReplayFast.packedGroup 6 0x28dc02c8d39110a1d0c01583df14a20dfc19c83bf06da0dacadd94988003000418e8027007208dc8ac871f22e100e601a8027000a039c69c88850e8621d2000c001079a0c7401e8072804f0014013837308d21dfc00e81750062075cbfb982d034625ec38f8571242e0c74071850f0072013a013c027009659ac3368005003a0f2c00986b930320564029805bb20a051c16e405382b20ae41a3864b2ed21bc400281b5075206e40dd819f09fa0b7420489130466016c132831b043a3cf420e404b804e00d400f870b009610f4002800b047e014c2b28b7515b200ac5b3405383c2035c0388229042e08f435483e30f76543a013c02700a6017c0e886b902b2001419d86f1063a08fc0328067075e018a033d58705ba0afc05a81cb29e2029a032c1d10de20e8c031c59f0b02049a013c05300be0744002833b0026008418e8581012a0bccb96802680a70f2c0a4805300c300842c040538796014a02fc01f0e16017c025c04b010d017e002833b10060f340d3805f032e0bccb9640538cde052415c8053051e07c400a405380be001419d819700a6535c00a80d30171017e002831d047e017a02bc4bd034900ce002803306e60baa019c01f0de2015c097809d0cde0ae464d8197320a014ca6b801501a600ca02bc00505d6018400284c5000a34e443c931100ae008400f8b9100823264b1b81812fa20a6c02a8c1480c304540024057897a0012029c0010042001419d831d240a326cbe894d7286e054cbe680193029008600296bf00ae008402981cd00261bc403083a90b3d018618e97b502f1014e02996bf000a40a402b805f800a0cec20e4021ad7e008202bd36b0025014e009936b0026366c02996bf05be011c00983bf02f2641435c80532d7e0b7c023800500260cec01394d7002a010c35095210e2a071c134932702ee14bc2ec97cc804f00f418180270815014e337831d0cce189cb5f800506761ae43788053077a1a841a080570a2614bc2bd871b087e51ac1604057a52a5dda029c013037655aa015c6a72fa9004e00994310682015cb0e80e52c3a004ca18866f06820ae4378802b006700cc002833b25be101c16e84010475004e18e80530025015e0099781063a014e0e88049a28a00f6002823706260132009d61d003e0014009803d00925e041dc83b7063a189c15f834101da094402982df003a0b72029ca5100b228dc0318a5c80931ae4009961d000a0cec401815901c900f635c803c80271ae4009803d84b21682009c01f000a00f402497810bfa234c00980352c2d012601e88d300021b540cb92750bd9004e93a8012807b007c002803d00925e04b0b4049800a065c175403d8d721c2c00280352cde15dcc1f8053010e04bca438d39125221e4988803d00fa02ac0c08067098a2a7201ec005006a1ae4b378577003a006c1899145005f4d6c2f6401f85a60c74002830d000a00bc00f871f0006049a00fc03d03a2012402b915b3072102c28f9255264e4d0c933819f02321ae413c82d30d72587400f803300c25954203962480af012401d803d03a20b4c35c86f1000a02ec0138303033e066ca10940f2d7e19b4b3784a7094601ec00e80572c3a00cc16680830592101c11d83b30955015e03d819f000a19641d581b9075205a446984fd0c660be436f85b30bca0b1433c825510ba4e9c16c4027804e5afc07080770141009e0aa815700ee009a024c03d03a20b4c37880050092247ca7880fb013e15dc33699130b3600740df861f262e0ef2024c03d03a200bc35c8005033a000c0ae838f033e066c0da81b12c3a4c5c27e808300660ed41f6862703ea1cba01ec005001600bc01e8049000a015c38f805f1a7222143a1822f31d5017e2b2805f31be125453f405f892a29b202bc03d0092001435c80570cda073202bc005008e60fc02998df04c629b2024c3cd06e600d400297ff004212f400e804900ea003c596805515d101260248be50aca455c2c7930a80930a94353894931be5cac2d885e5008a131411a97cb182900f63858087006a1ae4bff8005097a028c064820d054a0e04430947103821f9c333948c8077002c002402f85a6052c002401b819e02c200ac3cb07a500360e88872800f02640a44005805e001c4d0899d000a074400a800d017e1594063821701261f8c41983e107c6164443c8385070e111c07b931100ca207c40889e9318a133a003c03b0276006c00281d1001a1bc419c83bf318e632404786d5046a02fc364817d0da60c7c0ac84e1020e05440cf94b50066041401e8007287633ec44083f9271e345201ec08f000a1c7c0ec8f5f237247140a18141040500ee00281d1002a003401d895312ae02fc2b280c7042e1e243f1881310660f841f18591070a0e1c07b8447103e134c4f494f5101900ee006800503a200ec03580be807700342b28014805f005400281d1001a02fc1979966803f5874b8c828b0852066c072401b802a0034004c5650241001e00a800d27aa64ac01d4005800a001c00d8049006a005400680090042007c60784831851007e0028007003600d4010800900920054006801f18d233949e3401f800a001c00d8035004200240248015001a120c4d0899d003d00862bd8020801300d42bd97f9002a003456e8b7b01524d549b980090043606c33380b2803f003400a845f0aca571c37e84db09b2))) (q (ReplayFast.packedGroup 6 0x1e00080510029000e0018007097a004200ac01902c90046008816f0192000c00380010422002c106831308ce073a008c003000e002c1068011039d001e01a800300a209c401a8051006a002c0018069251a001c00c830702ca11e40074011ae7a0322003c0190251000e25e80030056001c02880110d4e002c00c8aec8023000c028802b000e13a40158003000e043400a990d10f2488c98292c70d5e00440a68c2e802b00ac0018007021a0054c86887924464c1461140158d4e002c5f240118c6e518c97c8c3a800f005431b85650dfa21e49118003000e014400883bf319a0064007930515ea2cdc02a928d09ce00745a040118006008a006c0510049000e00580010266000c18984bd001600d4000802b005e01d45748b0d2ff21a9c59698bb001d000e25e86b9006a000401580032ff6005400d400380061ae426280350af612f4006802b03a2200c2f68213043e07c40f6801126821b7c1bf83e70fc61cf4063802880235d8cb98914b1d7a3f340089148805f005418840038006023a015d3dd0025005600a800b0266001c034802b006a12f418e8ad5076100ae00a831d02660f4402440158016151c000805103424f8c2df853d09ba01fc469828509ed004e262800d801a004c0048015054e00bc0b68017065e001428d80d8802b0034017800102d9004e002802f001a05b401a80f2801b0014009800d00a20052006c033054e00340d18013005e0efc19c97f3288200ac595848117360a8c4208862801b004c017820900190056009802f00322caa006c013005e3084009802f006222143a18879262221fc9bc87bd196a00dc020801517c61a9c0358381052200241ef803919464d24342800d299900e61838033054e004c017928d173500560198015054d00de009802f196a00cc15389cd13a221e4988963710ca06042308463006e0cc4199832931962f8c0e89450806f004c0178cb500660a9c29286a717c60efcc638079057900ce009839500460012018c013005e120437e4013800a00041538013001209fc026401380020a9c31b8035097a004cbfc92bd008232642b286fd015221e49aa9311094a2192017c005005e00cc018800b074d00ce00585a3005e00c43538ae7015a2eda018c1e9005f0014385800701de4c1444592450e160144017801901b100be1df80d926e60a9a00ec14d0415005e0048017000a0004017803b003a05fc01880af177100c631b86a7288a062425e8c22803b001401d802f002e1ae40048031003a13140198045029e17942f9848b001e044c96c403380021054440938f0f560d94007831304fe12ec5da4031802e10e2017c02f000a1ae40048557064e00c428d800e80630004116402f800a0024000822d005e08aa00bd88d006200140008009002e031c3f18875001d005e604827f002d00c60048005000208b4017988d045500be095800e805b085c462402b83ae0822013c00300a100661c1831300e6009c004802500024814425802b2686067c047946d037606e40da90bb1ff639247b5803f05ce477410a8109006e03f400c831b2ece595c0bd912b0202442406682252b1100ae012920510961bc40158877001200b4370853d02aa4d6c061402d80124814bb1810301864f8c0aa402b8012481404280c50bf200640614027a40a212c01283c91936065cba9920527c6021406281530032081a011c05100d1006e6318b9f13ae276c16d4013854e26b44d882db1721002600280130076006c000800914ea1a9caad887f0f7a2a24a87823508322b04168808c8013006c0008051002600ec01386a7001229b40f78022804f004c00d800100a2195431b990d131a21e4911930503de29f200dc03b004e29940098a770056006a013c01b00260aa4013802d15125f1c95886a526aa2b0444288630aca15a455d939f154900b60098677111600b433d924e805b004c33b888b1a8e21e491e9502804f0014005839500430cec18981332d8e007e902802e802b1bc40374013800a07ec043800b02625cf400d400780a2023a000c001063a4f4c15c81490cde00049028007051e5fe464d8013032e054cc0a4013800e0ae40a48001000a0cec0fe80192882535ca1b97cc800f0014000833b240a4d6c1e586388003004c24a8001004e004c01e807303461c7c03640018026068c00086b9000a0f2c33793d30292010c0039905005a056c04487e90e29004e00f80330796009c00080050026008418981dd0486039c1228ff48027009c00f81490796018400f83cb0026001419d814900020054337804305721ae437884a9094e00c2019c3cb0026001419d80270292000400a866f00860ae435c86f1008e006c25484a7062600c6044851d0e2a64140da841c803f007c000809d004e001401e84c515a603d452b886324d23552013c001003e001401a9617079a00040e88035029200540f88032800300041e58027032e326cc8280050676017416e402780020f2c0108001000a0f2c009833b004e06d431c40278002535c1a083cb029205d42c080050676016a000c02700020dcc234959b2fee60b40d185710062089c18e80ff0a1d000600f80050002015c0028001004e34e44428743009600f46aa80388097001400f83cd2ffe008425e8b9f173a2dcc02a8b64807307340024001863a007c013870b000a00d4000808714a6) (q (ReplayFast.packedGroup 2 0xc00b832f0012146c026400d800e00040098003002e0cbc004800d0702004400a821709f10056001801700120cbc28d80ca8023000c00b800924c20604016400d8a3604a2000c007000200440018069001a0242008c00300420132006c1330626009c00f83b0800f0034000c0030002001c02880190099) (ReplayFast.packedGroup 1 0xa002c0008007001a000c0078009260a04a41c085d0800f001c000400d8006000402680078e16002c02880188003002c0038001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37947 : (runProg 6 (evenMask 217) (s37947,get4 s37947 0) p37947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h40 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37947 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R Z7271 u64 64),(R u1 Z6 1)⟩,⟨Z749,Z4632,(R (R Z7851 u64 64) u110 110),Z749⟩,⟨(R u106 Z1740 106),(R Z5414 u120 120),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2722 53),Z6767,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3877,(R Z7424 u30 30),(R u68 Z173 68)⟩,⟨(R u4 Z982 4),(R Z4960 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u40 Z1935 40),Z5565,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u57 Z2918 57),Z6909,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4173 u86 86) u120 120),(R (R Z7528 u30 30) u47 47),(R u68 Z372 68)⟩,⟨Z1179,(R (R Z5096 u86 86) u91 91),Z1179,Z1179⟩,⟨Z2193,(R Z5871 u120 120),Z2193,Z2193⟩,⟨Z3199,Z7042,Z3199,Z3199⟩⟩,⟨⟨Z599,(R Z4366 u91 91),(R (R Z7696 u30 30) u64 64),Z599⟩,⟨(R u32 Z1395 32),Z5224,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2449 u112 112),(R Z6456 u30 30),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3441,(R (R Z7171 u47 47) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3730,Z7299,(R u65 Z25 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4696 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1797,(R Z5453 u91 91),Z1797,Z1797⟩,⟨(R u117 Z2742 117),Z6806,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4061 u91 91),(R (R Z7444 u30 30) u31 31),(R u65 Z214 65)⟩,⟨Z1018,(R Z4998 u120 120),Z1018,Z1018⟩,⟨Z2014,Z5661,Z2014,Z2014⟩,⟨(R u121 Z2944 121),Z6938,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4210,(R (R Z7588 u30 30) u31 31),(R u65 Z431 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5130 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2230,(R Z6086 u110 110),Z2230,Z2230⟩,⟨Z3254,Z7074,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z634 78),(R Z4407 u120 120),(R (R Z7733 u30 30) u31 31),(R u78 Z634 78)⟩,⟨(R Z1473 u31 31),(R Z5264 u120 120),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6562 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,Z7197,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3783,Z7351,(R u68 (R u65 Z63 65) 68)⟩,⟨Z887,(R Z4910 u86 86),Z887,Z887⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z5487 u91 91),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u53 Z2760 53),(R Z6846 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z301,(R Z4107 u120 120),Z7466,Z301⟩,⟨(R Z1070 u86 86),Z5046,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5704 u120 120),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u121 Z3037 121),Z6974,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z505,Z4260,Z7641,Z505⟩,⟨(R u121 Z1280 121),(R Z5164 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2278 124),(R Z6254 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3337,(R Z7108 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z692 78),Z4490,(R (R Z7764 u30 30) u110 110),(R u78 Z692 78)⟩,⟨Z1533,(R Z5325 u91 91),Z1533,Z1533⟩,⟨(R Z2610 u122 122),(R (R Z6697 u64 64) u110 110),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3570,Z7220,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,Z7400,(R u4 Z156 4)⟩,⟨Z940,Z4935,Z940,Z940⟩,⟨(R u53 Z1888 53),Z5533,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2820 53),Z6885,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z332,(R Z4141 u86 86),Z7499,Z332⟩,⟨(R Z1154 u31 31),(R Z5072 u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5794,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R (R Z7005 u31 31) u110 110),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4316 u91 91),(R Z7663 u110 110),(R u4 Z557 4)⟩,⟨Z1322,Z5194,Z1322,Z1322⟩,⟨Z2347,(R Z6346 u64 64),Z2347,Z2347⟩,⟨Z3384,(R Z7135 u30 30),Z3384,Z3384⟩⟩,⟨⟨Z732,Z4532,Z7801,Z732⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5359 u120 120),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2663,(R Z6739 u31 31),Z2663,Z2663⟩,⟨Z3614,(R Z7244 u110 110),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R Z7284 u47 47),(R u1 Z12 1)⟩,⟨Z753,Z4644,Z753,Z753⟩,⟨(R u106 Z1749 106),(R Z5423 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2726 53),Z6781,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3881,(R Z7430 u110 110),(R u1 Z180 1)⟩,⟨(R u4 Z989 4),(R Z4965 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1949,Z5576,Z1949,Z1949⟩,⟨(R u57 Z2926 57),(R Z6916 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u86 86),(R (R Z7538 u31 31) u64 64),(R u1 Z389 1)⟩,⟨(R u32 Z1184 32),(R (R Z5101 u86 86) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2211 u47 47),(R Z5990 u30 30),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7052 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z615,Z4380,(R (R Z7704 u31 31) u64 64),Z615⟩,⟨(R u32 Z1405 32),Z5230,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6489 u64 64),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3462,Z7177,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,Z7318,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4714 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R (R Z5460 u91 91) u120 120),Z1805,Z1805⟩,⟨(R u117 Z2747 117),(R Z6820 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,Z4068,(R (R Z7450 u30 30) u47 47),Z228⟩,⟨(R u53 Z1032 53),Z5004,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2023,(R Z5676 u120 120),Z2023,Z2023⟩,⟨(R u57 Z2955 57),Z6944,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4232,(R Z7603 u31 31),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1239 57),(R Z5136 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,(R Z6100 u64 64),Z2236,Z2236⟩,⟨Z3259,(R Z7079 u47 47),Z3259,Z3259⟩⟩,⟨⟨Z641,Z4418,(R (R Z7739 u30 30) u31 31),Z641⟩,⟨Z1479,Z5290,Z1479,Z1479⟩,⟨Z2576,(R (R Z6598 u31 31) u64 64),Z2576,Z2576⟩,⟨Z3530,(R Z7201 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3789,(R (R Z7366 u31 31) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z905,(R Z4916 u86 86),Z905,Z905⟩,⟨(R u40 (R u4 Z1837 4) 40),(R (R Z5499 u91 91) u120 120),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2784 117),(R (R Z6855 u31 31) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z306,Z4120,(R Z7473 u64 64),Z306⟩,⟨(R Z1098 u30 30),(R Z5053 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 Z2046 40),(R Z5728 u120 120),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u124 Z3085 124),(R Z6979 u47 47),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z517,Z4270,(R Z7645 u30 30),Z517⟩,⟨Z1302,(R Z5170 u86 86),Z1302,Z1302⟩,⟨(R Z2316 u47 47),Z6294,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3352,Z7113,Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4506,(R (R Z7768 u30 30) u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨Z1593,Z5331,Z1593,Z1593⟩,⟨Z2632,Z6713,Z2632,Z2632⟩,⟨Z3578,(R Z7226 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,Z7404,(R u68 Z161 68)⟩,⟨Z950,Z4941,Z950,Z950⟩,⟨(R u117 Z1905 117),(R Z5538 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2844 117),Z6889,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4146 u86 86),Z7504,(R u4 Z339 4)⟩,⟨Z1158,(R Z5077 u86 86),Z1158,Z1158⟩,⟨(R u121 Z2125 121),(R Z5813 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4336 u91 91),(R Z7672 u64 64),(R u4 Z564 4)⟩,⟨Z1331,Z5202,Z1331,Z1331⟩,⟨(R u48 Z2362 48),Z6358,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3390,(R Z7143 u31 31),Z3390,Z3390⟩⟩,⟨⟨Z736,Z4546,(R Z7824 u47 47),Z736⟩,⟨Z1659,Z5371,Z1659,Z1659⟩,⟨Z2678,Z6748,Z2678,Z2678⟩,⟨Z3619,(R (R Z7248 u30 30) u31 31),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R (R Z7289 u64 64) u110 110),(R u1 Z16 1)⟩,⟨Z757,(R Z4680 u120 120),Z757,Z757⟩,⟨Z1765,(R Z5429 u91 91),Z1765,Z1765⟩,⟨(R u53 Z2732 53),(R Z6789 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3885,(R Z7434 u30 30),(R u1 Z192 1)⟩,⟨(R u68 Z1004 68),Z4974,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5582 u120 120),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2936 121),(R Z6928 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4190,(R (R Z7563 u64 64) u110 110),(R u65 Z415 65)⟩,⟨Z1195,(R Z5107 u86 86),Z1195,Z1195⟩,⟨Z2220,(R Z6026 u64 64),Z2220,Z2220⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7061,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4398,Z7716,(R Z621 u14 14)⟩,⟨(R u124 Z1436 124),Z5247,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6518 u110 110),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3489,(R Z7187 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,Z7332,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4720 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R Z5475 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2752 117),(R Z6825 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4086,(R Z7454 u31 31),(R Z254 u14 14)⟩,⟨(R u53 Z1039 53),(R Z5025 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2027 u104 104),Z5682,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z3012 57),Z6957,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4240 u120 120),(R Z7628 u110 110),(R u106 Z470 106)⟩,⟨(R u57 Z1250 57),(R Z5142 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2240,Z6138,Z2240,Z2240⟩,⟨(R u124 Z3291 124),Z7084,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4471,(R (R Z7747 u30 30) u64 64),(R u78 Z679 78)⟩,⟨Z1487,(R Z5308 u120 120),Z1487,Z1487⟩,⟨Z2585,(R Z6642 u47 47),Z2585,Z2585⟩,⟨Z3540,(R Z7206 u31 31),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,(R Z7373 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z915 u86 86),Z4921,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1854 68),Z5521,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,(R Z6874 u110 110),Z2806,Z2806⟩⟩,⟨⟨Z317,(R Z4126 u86 86),(R Z7482 u64 64),Z317⟩,⟨(R Z1102 u30 30),(R Z5059 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,(R Z5743 u120 120),Z2083,Z2083⟩,⟨(R u124 Z3095 124),(R Z6988 u110 110),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z541,Z4294,(R Z7650 u30 30),Z541⟩,⟨(R Z1311 u30 30),(R Z5181 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2321 u47 47),(R Z6310 u30 30),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3359,(R Z7117 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z705,Z4511,(R (R Z7781 u31 31) u64 64),Z705⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5336 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2639,Z6719,Z2639,Z2639⟩,⟨Z3586,Z7230,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,Z7411,(R u68 Z165 68)⟩,⟨(R Z967 u91 91),(R Z4948 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),Z5554,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2848 117),(R Z6897 u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4158 u86 86),(R Z7511 u64 64),(R u4 Z346 4)⟩,⟨Z1163,(R (R Z5084 u86 86) u120 120),Z1163,Z1163⟩,⟨(R u106 Z2166 106),(R Z5833 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7030 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4346 u91 91),(R (R Z7682 u47 47) u110 110),(R u68 Z580 68)⟩,⟨(R Z1339 u122 122),(R Z5210 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2441,Z6394,Z2441,Z2441⟩,⟨Z3417,(R Z7157 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z740,Z4598,(R Z7828 u110 110),Z740⟩,⟨(R u65 Z1694 65),Z5391,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2692 u60 60),Z6753,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3635,(R Z7255 u30 30),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,Z7293,(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4690,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1787,(R Z5446 u91 91),Z1787,Z1787⟩,⟨(R u117 Z2738 117),Z6794,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4050 u86 86),(R Z7440 u110 110),(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),Z4991,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,Z5655,Z1977,Z1977⟩,⟨(R u121 Z2940 121),Z6934,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4198,Z7576,(R u65 Z424 65)⟩,⟨Z1205,(R Z5113 u86 86),Z1205,Z1205⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨Z3244,Z7069,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z629 78),Z4403,(R (R Z7729 u64 64) u110 110),(R u78 Z629 78)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5256,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6538 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3498,Z7191,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R Z7339 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z877,(R Z4905 u86 86),Z877,Z877⟩,⟨(R u4 Z1822 4),(R Z5482 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),Z6831,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4100,(R Z7459 u31 31),(R Z277 u86 86)⟩,⟨(R u117 Z1064 117),Z5034,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u40 Z2033 40),Z5696,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6970 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4253 u91 91),(R Z7634 u31 31),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1268 121),(R Z5157 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2249 48),Z6174,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,(R Z7094 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z684 78),Z4479,(R (R Z7760 u30 30) u47 47),(R u78 Z684 78)⟩,⟨Z1497,(R Z5319 u91 91),Z1497,Z1497⟩,⟨Z2605,Z6682,Z2605,Z2605⟩,⟨Z3563,(R Z7214 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3808,(R (R Z7396 u47 47) u64 64),(R u4 Z146 4)⟩,⟨Z926,Z4926,Z926,Z926⟩,⟨Z1871,Z5527,Z1871,Z1871⟩,⟨(R u53 Z2810 53),(R Z6881 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z327,(R Z4133 u86 86),(R Z7486 u47 47),Z327⟩,⟨(R Z1150 u31 31),(R Z5065 u86 86),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u57 Z2100 57),(R Z5749 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R (R Z6992 u30 30) u31 31),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4300 u120 120),(R (R Z7656 u31 31) u110 110),(R u4 Z548 4)⟩,⟨Z1316,(R (R Z5188 u86 86) u120 120),Z1316,Z1316⟩,⟨(R Z2342 u110 110),Z6330,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3376,(R Z7127 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z716,Z4522,(R (R (R Z7791 u31 31) u47 47) u110 110),Z716⟩,⟨(R (R Z1604 u91 91) u96 96),Z5354,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2649,Z6732,Z2649,Z2649⟩,⟨Z3594,Z7236,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3873,Z7415,(R u68 Z169 68)⟩,⟨(R u4 Z973 4),(R Z4954 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u40 Z1928 40),Z5560,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2881 u64 64),Z6903,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4166 u86 86),Z7520,(R u68 Z361 68)⟩,⟨Z1172,(R (R Z5090 u86 86) u91 91),Z1172,Z1172⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5858 u120 120),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7036 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4354 u91 91) u120 120),(R Z7687 u64 64),(R u68 Z587 68)⟩,⟨(R Z1363 u31 31),(R Z5217 u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2445,(R Z6434 u110 110),Z2445,Z2445⟩,⟨Z3424,(R (R Z7167 u47 47) u110 110),Z3424,Z3424⟩⟩,⟨⟨Z744,Z4614,(R Z7844 u110 110),Z744⟩,⟨Z1712,Z5406,Z1712,Z1712⟩,⟨(R u124 Z2706 124),(R Z6761 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3644,(R Z7263 u31 31),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R Z7275 u47 47),(R u1 Z7 1)⟩,⟨Z750,(R Z4634 u120 120),(R (R Z7852 u47 47) u64 64),Z750⟩,⟨(R u106 Z1743 106),(R Z5419 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2723 53),Z6768,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3878,(R Z7425 u31 31),(R u68 Z174 68)⟩,⟨(R u4 Z984 4),(R Z4961 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u40 Z1937 40),Z5572,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2920 57),Z6910,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4174 u86 86) u120 120),(R Z7529 u30 30),(R u68 Z377 68)⟩,⟨Z1180,(R (R Z5097 u86 86) u91 91),Z1180,Z1180⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7044 u31 31),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z611,(R Z4368 u91 91),(R Z7700 u31 31),Z611⟩,⟨Z1396,Z5226,Z1396,Z1396⟩,⟨(R Z2450 u112 112),(R Z6478 u110 110),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3445,(R Z7172 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R Z7303 u110 110),(R u65 Z26 65)⟩,⟨Z811,Z4702,Z811,Z811⟩,⟨Z1799,(R Z5456 u91 91),Z1799,Z1799⟩,⟨(R u117 Z2743 117),Z6816,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4062 u91 91),(R Z7445 u30 30),(R u65 Z218 65)⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨Z2018,Z5662,Z2018,Z2018⟩,⟨(R (R u121 Z2945 121) u122 122),Z6941,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z436,Z4212,(R (R Z7593 u30 30) u110 110),Z436⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5132 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2232,(R Z6090 u47 47),Z2232,Z2232⟩,⟨Z3256,Z7075,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z635 78),(R Z4408 u120 120),(R (R Z7736 u30 30) u31 31),(R u78 Z635 78)⟩,⟨Z1474,Z5266,Z1474,Z1474⟩,⟨Z2560,(R (R Z6592 u31 31) u47 47),Z2560,Z2560⟩,⟨Z3506,(R Z7198 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,(R (R Z7353 u30 30) u31 31),(R u68 (R u65 Z64 65) 68)⟩,⟨Z888,(R Z4912 u86 86),Z888,Z888⟩,⟨(R u4 Z1833 4),(R (R Z5495 u91 91) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z302,(R Z4108 u120 120),(R Z7467 u64 64),Z302⟩,⟨Z1082,(R Z5047 u120 120),Z1082,Z1082⟩,⟨(R u40 Z2042 40),Z5707,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z3039 121),Z6975,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z512,Z4266,(R Z7642 u64 64),Z512⟩,⟨(R Z1282 u91 91),(R Z5166 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6278 u110 110),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3339,(R Z7109 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z695 78),Z4496,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u78 Z695 78)⟩,⟨(R u78 Z1536 78),(R Z5326 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2611 u122 122),(R (R Z6698 u64 64) u110 110),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3574,(R Z7223 u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R Z7401 u30 30),(R u4 Z157 4)⟩,⟨Z941,(R Z4937 u91 91),Z941,Z941⟩,⟨(R u53 Z1891 53),Z5534,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2821 53),Z6886,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z333,(R Z4142 u86 86),Z7501,Z333⟩,⟨(R Z1155 u31 31),(R (R Z5073 u86 86) u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5803 u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7007 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4322 u91 91),Z7665,(R u4 Z560 4)⟩,⟨Z1325,Z5196,Z1325,Z1325⟩,⟨(R u48 Z2350 48),(R Z6348 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,(R (R Z7136 u30 30) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z733,Z4536,(R Z7813 u110 110),Z733⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5362,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2665,(R Z6744 u110 110),Z2665,Z2665⟩,⟨Z3615,(R Z7245 u47 47),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,Z7285,(R u1 Z13 1)⟩,⟨Z754,Z4646,Z754,Z754⟩,⟨(R u106 Z1752 106),(R Z5425 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2728 53),Z6782,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3882,(R Z7431 u47 47),(R u1 Z181 1)⟩,⟨(R u4 Z990 4),Z4967,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1957,(R Z5577 u120 120),Z1957,Z1957⟩,⟨(R u57 Z2927 57),Z6919,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4184 u86 86),(R Z7551 u64 64),(R u1 Z392 1)⟩,⟨Z1186,(R Z5103 u86 86),Z1186,Z1186⟩,⟨(R Z2212 u47 47),(R Z5994 u31 31),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3211,Z7055,Z3211,Z3211⟩⟩,⟨⟨Z618,Z4388,(R Z7708 u110 110),Z618⟩,⟨(R u32 Z1406 32),(R Z5231 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 Z2467 48),(R Z6490 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,Z7180,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7319 u64 64),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4715 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,(R Z5462 u91 91),Z1808,Z1808⟩,⟨(R u117 Z2748 117),Z6821,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4074,(R Z7451 u30 30),(R Z249 u14 14)⟩,⟨(R u53 Z1033 53),(R Z5008 u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2024 u104 104),Z5678,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2999,(R Z6945 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z464 u42 42),Z4234,(R (R Z7604 u31 31) u64 64),(R Z464 u42 42)⟩,⟨(R u57 Z1242 57),(R Z5137 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,Z6110,Z2237,Z2237⟩,⟨Z3260,Z7080,Z3260,Z3260⟩⟩,⟨⟨Z644,Z4420,(R (R (R Z7740 u30 30) u31 31) u64 64),Z644⟩,⟨Z1481,(R Z5299 u120 120),Z1481,Z1481⟩,⟨Z2581,(R Z6614 u110 110),Z2581,Z2581⟩,⟨Z3531,Z7203,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3791,(R (R Z7367 u31 31) u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z911 u86 86),(R (R Z4917 u86 86) u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1838 4),(R Z5502 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),(R Z6859 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z310,(R Z4122 u86 86),(R Z7479 u110 110),Z310⟩,⟨Z1099,Z5056,Z1099,Z1099⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5730,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u124 Z3086 124),Z6980,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z526,Z4272,(R Z7647 u30 30),Z526⟩,⟨Z1303,(R Z5171 u86 86),Z1303,Z1303⟩,⟨(R Z2318 u47 47),Z6298,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3353,(R Z7114 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4508,(R (R Z7772 u31 31) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1594,Z5332,Z1594,Z1594⟩,⟨Z2633,Z6714,Z2633,Z2633⟩,⟨Z3579,Z7227,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R Z7407 u110 110),(R u68 Z162 68)⟩,⟨Z956,Z4943,Z956,Z956⟩,⟨(R u117 Z1907 117),Z5540,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2845 117),Z6890,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4148 u86 86),(R Z7508 u110 110),(R u4 Z340 4)⟩,⟨Z1160,(R Z5079 u86 86),Z1160,Z1160⟩,⟨(R u121 Z2126 121),(R Z5824 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4338 u91 91),(R Z7678 u110 110),(R u4 Z566 4)⟩,⟨(R Z1336 u122 122),(R Z5204 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2438,(R Z6362 u30 30),Z2438,Z2438⟩,⟨Z3412,(R (R Z7144 u31 31) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z737,Z4548,Z7825,Z737⟩,⟨(R u1 Z1663 1),Z5372,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,Z6749,Z2679,Z2679⟩,⟨Z3620,(R Z7249 u30 30),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R Z7290 u47 47),(R u1 Z17 1)⟩,⟨Z758,Z4686,Z758,Z758⟩,⟨Z1770,(R Z5430 u91 91),Z1770,Z1770⟩,⟨(R u53 Z2735 53),(R Z6790 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3886,(R Z7435 u31 31),(R u1 Z193 1)⟩,⟨(R u68 Z1006 68),(R Z4975 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5583 u120 120),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2937 121),(R Z6931 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4192,(R Z7566 u64 64),(R u65 Z418 65)⟩,⟨(R u32 Z1197 32),(R Z5109 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2221,Z6030,Z2221,Z2221⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7066,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4400,(R Z7717 u64 64),(R u78 Z626 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5249,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2507,(R Z6522 u47 47),Z2507,Z2507⟩,⟨Z3491,Z7188,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7333 u30 30),(R u65 Z34 65)⟩,⟨Z859,Z4730,Z859,Z859⟩,⟨Z1816,(R Z5476 u91 91),Z1816,Z1816⟩,⟨Z2753,(R Z6826 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z256 78),Z4088,(R Z7456 u31 31),(R u78 Z256 78)⟩,⟨(R u53 Z1041 53),Z5027,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2028 u104 104),(R Z5683 u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z3013 57),(R Z6958 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4246,(R (R Z7629 u64 64) u110 110),(R u78 Z472 78)⟩,⟨(R u57 Z1251 57),(R (R Z5144 u86 86) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2241,(R Z6154 u110 110),Z2241,Z2241⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7086 u31 31),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z680 78),Z4472,(R (R Z7750 u30 30) u110 110),(R u78 Z680 78)⟩,⟨Z1490,(R Z5309 u120 120),Z1490,Z1490⟩,⟨Z2598,Z6646,Z2598,Z2598⟩,⟨Z3548,(R Z7211 u110 110),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R Z7382 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z916 u86 86),(R Z4922 u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1859 68),Z5523,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),Z6876,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z321,(R Z4128 u86 86),(R (R Z7483 u47 47) u110 110),Z321⟩,⟨Z1129,(R Z5061 u86 86),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z5745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3096 124),(R Z6989 u47 47),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4297 u120 120),(R (R Z7651 u30 30) u64 64),(R Z543 u91 91)⟩,⟨(R Z1313 u30 30),(R Z5182 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2332,(R Z6314 u31 31),Z2332,Z2332⟩,⟨Z3372,Z7123,Z3372,Z3372⟩⟩,⟨⟨Z706,Z4512,(R (R Z7787 u31 31) u110 110),Z706⟩,⟨(R (R Z1601 u91 91) u96 96),Z5338,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2645,Z6720,Z2645,Z2645⟩,⟨Z3589,Z7233,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,Z7412,(R u68 Z166 68)⟩,⟨(R Z968 u91 91),Z4950,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1914 117),(R Z5555 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2857 u120 120),Z6899,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4159 u86 86),(R Z7512 u30 30),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1165,(R Z5086 u86 86),Z1165,Z1165⟩,⟨(R u106 Z2177 106),(R Z5834 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3158,(R (R Z7031 u47 47) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z581 68),(R Z4347 u91 91),(R Z7683 u110 110),(R u68 Z581 68)⟩,⟨(R Z1340 u122 122),(R Z5211 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2442,(R Z6398 u64 64),Z2442,Z2442⟩,⟨Z3418,(R Z7163 u110 110),Z3418,Z3418⟩⟩,⟨⟨Z741,Z4604,(R (R Z7831 u47 47) u64 64),Z741⟩,⟨(R u65 Z1698 65),(R Z5393 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2694 124),(R Z6755 u31 31),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3637,(R (R Z7256 u30 30) u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,Z7295,(R u65 Z22 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4692,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1788,(R Z5448 u91 91),Z1788,Z1788⟩,⟨(R u117 Z2739 117),Z6795,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4052 u86 86),(R Z7441 u47 47),(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),Z4993,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u40 Z1981 40),Z5657,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u121 Z2941 121),Z6935,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4200,(R Z7577 u64 64),(R u65 Z427 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5114 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2225,Z6058,Z2225,Z2225⟩,⟨Z3245,Z7070,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z631 78),Z4404,(R Z7730 u47 47),(R u78 Z631 78)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5257,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6542 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,(R Z7192 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,Z7341,(R u4 (R u1 Z38 1) 4)⟩,⟨Z879,(R (R Z4906 u86 86) u91 91),Z879,Z879⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z5483 u91 91),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2757 53),(R Z6835 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,Z4104,(R (R Z7460 u31 31) u64 64),Z281⟩,⟨(R u117 Z1065 117),Z5035,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u40 Z2036 40),Z5697,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6971,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4254 u91 91),Z7635,(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1270 121),(R Z5159 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6218 u110 110),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3323,(R Z7098 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z686 78),Z4480,(R Z7761 u30 30),(R u78 Z686 78)⟩,⟨Z1498,(R Z5321 u91 91),Z1498,Z1498⟩,⟨(R Z2607 u122 122),(R (R Z6690 u47 47) u110 110),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3564,Z7215,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,(R Z7397 u64 64),(R u4 Z153 4)⟩,⟨Z928,Z4929,Z928,Z928⟩,⟨(R u53 Z1874 53),(R Z5528 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z328,(R Z4134 u86 86),(R (R Z7487 u47 47) u64 64),Z328⟩,⟨(R Z1151 u31 31),(R Z5067 u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2102 57),Z5752,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R Z3100 u122 122) 124),(R (R Z6997 u30 30) u110 110),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4306,(R (R Z7657 u31 31) u47 47),(R u4 Z551 4)⟩,⟨Z1317,(R (R Z5189 u86 86) u120 120),Z1317,Z1317⟩,⟨(R Z2344 u110 110),(R Z6334 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3378,(R (R Z7128 u30 30) u31 31),Z3378,Z3378⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),Z4523,(R (R (R Z7793 u31 31) u64 64) u110 110),(R (R Z728 u31 31) u47 47)⟩,⟨(R u32 Z1623 32),Z5355,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2659,Z6733,Z2659,Z2659⟩,⟨Z3595,(R Z7237 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3874,Z7421,(R u68 Z170 68)⟩,⟨(R u4 Z976 4),(R Z4955 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1929,Z5561,Z1929,Z1929⟩,⟨(R u57 Z2914 57),Z6905,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4167 u86 86),(R Z7521 u64 64),(R u68 Z365 68)⟩,⟨Z1176,(R (R Z5091 u86 86) u91 91),Z1176,Z1176⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5859 u120 120),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7037,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4355 u91 91) u120 120),(R (R Z7688 u30 30) u31 31),(R u68 Z589 68)⟩,⟨(R Z1364 u31 31),(R (R Z5218 u91 91) u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2446,Z6442,Z2446,Z2446⟩,⟨Z3425,(R Z7168 u110 110),Z3425,Z3425⟩⟩,⟨⟨Z745,Z4618,(R (R Z7845 u64 64) u110 110),Z745⟩,⟨(R Z1734 u42 42),Z5407,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u124 Z2707 124),Z6762,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3647,(R (R Z7264 u31 31) u64 64),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7276,(R u1 Z8 1)⟩,⟨Z751,(R Z4636 u120 120),Z751,Z751⟩,⟨Z1744,(R Z5420 u91 91),Z1744,Z1744⟩,⟨(R u53 Z2724 53),Z6779,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z175,Z3879,Z7426,Z175⟩,⟨(R u4 Z986 4),(R (R Z4962 u91 91) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u40 Z1939 40),(R Z5573 u120 120),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u57 Z2921 57),(R Z6913 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4175 u86 86) u120 120),(R (R Z7530 u30 30) u64 64),(R Z384 u104 104)⟩,⟨Z1181,(R (R (R Z5098 u86 86) u91 91) u120 120),Z1181,Z1181⟩,⟨Z2199,Z5966,Z2199,Z2199⟩,⟨(R Z3206 u122 122),(R Z7049 u110 110),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z612,Z4374,(R (R Z7701 u31 31) u110 110),Z612⟩,⟨(R u32 Z1399 32),Z5227,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2451 u112 112),(R Z6482 u47 47),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3446,Z7174,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7304 u47 47),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z4704,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,(R Z5458 u91 91),Z1802,Z1802⟩,⟨(R u117 Z2744 117),Z6818,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4063 u91 91),(R Z7448 u30 30),(R u65 Z219 65)⟩,⟨(R u53 Z1027 53),Z5001,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2020,Z5672,Z2020,Z2020⟩,⟨(R u57 Z2951 57),(R Z6942 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z440,Z4222,(R Z7595 u30 30),Z440⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5133 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2234,Z6094,Z2234,Z2234⟩,⟨Z3257,Z7077,Z3257,Z3257⟩⟩,⟨⟨Z637,Z4414,(R (R (R Z7737 u30 30) u31 31) u110 110),Z637⟩,⟨Z1476,(R Z5281 u120 120),Z1476,Z1476⟩,⟨Z2571,(R Z6594 u31 31),Z2571,Z2571⟩,⟨Z3527,(R Z7199 u47 47),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,(R (R Z7358 u30 30) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z892,(R Z4913 u86 86),Z892,Z892⟩,⟨(R u4 Z1834 4),(R Z5497 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),(R (R Z6852 u31 31) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z303,Z4114,(R Z7471 u47 47),Z303⟩,⟨Z1088,Z5049,Z1088,Z1088⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5721 u120 120),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u124 Z3083 124),Z6977,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z514,Z4267,(R (R Z7643 u30 30) u31 31),Z514⟩,⟨Z1288,(R Z5167 u86 86),Z1288,Z1288⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6288,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3341,Z7110,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z699 78),(R Z4498 u120 120),(R (R Z7766 u30 30) u47 47),(R u78 Z699 78)⟩,⟨(R u78 Z1545 78),Z5328,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2613,(R Z6702 u47 47),Z2613,Z2613⟩,⟨Z3575,(R Z7224 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,(R Z7402 u31 31),(R u4 Z158 4)⟩,⟨Z944,Z4938,Z944,Z944⟩,⟨(R u117 Z1900 117),Z5536,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2822 53),Z6887,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,(R Z4143 u86 86),(R Z7502 u30 30),Z334⟩,⟨Z1156,(R Z5074 u86 86),Z1156,Z1156⟩,⟨(R u121 Z2121 121),(R Z5807 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7008 u31 31) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4328 u91 91),(R Z7666 u64 64),(R u4 Z561 4)⟩,⟨Z1326,Z5197,Z1326,Z1326⟩,⟨(R u48 Z2351 48),Z6350,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3386,(R Z7140 u31 31),Z3386,Z3386⟩⟩,⟨⟨Z734,(R Z4538 u120 120),(R (R Z7814 u64 64) u110 110),Z734⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5365,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2666,Z6746,Z2666,Z2666⟩,⟨Z3616,Z7246,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7286 u64 64),(R u1 Z14 1)⟩,⟨Z755,Z4676,Z755,Z755⟩,⟨(R u106 Z1755 106),(R Z5426 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2729 53),Z6785,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3883,Z7432,(R u1 Z182 1)⟩,⟨(R u68 Z999 68),Z4968,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,Z5579,Z1969,Z1969⟩,⟨(R u57 Z2928 57),Z6920,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4186 u86 86),(R Z7560 u64 64),(R u1 Z398 1)⟩,⟨(R u32 Z1191 32),(R Z5104 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2215 u47 47),(R Z6014 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7056,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z619,Z4390,Z7710,Z619⟩,⟨(R Z1418 u60 60),Z5233,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6492 u64 64),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3467,Z7181,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z7330,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4716 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R Z5463 u91 91),Z1813,Z1813⟩,⟨(R u117 Z2749 117),Z6822,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4076,(R (R Z7452 u30 30) u64 64),(R Z250 u14 14)⟩,⟨(R u53 Z1036 53),Z5010,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2025 u104 104),Z5679,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u57 Z3010 57),Z6947,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4236,Z7616,(R (R Z465 u14 14) u42 42)⟩,⟨(R u57 Z1244 57),(R Z5139 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨Z3261,(R Z7081 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z645,Z4469,(R (R Z7744 u30 30) u110 110),Z645⟩,⟨Z1484,Z5301,Z1484,Z1484⟩,⟨Z2582,(R Z6626 u64 64),Z2582,Z2582⟩,⟨Z3534,Z7204,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3792,(R Z7368 u31 31),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z913 u86 86),(R Z4919 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),(R (R Z5504 u91 91) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),(R Z6862 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z315,(R Z4124 u86 86),(R Z7480 u47 47),Z315⟩,⟨(R Z1100 u30 30),(R Z5057 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5739 u120 120),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u124 Z3087 124),(R Z6981 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z532,Z4290,(R (R Z7648 u30 30) u110 110),Z532⟩,⟨Z1308,(R Z5178 u86 86),Z1308,Z1308⟩,⟨(R Z2319 u47 47),Z6302,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3355,(R Z7115 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4509,(R Z7777 u31 31),(R (R u78 Z703 78) u110 110)⟩,⟨Z1595,Z5334,Z1595,Z1595⟩,⟨Z2634,Z6716,Z2634,Z2634⟩,⟨Z3581,(R Z7228 u30 30),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,Z7409,(R u68 Z163 68)⟩,⟨(R Z964 u91 91),Z4944,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1909 117),Z5541,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2846 117),(R Z6892 u31 31),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z4154 u86 86),(R Z7509 u47 47),(R u40 (R u4 Z341 4) 40)⟩,⟨Z1161,(R Z5080 u86 86),Z1161,Z1161⟩,⟨(R u121 Z2128 121),Z5827,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7027 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4340 u91 91),(R Z7679 u47 47),(R u68 Z574 68)⟩,⟨(R Z1337 u122 122),Z5206,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2439,Z6382,Z2439,Z2439⟩,⟨Z3413,Z7150,Z3413,Z3413⟩⟩,⟨⟨Z738,Z4552,(R Z7826 u64 64),Z738⟩,⟨(R u65 Z1689 65),(R Z5386 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2690 u60 60),Z6750,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3632,(R (R Z7253 u30 30) u110 110),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R (R Z7291 u47 47) u64 64),(R u1 Z18 1)⟩,⟨(R u32 Z766 32),Z4687,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1779,(R Z5443 u91 91),Z1779,Z1779⟩,⟨(R u53 Z2736 53),Z6791,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3914 u91 91),Z7436,(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),Z4977,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1975 u110 110),Z5586,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2938 121),Z6932,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4194 u91 91),Z7567,(R u65 Z421 65)⟩,⟨(R u32 Z1200 32),(R Z5110 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2222,Z6034,Z2222,Z2222⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7067 u64 64),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u78 Z627 78),Z4401,(R (R Z7727 u47 47) u110 110),(R u78 Z627 78)⟩,⟨Z1447,Z5250,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,Z7189,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7334 u31 31),Z35⟩,⟨Z864,Z4732,Z864,Z864⟩,⟨Z1817,(R (R Z5477 u91 91) u120 120),Z1817,Z1817⟩,⟨(R u53 Z2754 53),Z6827,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4090,(R (R Z7457 u31 31) u110 110),(R u78 Z263 78)⟩,⟨(R u53 Z1043 53),Z5030,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2029,Z5686,Z2029,Z2029⟩,⟨(R u57 Z3014 57),Z6959,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4248,(R (R Z7631 u47 47) u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u57 Z1253 57),(R Z5146 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,Z6162,Z2242,Z2242⟩,⟨Z3317,(R Z7091 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z681 78),Z4477,(R (R Z7753 u30 30) u64 64),(R u78 Z681 78)⟩,⟨Z1495,(R Z5313 u91 91),Z1495,Z1495⟩,⟨Z2599,(R Z6650 u64 64),Z2599,Z2599⟩,⟨Z3550,(R Z7212 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,Z7390,(R u68 (R u65 Z117 65) 68)⟩,⟨Z917,Z4923,Z917,Z917⟩,⟨(R u68 Z1860 68),Z5524,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),(R (R Z6878 u47 47) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z322,(R (R Z4130 u86 86) u91 91),(R Z7484 u110 110),Z322⟩,⟨Z1130,(R Z5062 u86 86),Z1130,Z1130⟩,⟨(R u57 Z2097 57),Z5746,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 Z3097 124),Z6990,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4298 u120 120),(R Z7652 u31 31),(R Z544 u91 91)⟩,⟨(R Z1314 u30 30),(R (R Z5183 u86 86) u120 120),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2334,Z6318,Z2334,Z2334⟩,⟨Z3373,(R Z7124 u110 110),Z3373,Z3373⟩⟩,⟨⟨Z707,Z4520,(R (R Z7788 u31 31) u47 47),Z707⟩,⟨(R (R Z1602 u91 91) u96 96),Z5339,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2647,(R Z6722 u31 31),Z2647,Z2647⟩,⟨Z3591,(R Z7234 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3866,(R Z7413 u30 30),(R u68 Z167 68)⟩,⟨(R Z969 u91 91),Z4951,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1917 117),Z5557,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u40 Z2875 40),(R Z6900 u64 64),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R Z4160 u86 86),(R Z7513 u31 31),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1166,(R Z5087 u86 86),Z1166,Z1166⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5837,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3175,(R (R Z7033 u64 64) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u68 Z583 68),(R Z4348 u91 91),(R (R Z7684 u64 64) u110 110),(R u68 Z583 68)⟩,⟨Z1349,(R Z5214 u91 91),Z1349,Z1349⟩,⟨Z2443,Z6402,Z2443,Z2443⟩,⟨Z3420,Z7165,Z3420,Z3420⟩⟩,⟨⟨Z742,(R Z4606 u120 120),(R Z7832 u64 64),Z742⟩,⟨(R u65 Z1700 65),Z5396,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2700 124),Z6756,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3641,(R (R Z7261 u31 31) u110 110),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R Z7297 u30 30),(R u65 Z23 65)⟩,⟨(R u78 Z785 78),(R Z4694 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1790,(R (R Z5450 u91 91) u120 120),Z1790,Z1790⟩,⟨(R u117 Z2740 117),Z6798,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4058,Z7442,(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),Z4994,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u40 Z1984 40),Z5658,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u121 Z2942 121),(R Z6936 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4206,(R Z7584 u110 110),(R u65 Z428 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5127 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2226,Z6074,Z2226,Z2226⟩,⟨Z3246,Z7071,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z632 78),(R Z4405 u120 120),(R (R Z7731 u47 47) u64 64),(R u78 Z632 78)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5259,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6554 u30 30) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R Z7193 u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R Z7342 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z882,(R Z4907 u86 86),Z882,Z882⟩,⟨(R u4 Z1827 4),(R (R Z5484 u91 91) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),Z6837,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z291,(R Z4105 u120 120),Z7461,Z291⟩,⟨(R u117 Z1067 117),(R Z5043 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5698 u120 120),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6972 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z493,(R Z4256 u91 91),(R Z7639 u110 110),Z493⟩,⟨(R u121 Z1271 121),(R (R Z5161 u86 86) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6221 u47 47),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3331,Z7105,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z689 78),Z4482,(R (R Z7762 u30 30) u64 64),(R u78 Z689 78)⟩,⟨Z1499,(R Z5322 u91 91),Z1499,Z1499⟩,⟨(R Z2608 u122 122),(R (R Z6692 u47 47) u110 110),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3566,Z7216,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,Z7398,(R u4 Z154 4)⟩,⟨Z935,Z4931,Z935,Z935⟩,⟨(R u53 Z1879 53),Z5530,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),(R Z6883 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z329,(R Z4135 u86 86),(R Z7488 u64 64),Z329⟩,⟨Z1152,(R (R Z5069 u86 86) u120 120),Z1152,Z1152⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5790,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z6999 u30 30),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4310,(R Z7658 u31 31),(R u4 Z554 4)⟩,⟨Z1319,(R Z5192 u86 86),Z1319,Z1319⟩,⟨(R Z2345 u110 110),(R Z6338 u47 47),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3380,(R (R Z7133 u30 30) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z4524,(R (R (R Z7795 u31 31) u47 47) u64 64),(R (R Z729 u31 31) u47 47)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5357,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2660,Z6734,Z2660,Z2660⟩,⟨Z3596,(R Z7238 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3875,(R Z7422 u64 64),(R u68 Z171 68)⟩,⟨(R u4 Z978 4),(R Z4957 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,(R Z5562 u120 120),Z1931,Z1931⟩,⟨(R u57 Z2916 57),Z6906,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4168 u86 86),(R (R Z7522 u30 30) u31 31),(R u68 Z366 68)⟩,⟨Z1177,(R (R Z5093 u86 86) u91 91),Z1177,Z1177⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5864 u120 120),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7038,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4356 u91 91) u120 120),(R (R Z7693 u30 30) u110 110),(R u68 Z590 68)⟩,⟨(R Z1367 u31 31),(R Z5220 u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2447,(R Z6453 u30 30),Z2447,Z2447⟩,⟨Z3427,(R (R Z7169 u64 64) u110 110),Z3427,Z3427⟩⟩,⟨⟨Z746,Z4626,(R (R Z7847 u47 47) u64 64),Z746⟩,⟨(R Z1736 u42 42),(R Z5408 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2715 u120 120),(R Z6763 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3649,(R Z7268 u110 110),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3686,(R Z7277 u64 64),(R u1 Z11 1)⟩,⟨Z752,Z4642,Z752,Z752⟩,⟨(R u106 Z1746 106),(R Z5422 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2725 53),Z6780,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3880,Z7429,(R u1 Z176 1)⟩,⟨(R u4 Z987 4),(R Z4964 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,Z5575,Z1942,Z1942⟩,⟨(R u57 Z2922 57),Z6915,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z387,(R (R Z4176 u86 86) u120 120),(R (R Z7535 u31 31) u110 110),Z387⟩,⟨Z1182,(R (R Z5100 u86 86) u91 91),Z1182,Z1182⟩,⟨(R Z2210 u47 47),Z5970,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3207 u110 110) u122 122),Z7051,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z613,Z4376,(R Z7703 u31 31),Z613⟩,⟨(R u32 Z1400 32),Z5229,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2452 u112 112),Z6486,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3460,Z7176,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R Z7306 u64 64),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4713 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z5459 u91 91),Z1803,Z1803⟩,⟨(R u117 Z2745 117),(R Z6819 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,Z4066,(R (R Z7449 u30 30) u110 110),Z225⟩,⟨(R u53 Z1030 53),Z5003,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2021,Z5674,Z2021,Z2021⟩,⟨(R u57 Z2953 57),(R Z6943 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4230,(R (R Z7596 u30 30) u64 64),(R Z461 u14 14)⟩,⟨Z1235,(R (R Z5134 u86 86) u120 120),Z1235,Z1235⟩,⟨Z2235,(R Z6098 u64 64),Z2235,Z2235⟩,⟨Z3258,(R Z7078 u110 110),Z3258,Z3258⟩⟩,⟨⟨Z639,Z4416,(R (R (R Z7738 u30 30) u31 31) u47 47),Z639⟩,⟨Z1478,(R Z5288 u120 120),Z1478,Z1478⟩,⟨Z2575,(R Z6596 u31 31),Z2575,Z2575⟩,⟨Z3528,Z7200,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3787,(R (R Z7361 u30 30) u64 64),Z88⟩,⟨Z899,(R Z4915 u86 86),Z899,Z899⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5498 u91 91),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u53 Z2763 53),(R Z6854 u31 31),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z304,Z4116,Z7472,Z304⟩,⟨(R Z1097 u30 30),(R Z5052 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5726,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u124 Z3084 124),(R Z6978 u110 110),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z515,Z4268,(R Z7644 u30 30),Z515⟩,⟨Z1296,(R (R Z5168 u86 86) u120 120),Z1296,Z1296⟩,⟨Z2295,(R Z6292 u64 64),Z2295,Z2295⟩,⟨Z3351,Z7111,Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4500 u120 120),(R (R (R Z7767 u30 30) u47 47) u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5329,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2623,(R Z6710 u64 64),Z2623,Z2623⟩,⟨Z3577,Z7225,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3832,Z7403,(R u68 Z160 68)⟩,⟨Z947,Z4940,Z947,Z947⟩,⟨(R u117 Z1903 117),Z5537,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2843 117),Z6888,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4144 u86 86),(R Z7503 u31 31),(R u4 Z335 4)⟩,⟨Z1157,(R Z5076 u86 86),Z1157,Z1157⟩,⟨(R u121 Z2123 121),(R Z5812 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7012 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4334 u91 91),Z7671,(R u4 Z563 4)⟩,⟨Z1328,Z5200,Z1328,Z1328⟩,⟨Z2356,Z6354,Z2356,Z2356⟩,⟨Z3388,(R (R Z7141 u31 31) u110 110),Z3388,Z3388⟩⟩,⟨⟨Z735,(R Z4540 u120 120),(R (R Z7816 u47 47) u64 64),Z735⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5369 u120 120),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2667,(R Z6747 u64 64),Z2667,Z2667⟩,⟨Z3617,(R Z7247 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R (R Z7287 u47 47) u110 110),(R u1 Z15 1)⟩,⟨Z756,(R Z4678 u120 120),Z756,Z756⟩,⟨Z1761,(R (R Z5427 u91 91) u120 120),Z1761,Z1761⟩,⟨(R u53 Z2731 53),Z6788,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,(R Z7433 u64 64),(R u1 Z186 1)⟩,⟨(R u68 Z1002 68),Z4973,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5580,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2929 57),Z6921,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4188 u86 86),(R Z7562 u110 110),(R u1 Z404 1)⟩,⟨(R u32 Z1193 32),(R Z5106 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2216,(R Z6018 u47 47),Z2216,Z2216⟩,⟨(R (R Z3233 u31 31) u64 64),Z7057,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z4392,(R Z7715 u47 47),(R Z620 u14 14)⟩,⟨(R u124 Z1435 124),Z5234,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6494 u30 30),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3488,Z7186,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7331 u64 64),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4718 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z5473 u91 91),Z1814,Z1814⟩,⟨(R u117 Z2751 117),Z6824,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z251,Z4080,(R Z7453 u31 31),Z251⟩,⟨(R u53 Z1038 53),Z5011,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2026 u104 104),Z5681,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z3011 57),Z6948,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4238 u120 120),Z7625,(R (R Z466 u14 14) u42 42)⟩,⟨(R u57 Z1248 57),(R Z5140 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R Z6130 u30 30),Z2239,Z2239⟩,⟨Z3263,Z7083,Z3263,Z3263⟩⟩,⟨⟨Z651,Z4470,(R Z7746 u30 30),Z651⟩,⟨Z1485,(R Z5303 u120 120),Z1485,Z1485⟩,⟨Z2583,(R Z6638 u110 110),Z2583,Z2583⟩,⟨Z3536,(R Z7205 u30 30),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3797,(R (R Z7369 u31 31) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z914,(R Z4920 u86 86),Z914,Z914⟩,⟨(R u68 Z1853 68),(R (R Z5505 u91 91) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6868 u64 64),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z316,(R Z4125 u86 86),Z7481,Z316⟩,⟨(R Z1101 u30 30),(R (R Z5058 u86 86) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 Z2053 40),Z5741,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u124 Z3088 124),(R Z6983 u31 31),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4292,(R (R Z7649 u30 30) u47 47),(R Z540 u91 91)⟩,⟨(R Z1310 u30 30),(R (R Z5179 u86 86) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2320,Z6306,Z2320,Z2320⟩,⟨Z3357,Z7116,Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4510,(R (R Z7778 u31 31) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1599,Z5335,Z1599,Z1599⟩,⟨Z2635,Z6718,Z2635,Z2635⟩,⟨Z3585,(R Z7229 u31 31),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3841,(R Z7410 u64 64),(R u68 Z164 68)⟩,⟨Z966,Z4946,Z966,Z966⟩,⟨(R u117 Z1911 117),Z5553,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2847 117),Z6893,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4156 u86 86),Z7510,(R u4 Z345 4)⟩,⟨Z1162,(R Z5082 u86 86),Z1162,Z1162⟩,⟨(R u106 Z2164 106),(R Z5828 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7028 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4345 u91 91),(R Z7681 u64 64),(R u68 Z577 68)⟩,⟨(R Z1338 u122 122),(R Z5208 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2440,(R Z6386 u110 110),Z2440,Z2440⟩,⟨Z3415,Z7156,Z3415,Z3415⟩⟩,⟨⟨Z739,Z4590,(R (R Z7827 u47 47) u110 110),Z739⟩,⟨(R u65 Z1692 65),Z5389,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2691 u60 60),Z6752,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3633,(R (R Z7254 u30 30) u47 47),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R Z7292 u64 64),(R u65 Z20 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4688,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1782,(R Z5445 u91 91),Z1782,Z1782⟩,⟨(R u117 Z2737 117),(R Z6792 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3930,Z7439,(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),Z4978,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5654,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2939 121),Z6933,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4196 u91 91),(R Z7568 u30 30),(R u65 Z422 65)⟩,⟨(R u32 Z1202 32),(R (R Z5111 u86 86) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2223,Z6042,Z2223,Z2223⟩,⟨Z3243,Z7068,Z3243,Z3243⟩⟩,⟨⟨(R u78 Z628 78),Z4402,(R Z7728 u110 110),(R u78 Z628 78)⟩,⟨Z1464,(R Z5254 u120 120),Z1464,Z1464⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6532 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,Z7190,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,Z7335,(R u4 (R u1 Z36 1) 4)⟩,⟨Z873,(R Z4904 u86 86),Z873,Z873⟩,⟨Z1818,(R Z5480 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2755 53),(R Z6828 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4092,(R (R Z7458 u31 31) u47 47),(R u78 Z269 78)⟩,⟨(R u117 Z1062 117),(R Z5032 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5694 u120 120),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u57 Z3015 57),(R Z6962 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4250,(R Z7633 u30 30),(R u106 Z476 106)⟩,⟨(R u57 Z1254 57),(R Z5147 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2247 48),Z6164,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3319,Z7093,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z683 78),Z4478,(R (R Z7759 u30 30) u110 110),(R u78 Z683 78)⟩,⟨Z1496,(R Z5315 u91 91),Z1496,Z1496⟩,⟨Z2602,(R Z6674 u110 110),Z2602,Z2602⟩,⟨Z3551,Z7213,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R (R Z7394 u64 64) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z922,Z4925,Z922,Z922⟩,⟨(R u68 Z1864 68),Z5526,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2809 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z323,(R (R Z4132 u86 86) u91 91),(R (R Z7485 u64 64) u110 110),Z323⟩,⟨Z1135,(R Z5064 u86 86),Z1135,Z1135⟩,⟨(R u57 Z2099 57),(R Z5748 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u124 Z3098 124),(R Z6991 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4299 u120 120),(R Z7655 u31 31),(R Z545 u91 91)⟩,⟨Z1315,(R Z5186 u86 86),Z1315,Z1315⟩,⟨Z2336,Z6322,Z2336,Z2336⟩,⟨Z3375,Z7126,Z3375,Z3375⟩⟩,⟨⟨Z710,Z4521,(R (R Z7790 u31 31) u64 64),Z710⟩,⟨(R Z1603 u96 96),Z5352,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2648,(R Z6730 u64 64),Z2648,Z2648⟩,⟨Z3593,(R Z7235 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3868,(R Z7414 u31 31),(R u68 Z168 68)⟩,⟨Z970,(R Z4952 u91 91),Z970,Z970⟩,⟨Z1924,Z5558,Z1924,Z1924⟩,⟨(R u40 Z2878 40),Z6902,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R Z4165 u86 86),(R Z7518 u110 110),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1167,(R (R Z5088 u86 86) u91 91),Z1167,Z1167⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5856,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3179 u64 64),(R (R Z7035 u47 47) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4353 u91 91) u120 120),(R (R Z7686 u47 47) u64 64),(R u68 Z586 68)⟩,⟨(R Z1362 u31 31),(R Z5216 u91 91),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2444,Z6422,Z2444,Z2444⟩,⟨Z3422,(R Z7166 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z743,(R Z4608 u120 120),(R (R Z7843 u47 47) u110 110),Z743⟩,⟨Z1706,(R Z5404 u120 120),Z1706,Z1706⟩,⟨(R u124 Z2701 124),(R Z6760 u110 110),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3642,(R (R Z7262 u31 31) u47 47),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R Z7298 u31 31),(R u65 Z24 65)⟩,⟨(R u78 Z786 78),(R Z4695 u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1796,(R Z5452 u91 91),Z1796,Z1796⟩,⟨(R u117 Z2741 117),Z6804,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4060,(R Z7443 u64 64),(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),Z4996,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2003 u47 47),(R Z5659 u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2943 121),(R Z6937 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4208,Z7586,(R u65 Z430 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5129 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2228,Z6075,Z2228,Z2228⟩,⟨Z3247,(R Z7072 u30 30),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z633 78),(R Z4406 u120 120),(R Z7732 u64 64),(R u78 Z633 78)⟩,⟨(R Z1472 u30 30),Z5260,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6558 u30 30) u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,Z7194,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,(R Z7349 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z885,(R Z4909 u86 86),Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z5486 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),(R Z6838 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z296,(R Z4106 u120 120),(R Z7464 u110 110),Z296⟩,⟨(R u117 Z1069 117),Z5045,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5703 u120 120),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u121 Z3036 121),(R Z6973 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z500,Z4258,(R Z7640 u47 47),Z500⟩,⟨(R u121 Z1279 121),(R Z5163 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2276 124),Z6234,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3333,Z7107,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z690 78),Z4484,(R (R (R Z7763 u30 30) u47 47) u110 110),(R u78 Z690 78)⟩,⟨(R u78 Z1532 78),(R (R Z5323 u91 91) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2609,(R Z6694 u110 110),Z2609,Z2609⟩,⟨Z3568,Z7219,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3827,Z7399,(R u4 Z155 4)⟩,⟨Z938,(R Z4933 u120 120),Z938,Z938⟩,⟨(R u53 Z1885 53),Z5531,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2819 53),Z6884,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z330,(R Z4136 u86 86),(R Z7491 u30 30),Z330⟩,⟨(R Z1153 u31 31),(R Z5071 u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5792 u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R (R Z7000 u30 30) u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4314 u91 91),(R (R Z7659 u31 31) u64 64),(R u4 Z555 4)⟩,⟨Z1320,(R Z5193 u91 91),Z1320,Z1320⟩,⟨(R Z2346 u110 110),Z6342,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3382,(R (R Z7134 u30 30) u47 47),Z3382,Z3382⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),Z4530,(R (R Z7796 u31 31) u64 64),(R (R Z730 u31 31) u47 47)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5358,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2661,Z6736,Z2661,Z2661⟩,⟨Z3613,(R Z7239 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3876,Z7423,(R u68 Z172 68)⟩,⟨(R u4 Z980 4),(R Z4958 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1933,Z5564,Z1933,Z1933⟩,⟨(R u57 Z2917 57),(R Z6908 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4172 u86 86),(R (R Z7527 u30 30) u110 110),(R u68 Z371 68)⟩,⟨Z1178,(R (R Z5094 u86 86) u91 91),Z1178,Z1178⟩,⟨Z2189,(R Z5865 u120 120),Z2189,Z2189⟩,⟨(R Z3183 u30 30),Z7041,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4362 u91 91),(R Z7695 u30 30),(R u68 Z592 68)⟩,⟨Z1394,Z5223,Z1394,Z1394⟩,⟨(R Z2448 u112 112),(R Z6454 u30 30),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3428,(R Z7170 u47 47),Z3428,Z3428⟩⟩,⟨⟨Z747,Z4628,(R (R (R Z7850 u47 47) u64 64) u110 110),Z747⟩,⟨(R Z1738 u42 42),(R Z5413 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2721 53),Z6766,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3651,Z7270,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37947 ok37947)
