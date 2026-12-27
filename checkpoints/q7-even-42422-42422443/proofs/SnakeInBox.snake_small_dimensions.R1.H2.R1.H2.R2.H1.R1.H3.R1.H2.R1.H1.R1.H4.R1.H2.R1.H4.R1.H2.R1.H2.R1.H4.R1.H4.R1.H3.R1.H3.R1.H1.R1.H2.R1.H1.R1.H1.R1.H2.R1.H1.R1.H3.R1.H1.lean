import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s15513 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 124809469181978) (lf 155659) (lf 155659)) (node (lf 1126003273486450858) (lf 14765490236) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 107598678076771388835266596) (lf 3457359)) (node (node (lf 10805715085) (lf 999880490532110348) (lf 10805715085) (lf 10805715085)) (lf 14027399367) (lf 1941613) (lf 139649654702126)) (node (node (lf 10805797015) (lf 84672327663636) (lf 10805797015) (lf 10805797015)) (lf 62127843434573) (lf 2056437) (lf 139653278580836)) (node (node (lf 15637881001) (lf 101165807632416) (lf 15637881001) (lf 15637881001)) (lf 6510288983) (lf 1139548160517701820) (lf 8486466157483194499150))) (node (node (node (lf 1253521) (lf 1022435873675477028) (lf 1253521) (lf 1253521)) (node (lf 12685025441) (lf 14899937368) (lf 12685025441) (lf 12685025441)) (lf 57731273498665) (lf 3318163)) (node (node (lf 204821) (lf 96766418878476) (lf 204821) (lf 204821)) (lf 13758980291) (lf 1957999) (lf 7896134300734210031662)) (node (node (lf 6509830169) (lf 120956211675156) (lf 6509830169) (lf 6509830169)) (lf 132505178595473) (lf 991349) (lf 113263388508236)) (node (node (lf 11068532865974057386020) (lf 91270471270436) (lf 11068532865974057386020) (lf 11068532865974057386020)) (lf 1117012018962432152) (lf 3260681) (lf 1022395190134030348))) (node (node (node (lf 13624369291) (lf 15235252284) (lf 13624369291) (lf 13624369291)) (lf 125907840311491) (lf 136905372803241) (lf 3285391)) (node (node (lf 2214797333) (lf 127552744914956) (lf 2214797333) (lf 2214797333)) (lf 114912724033677) (lf 16040911023) (lf 2080894)) (node (node (lf 125355601207458) (lf 96767089967126) (lf 125355601207458) (lf 125355601207458)) (lf 186922882859028) (lf 16712130791) (lf 136354475212896)) (node (node (lf 1071953480082833550) (lf 990895283255083046) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 15101321431) (lf 3277089) (lf 1022405085873045518))) (node (node (node (lf 13892968591) (lf 124809335472216) (lf 13892968591) (lf 13892968591)) (lf 127008023109831) (lf 13355938164704931299370) (lf 3473789)) (node (node (lf 1269787) (lf 120955809021966) (lf 1269787) (lf 1269787)) (lf 12322920481182758551622) (lf 132507191877809) (lf 123159127523406)) (node (node (lf 7046766631) (lf 101165404979226) (lf 7046766631) (lf 7046766631)) (lf 119311441649815) (lf 9187586568371679461560) (lf 8265069188806141919290)) (node (node (lf 102266595197074) (lf 114361021104176) (lf 102266595197074) (lf 102266595197074)) (lf 123709890961617) (lf 3391803) (lf 1022431474555158548)))) (node (node (node (node (lf 1161964990027153418) (lf 1022413883174158368) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1126002723126591642) (lf 1818686) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9003074083391570215076) (lf 3342673)) (node (node (lf 14027202705) (lf 82472767504396) (lf 14027202705) (lf 14027202705)) (lf 14564270277) (lf 8389501029) (lf 131953073193006)) (node (node (lf 14966595735) (lf 999887088138846228) (lf 14966595735) (lf 14966595735)) (lf 62128917192781) (lf 2056439) (lf 139653412798566)) (node (node (lf 483371) (lf 10737926176) (lf 483371) (lf 483371)) (lf 66526963769417) (lf 1720444884563640382) (lf 9371909873022863589454))) (node (node (node (lf 1646745) (lf 1022435873809694758) (lf 1646745) (lf 1646745)) (lf 12617908384) (lf 66528037642341) (lf 3514795)) (node (node (lf 1245333) (lf 999902480764993548) (lf 1245333) (lf 1245333)) (lf 1679437) (lf 7584210991) (lf 9371873826633658515502)) (node (node (lf 15100813465) (lf 990906277163565076) (lf 15100813465) (lf 15100813465)) (lf 123709085556881) (lf 16980582645) (lf 117661569302606)) (node (node (lf 34637904994343) (lf 8560118002699601379364) (lf 34637904994343) (lf 34637904994343)) (lf 2834458) (lf 3244303) (lf 1022405085738827788))) (node (node (node (lf 630797) (lf 15235317828) (lf 630797) (lf 630797)) (lf 125358017388738) (lf 9150634525732254580904) (lf 3359091)) (node (node (lf 5972959257) (lf 990876589946519566) (lf 5972959257) (lf 5972959257)) (lf 130306960629957) (lf 9372026984762097385646) (lf 131953878499386)) (node (node (lf 1324083581899038754) (lf 10066837526) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 48934106488855) (lf 16577781975) (lf 136354877866086)) (node (node (lf 11216124826914795094032) (lf 114360350015526) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 17114587351) (lf 3260711) (lf 1022425976594284558))) (node (node (node (lf 2214731791) (lf 1859804) (lf 2214731791) (lf 2214731791)) (lf 1035945575865442498) (lf 1941707) (lf 3408255)) (node (node (lf 12550627467) (lf 107761669537806) (lf 12550627467) (lf 12550627467)) (lf 114912858267791) (lf 1085498367919587504) (lf 138552290541646)) (node (node (lf 3825606697) (lf 10335272986) (lf 3825606697) (lf 3825606697)) (lf 118211661586583) (lf 2089211) (lf 9150548933142830039098)) (node (node (lf 1405189058262794264) (lf 990895284463042616) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1013431976714764448) (lf 3522875) (lf 15234924564)))) (node (node (node (node (lf 1335443) (lf 1022435873407041568) (lf 1335443) (lf 1335443)) (node (lf 8389107771) (lf 990910678565584966) (lf 8389107771) (lf 8389107771)) (lf 128108608413863) (lf 3227993)) (node (node (lf 10134659219) (lf 7674566187574735667212) (lf 10134659219) (lf 10134659219)) (lf 15638143177) (lf 1024109) (lf 7600896323561772761134)) (node (node (lf 14966546575) (lf 96766955749396) (lf 14966546575) (lf 14966546575)) (lf 101553901350691461164236816) (lf 2056419) (lf 138555109113976)) (node (node (lf 12550791339) (lf 990906277968871456) (lf 12550791339) (lf 12550791339)) (lf 123709622509721) (lf 1148555360443678942) (lf 9150621001731984375886))) (node (node (node (lf 1006739467) (lf 1022431476434206768) (lf 1006739467) (lf 1006739467)) (lf 14161584323) (lf 108807751488355205487591464) (lf 3359079)) (node (node (lf 118207768879251) (lf 107761535320076) (lf 118207768879251) (lf 118207768879251)) (lf 12249124496039062568972) (lf 8523735087) (lf 1671244)) (node (node (lf 2617548835) (lf 14765162516) (lf 2617548835) (lf 2617548835)) (lf 8265082710607389065360) (lf 2023543) (lf 138552290541646)) (node (node (lf 34637770711055) (lf 14765293604) (lf 34637770711055) (lf 34637770711055)) (lf 139103322218701) (lf 3162391) (lf 1022431474018287628))) (node (node (node (lf 13691388045) (lf 15235334214) (lf 13691388045) (lf 13691388045)) (lf 12027664488512367419458) (lf 893027) (lf 3424633)) (node (node (lf 14563877015) (lf 990883187016384526) (lf 14563877015) (lf 14563877015)) (lf 8707854109071898132676) (lf 62129454063665) (lf 113263388508236)) (node (node (lf 1035923583082487970) (lf 14899396630) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1540295949585793046) (lf 13872496543863466033208) (lf 139654083887216)) (node (node (lf 16174686377) (lf 8560118009296671146032) (lf 16174686377) (lf 16174686377)) (lf 53332287299617) (lf 3457327) (lf 15234875406))) (node (node (node (lf 3288473613) (lf 15571116136) (lf 3288473613) (lf 3288473613)) (lf 5973286983) (lf 1958091) (lf 1425454)) (node (node (lf 4093911067) (lf 14765113358) (lf 4093911067) (lf 4093911067)) (lf 131405532684431) (lf 974965) (lf 138552827412566)) (node (node (lf 11879653543) (lf 14765211674) (lf 11879653543) (lf 11879653543)) (lf 135804116066455) (lf 208915598835772) (lf 8412643151291691417676)) (node (node (lf 1531963) (lf 118759604551736) (lf 1531963) (lf 1531963)) (lf 843875) (lf 3195205) (lf 124809334931478)))) (node (node (node (node (lf 204817) (lf 16845635616) (lf 204817) (lf 204817)) (node (lf 69823216705583) (lf 14765654096) (lf 69823216705583) (lf 69823216705583)) (lf 9076870067985174806694) (lf 3440987)) (node (node (lf 10403111059) (lf 6936714439023520940044) (lf 10403111059) (lf 10403111059)) (lf 647243) (lf 16175177933) (lf 9371783754641110941742)) (node (node (lf 122056529363086) (lf 7969840197942238478356) (lf 122056529363086) (lf 122056529363086)) (lf 123709085573321) (lf 9224480056518695862450) (lf 126456320278586)) (node (node (lf 4094042149) (lf 14765260832) (lf 4094042149) (lf 4094042149)) (lf 136904298930329) (lf 3383707) (lf 8486529217773582450784))) (node (node (node (lf 11476770955) (lf 1022435875017654328) (lf 11476770955) (lf 11476770955)) (lf 6778593349) (lf 132506789404841) (lf 3342697)) (node (node (lf 1677910037) (lf 118756651761676) (lf 1677910037) (lf 1677910037)) (lf 121509793849541) (lf 16175194319) (lf 1884262)) (node (node (lf 12013887651) (lf 7969714098252183502870) (lf 12013887651) (lf 12013887651)) (lf 14430134467) (lf 8523800679) (lf 136353804124246)) (node (node (lf 97318524477583) (lf 990888686185218086) (lf 97318524477583) (lf 97318524477583)) (lf 138553499295948) (lf 3293463) (lf 1044959917515800588))) (node (node (node (lf 9961593105863934074890) (lf 124809469624400) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 127008023060679) (lf 909387) (lf 3375485)) (node (node (lf 12416458905) (lf 96766553096206) (lf 12416458905) (lf 12416458905)) (lf 8707854107422429315212) (lf 13577312605488242360368) (lf 131955086458956)) (node (node (lf 1384489) (lf 90170288537626) (lf 1384489) (lf 1384489)) (lf 122610110881991) (lf 136904835801273) (lf 8265060181606887161914)) (node (node (lf 3959840803) (lf 120958090723376) (lf 3959840803) (lf 3959840803)) (lf 123710025212121) (lf 3227961) (lf 1022405086275698708))) (node (node (node (lf 5436219409) (lf 7674485122781442850828) (lf 5436219409) (lf 5436219409)) (lf 5973352521) (lf 2056395) (lf 123156980039726)) (node (node (lf 2214764557) (lf 7969669061156398088212) (lf 2214764557) (lf 2214764557)) (lf 8781650092566125297806) (lf 974899) (lf 126459138850916)) (node (node (lf 12416524453) (lf 7674638256163890004000) (lf 12416524453) (lf 12416524453)) (lf 9076770979996205891734) (lf 139104127525053) (lf 9298122895628379537484)) (node (node (lf 11584825526706189451290) (lf 120958896029756) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1859747) (lf 3342663) (lf 1022418280818081818))))) (node (node (node (node (node (lf 286731) (lf 1044959918455324698) (lf 286731) (lf 286731)) (node (lf 1126003273486450842) (lf 14899707964) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 134705812644037) (lf 3178833)) (node (node (lf 11879456909) (lf 81373255860236) (lf 11879456909) (lf 11879456909)) (lf 14564270279) (lf 8389533805) (lf 113261375242286)) (node (node (lf 10805797007) (lf 6789122476433113088020) (lf 10805797007) (lf 10805797007)) (lf 62127843434569) (lf 2007267) (lf 131956831289446)) (node (node (lf 8560118009301034123428) (lf 990895282852429856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8120901719) (lf 210015244697710) (lf 8855401038958056620110))) (node (node (node (lf 1384593) (lf 1044959919126413348) (lf 1384593) (lf 1384593)) (node (lf 12416589985) (lf 1818844) (lf 12416589985) (lf 12416589985)) (lf 66528037642343) (lf 3375457)) (node (node (lf 10201768082) (lf 990893082486964236) (lf 10201768082) (lf 10201768082)) (lf 13758980235) (lf 7584211047) (lf 8486430111093989425198)) (node (node (lf 6509830161) (lf 9932619796) (lf 6509830161) (lf 6509830161)) (lf 123709085556937) (lf 8389566565) (lf 117661435084876)) (node (node (lf 11068532865974057385996) (lf 6789194542823244169252) (lf 11068532865974057385996) (lf 11068532865974057385996)) (lf 9150593986187843141784) (lf 3293449) (lf 1022398488668962828))) (node (node (node (lf 7453250302387237781643) (lf 16845865020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 112163609419970) (lf 9150666052579048063176) (lf 3408241)) (node (node (lf 3825410069) (lf 990873291411587086) (lf 3825410069) (lf 3825410069)) (lf 130306960662733) (lf 17114718415) (lf 112162668904506)) (node (node (lf 15302172834) (lf 101165136543766) (lf 15302172834) (lf 15302172834)) (lf 186924762071060) (lf 16712130775) (lf 126459138850916)) (node (node (lf 1071952929991475342) (lf 103365233573926) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 15101321423) (lf 3326241) (lf 1022407284896333838))) (node (node (node (lf 927837190414786698) (lf 1044959922616074328) (lf 927837190414786698) (lf 927837190414786698)) (lf 963883583378350274) (lf 1958125) (lf 3506557)) (node (node (lf 221203) (lf 9529966606) (lf 221203) (lf 221203)) (lf 12322920481182758551566) (lf 132507057660081) (lf 125358150811726)) (node (node (lf 3288670245) (lf 990895282449776666) (lf 3288670245) (lf 3288670245)) (lf 135804250415255) (lf 1121531562716496056) (lf 9150512904345811009594)) (node (node (lf 1515577) (lf 122060556075056) (lf 1515577) (lf 1515577)) (lf 123709890961569) (lf 3440955) (lf 1022435872601735188)))) (node (node (node (node (lf 1204363) (lf 1022418281220735008) (lf 1204363) (lf 1204363)) (node (lf 1548349) (lf 14765555780) (lf 1548349) (lf 1548349)) (lf 57731273252903) (lf 3375445)) (node (node (lf 1543675923) (lf 990876589812301836) (lf 1543675923) (lf 1543675923)) (lf 15638012101) (lf 7315693645) (lf 136351119769646)) (node (node (lf 14966595727) (lf 87970862596116) (lf 14966595727) (lf 14966595727)) (lf 101553310987325458780586000) (lf 2023651) (lf 136355548954736)) (node (node (lf 3959808043) (lf 107762877497376) (lf 3959808043) (lf 3959808043)) (lf 103972048137830297584074776) (lf 140204511772910) (lf 8412724217184495861838))) (node (node (node (lf 1646761) (lf 1044959919260631078) (lf 1646761) (lf 1646761)) (lf 12349472928) (lf 62129454227529) (lf 3424613)) (node (node (lf 152833727062034) (lf 103363488743436) (lf 152833727062034) (lf 152833727062034)) (lf 12249124497688531386436) (lf 8523735143) (lf 9298122879135705120814)) (node (node (lf 1319057) (lf 114359142055956) (lf 1319057) (lf 1319057)) (lf 132505178579089) (lf 16712114405) (lf 126457662455886)) (node (node (lf 26941189316623) (lf 103365099356196) (lf 26941189316623) (lf 26941189316623)) (lf 23220273178) (lf 3260687) (lf 1022408384273760268))) (node (node (node (lf 9664831626) (lf 16845930564) (lf 9664831626) (lf 9664831626)) (lf 125358017413317) (lf 9150666052579047833768) (lf 3424627)) (node (node (lf 5973155865) (lf 6493974567954688507918) (lf 5973155865) (lf 5973155865)) (lf 121509793800333) (lf 1974385) (lf 136351925076026)) (node (node (lf 1324114368224616482) (lf 114359276273686) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 1540295949653041222) (lf 2039929) (lf 138553901154406)) (node (node (lf 11879702697) (lf 122060555993126) (lf 11879702697) (lf 11879702697)) (lf 17114587343) (lf 3309863) (lf 1022431474152505358))) (node (node (node (lf 3288473615) (lf 2056412) (lf 3288473615) (lf 3288473615)) (lf 1646665) (lf 1941675) (lf 3441023)) (node (node (lf 102264984453258) (lf 8560181040999756775438) (lf 102264984453258) (lf 102264984453258)) (lf 122609573945487) (lf 1085498367919390896) (lf 139651802185806)) (node (node (lf 7046832169) (lf 114359544709146) (lf 7046832169) (lf 7046832169)) (lf 135804653068487) (lf 2056379) (lf 9371909862027747311674)) (node (node (lf 16711622825) (lf 103366441533496) (lf 16711622825) (lf 16711622825)) (lf 1013431976714698912) (lf 3162431) (lf 16845537300)))) (node (node (node (node (lf 1597587) (lf 124809335013408) (lf 1597587) (lf 1597587)) (node (lf 1024061) (lf 14765572166) (lf 1024061) (lf 1024061)) (lf 9076870068535266394310) (lf 3277145)) (node (node (lf 10403094675) (lf 990879888347234316) (lf 10403094675) (lf 10403094675)) (lf 8560262142083443769540) (lf 893005) (lf 7896044228741662457902)) (node (node (lf 87971266216078) (lf 7969822183543728963604) (lf 87971266216078) (lf 87971266216078)) (lf 114912858317001) (lf 2056371) (lf 139654620758136)) (node (node (lf 12550758563) (lf 114359947362336) (lf 12550758563) (lf 12550758563)) (lf 136903762043081) (lf 3195139) (lf 8486529212276024311894))) (node (node (node (lf 1812062219) (lf 124809335144496) (lf 1812062219) (lf 1812062219)) (lf 13624729795) (lf 132506789404901) (lf 3408231)) (node (node (lf 14429659287) (lf 108861046964236) (lf 14429659287) (lf 14429659287)) (lf 12249124497688531337228) (lf 7449731119) (lf 1687630)) (node (node (lf 11208532131) (lf 14899380244) (lf 11208532131) (lf 11208532131)) (lf 8855378520966094717072) (lf 8523817079) (lf 139651802185806)) (node (node (lf 91277957943850287122169870) (lf 14899511332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 138553499295948) (lf 3211543) (lf 1022435872064864268))) (node (node (node (lf 1171471) (lf 16845946950) (lf 1171471) (lf 1171471)) (lf 12027736546106405347394) (lf 893003) (lf 3449251)) (node (node (lf 10805780629) (lf 91268994875406) (lf 10805780629) (lf 10805780629)) (lf 8117504253868195217548) (lf 13577312605488510992464) (lf 117661435084876)) (node (node (lf 126455112851618) (lf 127553416003606) (lf 126455112851618) (lf 126455112851618)) (lf 122610110882003) (lf 113643491687329514818043960) (lf 139654620758136)) (node (node (lf 16174686353) (lf 101166881374256) (lf 16174686353) (lf 16174686353)) (lf 193520556769360) (lf 3260721) (lf 16845488142))) (node (node (node (lf 5435957261) (lf 5534662810227242549260) (lf 5435957261) (lf 5435957261)) (lf 7047028807) (lf 1958059) (lf 102266258800686)) (node (node (lf 1812111373) (lf 14899331086) (lf 1812111373) (lf 1812111373)) (lf 8781650092566125297862) (lf 958563) (lf 139652339056726)) (node (node (lf 12416524455) (lf 14899429402) (lf 12416524455) (lf 12416524455)) (lf 9076798002144061571270) (lf 208915598770236) (lf 9150512914241415659596)) (node (node (lf 34638710399003) (lf 122060556140600) (lf 34638710399003) (lf 34638710399003)) (lf 1876195) (lf 3227973) (lf 1044959918186889238)))) (node (node (node (node (lf 335889) (lf 1022408385884373028) (lf 335889) (lf 335889)) (node (lf 174830805049402) (lf 14899871824) (lf 174830805049402) (lf 174830805049402)) (lf 1908841) (lf 3473755)) (node (node (lf 12013756563) (lf 90169349013516) (lf 12013756563) (lf 12013756563)) (lf 614467) (lf 16980484325) (lf 7600977388355065577518)) (node (node (lf 122056529330318) (lf 990895282047123476) (lf 122056529330318) (lf 122056529330318)) (lf 132505178595529) (lf 2007157) (lf 131953878499386)) (node (node (lf 3288637453) (lf 14899478560) (lf 3288637453) (lf 3288637453)) (lf 1117015867454570696) (lf 3178761) (lf 9150621013826612281444))) (node (node (node (lf 13624254603) (lf 1044959920468590648) (lf 13624254603) (lf 13624254603)) (lf 6778626117) (lf 136905372803301) (lf 3359083)) (node (node (lf 2214797335) (lf 122060555780108) (lf 2214797335) (lf 2214797335)) (lf 112713566560397) (lf 16175194287) (lf 1966192)) (node (node (lf 8338730055520019054755) (lf 990879889018322966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14430134419) (lf 8523800663) (lf 138552827412566)) (node (node (lf 131403519221903) (lf 8560081975002093977638) (lf 131403519221903) (lf 131403519221903)) (lf 16913244364) (lf 3326231) (lf 15234859020))) (node (node (node (lf 11745239183) (lf 1044959922079203408) (lf 11745239183) (lf 11745239183)) (lf 118211393151171) (lf 909355) (lf 3391869)) (node (node (lf 14563942553) (lf 8560117990604973473806) (lf 14563942553) (lf 14563942553)) (lf 8707854109071898083468) (lf 13577312604388730732592) (lf 136353133035596)) (node (node (lf 2751782949) (lf 990888685379911706) (lf 2751782949) (lf 2751782949)) (lf 135804653084887) (lf 1121531563521933528) (lf 8855355991966666555450)) (node (node (lf 3959840787) (lf 11811668016) (lf 3959840787) (lf 3959840787)) (lf 123710025212113) (lf 3277113) (lf 1022407285298987028))) (node (node (node (lf 9731956877) (lf 990869992742436876) (lf 9731956877) (lf 9731956877)) (lf 7047094345) (lf 2056363) (lf 131953073193006)) (node (node (lf 4093911061) (lf 990874391325884436) (lf 4093911061) (lf 4093911061)) (lf 8781650092566125265038) (lf 811059) (lf 131956697071716)) (node (node (lf 15637749925) (lf 990888685782564896) (lf 15637749925) (lf 15637749925)) (lf 9076798002144061472918) (lf 1139548161054703836) (lf 8412724216084984234060)) (node (node (lf 11584834533905444192282) (lf 12616974396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1876069) (lf 3375437) (lf 1022425977399590938))))) (node (node (node (node (node (lf 548875) (lf 15234973722) (lf 548875) (lf 548875)) (node (lf 1126003273486385306) (lf 127555966140476) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 9003074085041039229124) (lf 3244369)) (node (node (lf 14026940557) (lf 5682272791614206427148) (lf 14026940557) (lf 14026940557)) (lf 15638012103) (lf 7584194637) (lf 117659421818926)) (node (node (lf 14966595739) (lf 7969714097152671875092) (lf 14966595739) (lf 14966595739)) (lf 62128917192783) (lf 2007251) (lf 136354877866086)) (node (node (lf 1400875) (lf 999902482107170848) (lf 1400875) (lf 1400875)) (lf 66526963769431) (lf 1720444884563640382) (lf 9150548944137946316878))) (node (node (node (lf 1646737) (lf 15235055652) (lf 1646737) (lf 1646737)) (node (lf 12617973936) (lf 15571058792) (lf 12617973936) (lf 12617973936)) (lf 62129454243913) (lf 3408225)) (node (node (lf 10201768082) (lf 101164465455116) (lf 10201768082) (lf 10201768082)) (lf 13893198019) (lf 8523751535) (lf 9150512897748741242926)) (node (node (lf 1297089471455625232) (lf 107762072190996) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 132505178579145) (lf 1024117) (lf 138552156323916)) (node (node (lf 11068532865973654683660) (lf 8560081973902582349860) (lf 11068532865973654683660) (lf 11068532865973654683660)) (lf 1117015867454455960) (lf 3326217) (lf 1022399588180606988))) (node (node (node (lf 106507) (lf 1859646) (lf 106507) (lf 106507)) (lf 1026932878649893058) (lf 9150666052579048063144) (lf 3457393)) (node (node (lf 5972893717) (lf 81373390077966) (lf 5972893717) (lf 5972893717)) (lf 121510062301325) (lf 17114718383) (lf 123157785346106)) (node (node (lf 15302197413) (lf 990895282181341206) (lf 15302197413) (lf 15302197413)) (lf 186924761907220) (lf 17114783975) (lf 136354743648356)) (node (node (lf 1450033) (lf 120957419634726) (lf 1450033) (lf 1450033)) (lf 17114603743) (lf 3195173) (lf 1022408384407977998))) (node (node (node (lf 1187857) (lf 15235481688) (lf 1187857) (lf 1187857)) (lf 1035941177416278210) (lf 1941731) (lf 3359103)) (node (node (lf 483355) (lf 7305793436785970806798) (lf 483355) (lf 483355)) (lf 12322920480632667160590) (lf 132506789224625) (lf 131955220676686)) (node (node (lf 3825541157) (lf 103364428267546) (lf 3825541157) (lf 3825541157)) (lf 122609976631495) (lf 1121530463204868280) (lf 9371873833230728282170)) (node (node (lf 171527639466008) (lf 14765391920) (lf 171527639466008) (lf 171527639466008)) (lf 123709890896033) (lf 3473723) (lf 124809469132820)))) (node (node (node (node (lf 1335435) (lf 1022425977802244128) (lf 1335435) (lf 1335435)) (node (lf 499771) (lf 14899773508) (lf 499771) (lf 499771)) (lf 108203214782563847118798918) (lf 3424597)) (node (node (lf 1812111379) (lf 84671790792716) (lf 1812111379) (lf 1812111379)) (lf 14564335817) (lf 893029) (lf 138550143057966)) (node (node (lf 10403111055) (lf 91269397528596) (lf 10403111055) (lf 10403111055)) (lf 101553901283135817486237712) (lf 2023635) (lf 138554572243056)) (node (node (lf 3959775243) (lf 7674737335355692335136) (lf 3959775243) (lf 3959775243)) (lf 123709622509769) (lf 140204511772894) (lf 9371954909019137376334))) (node (node (node (lf 109962438312080) (lf 15235072038) (lf 109962438312080) (lf 109962438312080)) (lf 4765294659) (lf 66528037642313) (lf 3457381)) (node (node (lf 1252047977019793426) (lf 120955674804236) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 12248998395249496195084) (lf 7449927759) (lf 9150611976940543574062)) (node (node (lf 15100813457) (lf 118757188632596) (lf 15100813457) (lf 15100813457)) (lf 132506252353737) (lf 16980549861) (lf 131955220676686)) (node (node (lf 34637904994319) (lf 107763145932836) (lf 34637904994319) (lf 34637904994319)) (lf 23220273178) (lf 3293455) (lf 1022418279878557708))) (node (node (node (lf 112159850864778) (lf 1022435875957178438) (lf 112159850864778) (lf 112159850864778)) (lf 1630279) (lf 9150666052578913616040) (lf 3252619)) (node (node (lf 10268893333) (lf 7674566188674247294990) (lf 10268893333) (lf 10268893333)) (lf 130305886822541) (lf 62129856716849) (lf 138550948364346)) (node (node (lf 127005338427555) (lf 122060555862038) (lf 127005338427555) (lf 127005338427555)) (lf 1540295949653041174) (lf 66527500640313) (lf 136355548954736)) (node (node (lf 11879702673) (lf 14765309990) (lf 11879702673) (lf 11879702673)) (lf 1144037465621446862) (lf 3375405) (lf 124809334865934))) (node (node (node (lf 5435957263) (lf 1859806) (lf 5435957263) (lf 5435957263)) (lf 4899528773) (lf 1958115) (lf 3473791)) (node (node (lf 2214813717) (lf 114358739402766) (lf 2214813717) (lf 2214813717)) (lf 113813078204559) (lf 1085498367650955440) (lf 131955757547606)) (node (node (lf 7046897705) (lf 118757591285786) (lf 7046897705) (lf 7046897705)) (lf 122609976533143) (lf 208915598835820) (lf 9372062984415078187066)) (node (node (lf 16711622809) (lf 12348538936) (lf 16711622809) (lf 16711622809)) (lf 1013431976446263456) (lf 3350935) (lf 1022401787874983958)))) (node (node (node (node (lf 1597603) (lf 1044959918857977888) (lf 1597603) (lf 1597603)) (node (lf 16980091067) (lf 14899789894) (lf 16980091067) (lf 16980091067)) (lf 9076870068535266394278) (lf 3359067)) (node (node (lf 12013707411) (lf 999887087601975308) (lf 12013707411) (lf 12013707411)) (lf 5302231115) (lf 16175177957) (lf 8855274920576303972398)) (node (node (lf 999887088542466190) (lf 990893083023835156) (lf 999887088542466190) (lf 999887088542466190)) (lf 123709085573325) (lf 1859795) (lf 113262180548666)) (node (node (lf 12550758539) (lf 118757993938976) (lf 12550758539) (lf 12550758539)) (lf 136903762043033) (lf 3416479) (lf 9372026971011221946454))) (node (node (node (lf 9597722763) (lf 124809469362224) (lf 9597722763) (lf 9597722763)) (lf 8338874188302428700867) (lf 136905372803303) (lf 3457383)) (node (node (lf 14429642899) (lf 990906276626694156) (lf 14429642899) (lf 14429642899)) (lf 121510062301387) (lf 16175194343) (lf 1753174)) (node (node (lf 12013838499) (lf 127553281785876) (lf 12013838499) (lf 12013838499)) (lf 8855446076609906933904) (lf 8121147495) (lf 126458199326806)) (node (node (lf 97318524510375) (lf 127554355527716) (lf 97318524510375) (lf 97318524510375)) (lf 15034196172) (lf 3227927) (lf 120955675107340))) (node (node (node (lf 1215997189231337482) (lf 1022435876628267088) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 12027736550504451858498) (lf 892971) (lf 3187075)) (node (node (lf 12416393365) (lf 7674638246268285353998) (lf 12416393365) (lf 12416393365)) (lf 8707800064226900869260) (lf 13577312605488510992432) (lf 123158993305676)) (node (node (lf 126455515512999) (lf 990879889286758426) (lf 126455515512999) (lf 126455515512999)) (lf 119311441748167) (lf 136905775456441) (lf 139654889193596)) (node (node (lf 1080961229026295952) (lf 990895283926171696) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 193520556769312) (lf 3309873) (lf 1022399588717477908))) (node (node (node (lf 3288604689) (lf 5903597691702104670220) (lf 3288604689) (lf 3288604689)) (lf 5436416069) (lf 1859787) (lf 113261375242286)) (node (node (lf 4093861909) (lf 5903633724897170210836) (lf 4093861909) (lf 4093861909)) (lf 8191291231262545068174) (lf 958515) (lf 125359358771296)) (node (node (lf 15637749927) (lf 127553684439066) (lf 15637749927) (lf 15637749927)) (lf 8191327264458147414166) (lf 1711436585663037500) (lf 9371873843126332932172)) (node (node (lf 11584834534455804051498) (lf 14765457464) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1892579) (lf 3162439) (lf 16845553686)))) (node (node (node (node (lf 598033) (lf 1022418281489170468) (lf 598033) (lf 598033)) (node (lf 12685090993) (lf 127557308317776) (lf 12685090993) (lf 12685090993)) (lf 62129454243941) (lf 3490139)) (node (node (lf 14161240211) (lf 7674638245168773726220) (lf 14161240211) (lf 14161240211)) (lf 614411) (lf 15906676941) (lf 7896125293534955274286)) (node (node (lf 122056126677134) (lf 999902481301864468) (lf 122056126677134) (lf 122056126677134)) (lf 132506252353743) (lf 8389599349) (lf 136351925076026)) (node (node (lf 4094042125) (lf 127554087092256) (lf 4094042125) (lf 4094042125)) (lf 1008925627905540248) (lf 3211529) (lf 9298276031209849946212))) (node (node (node (lf 10403045515) (lf 15235219512) (lf 10403045515) (lf 10403045515)) (lf 11953940561512800755778) (lf 136904835899561) (lf 3457387)) (node (node (lf 3825410071) (lf 14765096972) (lf 3825410071) (lf 3825410071)) (lf 121509793849485) (lf 17114718439) (lf 2031736)) (node (node (lf 1315106069458231330) (lf 87970996813846) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 5973254165) (lf 7986798679) (lf 139652339056726)) (node (node (lf 792729753094504590) (lf 8560118003799113007142) (lf 792729753094504590) (lf 792729753094504590)) (lf 138553499295948) (lf 3178785) (lf 16845471756))) (node (node (node (lf 13892722831) (lf 15235416144) (lf 13892722831) (lf 13892722831)) (lf 127007486173379) (lf 811083) (lf 3416479)) (node (node (lf 14564139161) (lf 990895281644470286) (lf 14564139161) (lf 14564139161)) (lf 1695823) (lf 132507192074449) (lf 138552156323916)) (node (node (lf 3288670247) (lf 96767358402586) (lf 3288670247) (lf 3288670247)) (lf 122610110881943) (lf 1121531563521933496) (lf 9371864826031473524794)) (node (node (lf 12550824099) (lf 107763951239216) (lf 12550824099) (lf 12550824099)) (lf 123710025212065) (lf 3309881) (lf 1022418280415428628))) (node (node (node (lf 11879456911) (lf 78074720927756) (lf 11879456911) (lf 11879456911)) (lf 7047159881) (lf 1663147) (lf 136351119769646)) (node (node (lf 4093911053) (lf 82473304375316) (lf 4093911053) (lf 4093911053)) (lf 8781650092016033906830) (lf 1666396741098553394) (lf 136354743648356)) (node (node (lf 12416589993) (lf 96767761055776) (lf 12416589993) (lf 12416589993)) (lf 9076798001593970114710) (lf 1139548161054703804) (lf 9371954907919625748556)) (node (node (lf 103916399648923) (lf 990910677894496316) (lf 103916399648923) (lf 103916399648923)) (lf 57731139018789) (lf 3457357) (lf 1022431474957811738))))) (node (node (node (node (node (lf 286739) (lf 1022408385615937568) (lf 286739) (lf 286739)) (node (lf 9224218816401005428890) (lf 1802302) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9003074085041039229092) (lf 3260753)) (node (node (lf 11879587985) (lf 990874390789013516) (lf 11879587985) (lf 11879587985)) (lf 14027399365) (lf 925805) (lf 125356003328046)) (node (node (lf 10805764239) (lf 990879888884105236) (lf 10805764239) (lf 10805764239)) (lf 62127843434513) (lf 2007219) (lf 138553901154406)) (node (node (lf 385067) (lf 103364830920736) (lf 385067) (lf 385067)) (lf 8120967257) (lf 210015244632126) (lf 9298122896727891165262))) (node (node (node (lf 1384601) (lf 1022424878693253158) (lf 1384601) (lf 1384601)) (node (lf 12617973920) (lf 15571075176) (lf 12617973920) (lf 12617973920)) (lf 62129454243881) (lf 3490145)) (node (node (lf 1220754) (lf 990895281510252556) (lf 1220754) (lf 1220754)) (lf 13893197963) (lf 7584211023) (lf 9298086850338686091310)) (node (node (lf 1319065) (lf 108861583835156) (lf 1319065) (lf 1319065)) (lf 132506252353741) (lf 958565) (lf 139651667968076)) (node (node (lf 1433647) (lf 96768029491236) (lf 1433647) (lf 1433647)) (lf 2834506) (lf 3162383) (lf 1022401787203895308))) (node (node (node (lf 139277) (lf 1022425980218163268) (lf 139277) (lf 139277)) (lf 125357748953282) (lf 8855486620552901755048) (lf 3482023)) (node (node (lf 3825475609) (lf 6051207674188580175886) (lf 3825475609) (lf 3825475609)) (lf 130306155323533) (lf 16040714415) (lf 125356808634426)) (node (node (lf 1368103) (lf 103364159832086) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 17114783959) (lf 131956831289446)) (node (node (lf 7583703087) (lf 11140579366) (lf 7583703087) (lf 7583703087)) (lf 14967038159) (lf 3227943) (lf 1022413881966198798))) (node (node (node (lf 1140973581) (lf 16846094424) (lf 1140973581) (lf 1140973581)) (lf 1035945575462789314) (lf 2056429) (lf 3383707)) (node (node (lf 12550627475) (lf 8560172033800502018062) (lf 12550627475) (lf 12550627475)) (lf 122609573945543) (lf 1085498367919587536) (lf 136353267253326)) (node (node (lf 7046766629) (lf 120956614328346) (lf 7046766629) (lf 7046766629)) (lf 122609976631447) (lf 2072827) (lf 8855401027962940342330)) (node (node (lf 1405189058262794264) (lf 14899609648) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 123709622460577) (lf 3506491) (lf 1044959918052671508)))) (node (node (node (node (lf 1597579) (lf 1022431475360464928) (lf 1597579) (lf 1597579)) (node (lf 8389107771) (lf 114362497499206) (lf 8389107771) (lf 8389107771)) (lf 108203214782563847118798886) (lf 3424599)) (node (node (lf 1812127763) (lf 6493974566855176880140) (lf 1812127763) (lf 1812127763)) (lf 15638077641) (lf 8389501005) (lf 139649654702126)) (node (node (lf 14966546583) (lf 990888684977258516) (lf 14966546583) (lf 14966546583)) (lf 101553901350691461298454544) (lf 2023603) (lf 139654083887216)) (node (node (lf 11745452195) (lf 108862389141536) (lf 11745452195) (lf 11745452195)) (lf 136904298930391) (lf 140204511707358) (lf 9150611994532729618510))) (node (node (node (lf 1138699) (lf 16845684774) (lf 1138699) (lf 1138699)) (lf 13356277955) (lf 108807751456828358694338600) (lf 3506533)) (node (node (lf 152837887819799) (lf 9395748876) (lf 152837887819799) (lf 152837887819799)) (lf 12249124497688531386380) (lf 8523735119) (lf 1523770)) (node (node (lf 1843361) (lf 122060555845652) (lf 1843361) (lf 1843361)) (lf 132506252353681) (lf 138555110105316) (lf 136353267253326)) (node (node (lf 34637770743823) (lf 108862657576996) (lf 34637770743823) (lf 34637770743823)) (lf 23220273178) (lf 3326223) (lf 1022425976460066828))) (node (node (node (lf 13691363466) (lf 1044959921408114758) (lf 13691363466) (lf 13691363466)) (lf 56630687948871) (lf 909421) (lf 3375481)) (node (node (lf 12416393367) (lf 87970459942926) (lf 12416393367) (lf 12416393367)) (lf 130306960629901) (lf 62129722695761) (lf 139650460008506)) (node (node (lf 95668787273890) (lf 14765178902) (lf 95668787273890) (lf 95668787273890)) (lf 12618104419557713690646) (lf 13872496543863466164312) (lf 138554572243056)) (node (node (lf 16174686383) (lf 14899527718) (lf 16174686383) (lf 16174686383)) (lf 1843297) (lf 3457325) (lf 1044959917650018318))) (node (node (node (lf 2214731789) (lf 2056414) (lf 2214731789) (lf 2214731789)) (lf 5436416071) (lf 2056431) (lf 3506559)) (node (node (lf 2214813709) (lf 122060555796494) (lf 2214813709) (lf 2214813709)) (lf 122609439662223) (lf 1085497268139327664) (lf 136353804124246)) (node (node (lf 11342766245) (lf 122060555894810) (lf 11342766245) (lf 11342766245)) (lf 135804653068439) (lf 1711436585663037500) (lf 7896134317226884448332)) (node (node (lf 136351858360472) (lf 114361557975096) (lf 136351858360472) (lf 136351858360472)) (lf 827491) (lf 3547567) (lf 1022405086409916438)))) (node (node (node (node (lf 106663500726410) (lf 15235022880) (lf 106663500726410) (lf 106663500726410)) (node (lf 16912982202) (lf 127556637229126) (lf 16912982202) (lf 16912982202)) (lf 9076843046387410583718) (lf 3391835)) (node (node (lf 14161191059) (lf 87970325725196) (lf 14161191059) (lf 14161191059)) (lf 630859) (lf 16980517101) (lf 9150422825756193669166)) (node (node (lf 122056529363094) (lf 101165002326036) (lf 122056529363094) (lf 122056529363094)) (lf 132505178595533) (lf 1859763) (lf 117660227125306)) (node (node (lf 837765199679471754) (lf 122060555943968) (lf 837765199679471754) (lf 837765199679471754)) (lf 136904298930377) (lf 3514795) (lf 9372081014206750490710))) (node (node (node (lf 10403029131) (lf 15235153968) (lf 10403029131) (lf 10403029131)) (lf 1613893) (lf 132506789404873) (lf 3309929)) (node (node (lf 117657945956498) (lf 114358605185036) (lf 117657945956498) (lf 117657945956498)) (lf 114912724082829) (lf 17114734831) (lf 1835104)) (node (node (lf 11476983971) (lf 6789122477532624715798) (lf 11476983971) (lf 11476983971)) (lf 8855446076609772716176) (lf 8121147479) (lf 131955757547606)) (node (node (lf 97318524510351) (lf 6789194543922755797030) (lf 97318524510351) (lf 97318524510351)) (lf 16913268957) (lf 3277079) (lf 124809469067276))) (node (node (node (lf 1216014781417381898) (lf 124809335406672) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 118211393167559) (lf 909411) (lf 3219847)) (node (node (lf 14563877013) (lf 990888684574605326) (lf 14563877013) (lf 14563877013)) (lf 8707854109071898132620) (lf 13577312605488510795824) (lf 125358016593996)) (node (node (lf 126455515504802) (lf 87971265249306) (lf 126455515504802) (lf 126455515504802)) (lf 119311441748119) (lf 136905641238713) (lf 7600977394952135344186)) (node (node (lf 1466419) (lf 103365904662576) (lf 1466419) (lf 1466419)) (lf 193520556703776) (lf 3211577) (lf 1022401787740766228))) (node (node (node (lf 5436088337) (lf 6493893502061884063756) (lf 5436088337) (lf 5436088337)) (lf 7047028805) (lf 1859755) (lf 117659421818926)) (node (node (lf 4093861901) (lf 6789077440436839301140) (lf 4093861901) (lf 4093861901)) (lf 8781587041621250719886) (lf 974947) (lf 126458870415456)) (node (node (lf 11879653541) (lf 90170691190816) (lf 11879653541) (lf 11879653541)) (lf 9076798002144061571222) (lf 139104664395965) (lf 8486466156383682871372)) (node (node (lf 11584834534455803985946) (lf 14899675192) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1859779) (lf 3293511) (lf 1022405086678351898)))) (node (node (node (node (lf 1188989886728962064) (lf 1022425978070679588) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 12685090977) (lf 14765719640) (lf 12685090977) (lf 12685090977)) (lf 66527500755045) (lf 3539291)) (node (node (lf 7748434236364146507923) (lf 990888684440387596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13893214411) (lf 16980484301) (lf 9371864819434403758126)) (node (node (lf 1318945) (lf 103364025614356) (lf 1318945) (lf 1318945)) (lf 123709085573265) (lf 8121131109) (lf 138550948364346)) (node (node (lf 4093943821) (lf 8560036937906308562980) (lf 4093943821) (lf 4093943821)) (lf 1117015867454570648) (lf 3227913) (lf 9298276032309361573990))) (node (node (node (lf 11476885643) (lf 16845832248) (lf 11476885643) (lf 11476885643)) (lf 112713432342723) (lf 136905372803273) (lf 3506539)) (node (node (lf 5972893719) (lf 14899314700) (lf 5972893719) (lf 5972893719)) (lf 121510062301381) (lf 16040911055) (lf 2064508)) (node (node (lf 11275640994) (lf 91269531746326) (lf 11275640994) (lf 11275640994)) (lf 186924762071108) (lf 17114800375) (lf 131956428636256)) (node (node (lf 1071953480082866318) (lf 101166210285606) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 123710025162959) (lf 3244321) (lf 1022398488803180558))) (node (node (node (lf 13892706443) (lf 16846028880) (lf 13892706443) (lf 13892706443)) (lf 127008023044291) (lf 811051) (lf 3441021)) (node (node (lf 7969822190145161576596) (lf 103363622961166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 44535523106831) (lf 132507192074417) (lf 117661569302606)) (node (node (lf 3825541159) (lf 990893083426488346) (lf 3825541159) (lf 3825541159)) (lf 135804250415303) (lf 1121531563521802424) (lf 7896134307331279798330)) (node (node (lf 12550824083) (lf 108863462883376) (lf 12550824083) (lf 12550824083)) (lf 123710025179297) (lf 3359035) (lf 1022425976996937748))) (node (node (node (lf 14026940559) (lf 990873291277369356) (lf 14026940559) (lf 14026940559)) (lf 13490512069) (lf 9224444023323630321834) (lf 138550143057966)) (node (node (lf 4093812749) (lf 990876590349172756) (lf 4093812749) (lf 4093812749)) (lf 1712209) (lf 2023669) (lf 138553766936676)) (node (node (lf 15637815465) (lf 7969822190140798730272) (lf 15637815465) (lf 15637815465)) (lf 1777753) (lf 1139548161054572732) (lf 8412679181188222074958)) (node (node (lf 103916399583387) (lf 118759872987196) (lf 103916399583387) (lf 103916399583387)) (lf 107598678076773038304280644) (lf 3490125) (lf 1022435873004388378))))))
set_option maxRecDepth 524288 in
private def p15513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18e22fcc5ed0c1117c62f685f88bd7188431b45d58c4217522e5c6210b95002632b80088b4b195c2f845a38caa17aa230c63f08c1007e2d2801e8b3b168c00f459b8b3a007a2c9c59b003d00262c980089483086425880e503162902200c3ef08011fde2b487f68b3f15a42cf4853862e214a421c4991085021e2b380868b1f15a42c7457d8ace15f2531c0830095226e2638a7090df159c53c4591895e29ea2c6c0370095162e2b4858c8b0315a42c5457b8ad2164209dc3f9027508d61fb823488330fd420c440787e6101a20bc3f5082d104e1fa8412840315ac10042038ad6080a102c56b0409081e2b5820688130fcc20444058ace160219dc5670af5067624a8404833306740cc889a813f146404f886e86730ce419d801690df11dc23a804314f908ce119826490d714ac21d855a90cf238c0d589c68acb150c1bb85050abd158e2b184ff0ac9217e07680f911150e661cc83ec90a712e414f82f8909724bc07c88ba908712e418b84ea907f12e419084ea863712e421f831b09cd20be097822a9033148c244856e882b0fd420a47f78a7e167a2e7c6470b9d1fd607987f68fd7242c0798896882b10d42a084148fa7225c07989568f7b12e418e84ea8c5b10d4315c4b509d1181e2b785df94ce177a300c6470c0117060f085188b4f056c415459f896e162a20ac4b50829140625d81cf09d110161f9852b0876101223dc6470c5911be09286070c8217021b5c64d0b3e007a187caaf003d021e43785010a122ac455a844108de21ac2758843010e10d41fd85130a2211ec265854b10be206403b830f0ab2074c01683950b4e214c13781cf028a0dac529813a8c2318ac329865e8b4f01dc1338015045e212c13a81cf06d720fc0638151105e057c531430f90be14042848087103201dc2a5855f10ce09e406483d1061e1814301864d0caa18442d3838b068e1ef41338013045e212c19e836b0fd51ef642983490fea033c016808300fa1ef43e9803100ad2ae6067802c90df0b74435846f09d62ac42b485090a02074c55681ed0abe0e541cc886e9567049455c838a810f2adc043855e8b6319542d8408781b2021a435cab515622acc284850110d607b42af486b90d62ace1978ab28b5b072402a85d50c4216b2435c441157a21ac18b8ac09587022c0564ac18ad200b41ca886e957f069c0e44abd8732192e197802c8b13162414b8a8089fb194c32584fc957719542d34ab98c2219342df4ab781b6021e043802c956b2ac423784e909ce022428085090aba05f455a802c90872ac4284846f0a022adc421843b09d2139c2ae817d011200b2558c50908de140421f84e7051a156a421cab10ad6210a55bcab10ad62ad421d884390861bfc10786c6956b1424280855b01ba1572559c32b10d70ecc435486f879a21ba558c56b042d2abe2cf864d0c09187629d83a90c3a18a42f3866f03ee116c2c44aad83a607440164aab897606fa324c3a70a4a114c2b643af83ee17a41d745ef8ad219222f4c5e90bde187a522c5690a8a12f42c54615948a185254bca970b15183e329860e95530ff44d94aa781ca0eb2552c5ef0bd118d632386348ccb0f1451445df8cca177c2c284f903e92a8e5248658954314e42558582953f093c206457d892e15f254ec29f05a128fe145802c8aff15ac2bf85810a0e28fa2d0c5a1003d176632685d88bbb18842ee4a9b8822112254cc49909cd2a5e2878200952b12942c14a93897613aa31ec63d08c1196e02488be8b2b165432d4a91852e0e9a547c56b03220812539c06105f1189e33386148b1f12dc2c746178b2a185c1d445978b2e189a1cfc49114e50e6e1cd8029073d0dee10a83b6841315ac104437586f614341ba4a8d854e0a9400b463b87ea0fe40a845758aea118432c86670c752a2e0e782289513165c30e4a8795062a162b685998cb2166430a8a3895070a6425784f10b062a0652183a68cbb197430b4a7f85460a8400b4a439486185a53ec3f707f2005a53dc53b0b0517f632385fc94f30ec424f858094ef135432d865d0c8529d61f9852d0936101a539c5730cb2166433285829313262449180f9115d29c60308191037d29be533866494db118430d86470c792906520858894d70e9c15786150cce17ea534c61514cf199c32c45d18c8e1742532c14f0982054a531c1e7003e176c2d0c6410b4129861178264812f025c04a8518931b0d4c1ad851884e309c413c898c84c708cc14f826294bf12fc14f847e8147024c0514a5d82d2079252dc09306d70354051436586d60d9428c4a5985020b9c19a4a57850a00b252ac99d09a2264a2e2c6570b89294e0b88154800b001400f82510b3617d632a85f494a30c8c0164649898a162a2f1c567093614b42be41ed83d607b40164455851e00b2228c4510aea19642cc85df0c9207d422f84fc88a3114422a84fd03ea192c32985e2949f02440534a4d80420e72525c4c705f9292633385de948f28cc1e94a458cce188a521c5950cd1069624981a48b0f0864258818b0b0e290651781f6947f11ac1004a3d87e6101251dc5b50c9a16a251cc299074d28de106818903ed28d6144855a946711143114a318ace15fa517c6690bc319742f041a580920692516c5670af928ae30a86170b32165432c86690ada113c2c14a298ad2163a222c6670cc9110e221802b0889) (q (ReplayFast.packedGroup 6 0x16125ddc291074911360bf844c97730d8c05b4bb784f201e42c94bb5810a01425d9c0bf06d52ec62958406975f131c17b4bad974202925d5c0830b1911f6239847d05f92c9e03f806288ab05fc22a403f808200fc23f413382662c9a5d4c4b9053e126423f4b47891e2d1a5d3c29505552ac62948ab083830a0413241bd838211cc0de41b3895206ca594c1cf1555184e040858c87171684309838a813b02745944ba5850600b2178c03305e12e8e1f180db074902b605682fb04a92e86005804a9643037459044118822054a5cfc28b048d2e7606e855905220e825cdc08100990cc6040804a845f08bc13f824285830b041984b9985120e725cbc5dd0b712e56018806700ad2e4e04c80b69723130c51443a3851a0f9c1d14b8f804200941d24a4d807200ec23f45cb836201520b7c16f16bd0bc616f80568377020401641b785da0bc423f415b836e06ec23f414b8b96052a09ec025149904c60ad813102792e360c08179080d2e2e19a83311713126416c4455811211525c1c03300a91fce1a487f290471ffc1e887fc811702e404580aa8df30fcc1fa86f90dfa108c37d45a79706169c4114b8787e60fe458c4b8580f201ac3e547058e161c125c1c16702c2206a5c0c06f00ee1ec25bfc2cb04911e8e07d87a296fb00d403147a381fa1e8a5bdc7e307a21f823eac7df06921f52069c0d301512de604980a68e17107438542e78a1614541fa83f706f20ddc173826496ef21c4432854d10792dd602e82f896e7212419e886496e30fcc1fb82468bd717ac2ce4b6f90ca21741e88816848b0afc143824496db03540544b6b850e02141608336888f0fcc1fa8029004e111a1d5c29907552da614784e516cf022419a4b65894a14cc2c24a9b850a2a6a5b1c46308d606fa592c0d116492a6e0ba8a9a96c308bc123437186d20dc428c40cd82e6054a048c091019a02da5afc133027d105e0b8817f082d2d760ee819304012b5620c8ad5082528f6204817b14792d6e06b80a296b314fc2c0423f89320c9411f82d494670e1c271c53314660f52270c4e309c211fa5abc4b5086a139a324c53b0c912be657c8a9089df2ab4276c4ef08c613b2318c3f10c61199e294857c8c2b185433346298c5219625aac4290a9d2d4e01b820494bf0fd452f4ad3941a2b4c5104b518a92104a219c433096a139a565c12907220fb2096c12d15952d3e23d861a969b17fc3174a3584960a2c51a4b4b82f605125a4ca391512198c2b94b47852e0aaa5a2c3c307d52d0e24185729683120c2b64a339466160a59fc5250ad902c6008800b01622c4a2d7c03500f6012a16dc5f10b5d0b4e231847105a90b3e16d846905a50af616782bd08fd2cf606980a4967711ac23e82d68b77004400680ea85f717c42dd42f585ea0bea59cc3d114412cde0428334966b02ac00381489667118c23882d69663036c1d14b2f89a2289a596c02b00460cd253bc41d04790b1e2418a76856f0adc163847e96570ba4031409b813600dc0fe80ea9653026c28c4b2782de053a592c361016d2c8e1a3839c964315640f74b1f806e013202cc03100b1100e2018246963b161458dca2f03e92c660bb814094ef29dc2b646118a6e0e141a543ff8c220ffa58bc06b00d225e242dc07700da232a426c27910b520a642688290816218a58ac5210e252c4e19c83768c7b09fc31e4b118c1a19aa587c41b0ac52c3606b80a894df29bc2b9420783be081a585c08100a12c2603d8050960f12c42c24b058a3a15c2581c21315dd2c0610182050a1e11cc2c044018916100257fc29705612bf62398208897f12fc2a4826108252bbe29285708ad3085457785691459100611d840088bb07f428c43a788ba0e9a57dc53f0b151876072861c95f3123c53442c9859211fa57bc62707552bd60158af3804e0e92578c70d04221b222b4c46308d615a2577c4ff0a0e1604239820095db084c3864aeb898e11fa187c27b02da0c36187830c95d300e40254ae78a3208c4121457b8a8a12f42bd4ae38a7614743244a2b8a4a19263248a2b074e19a45714ae5888a0e9c571c4590b052b8600681e095bf04d409f46578cae198a56ec51f07061942558c3b115612b6e27e8619074d2b660b181c895af264c4c782df119d2b560ba814e95a70cf4499449b893614b419d4ad18322070a55ac49b1569194611d8650959f14a432a82910abd2b3614a857495970c7c1f6418f837e07040c7815295930d2c30786188bab26744ca854d130107262ce85d503911936245864c8ca319445484ac7862a2b161d883ea958319745484a6994d215ba324c65d0b2a192255ec5b10b252ad62968a3c9563127c19d4aaf862a0a7c17941cd839a072c0164aa7898a28a2551c3b506752a7e10a85e2952f29a42b64a79954607da538c6010c35299e24f8a2c8ccf0e1c1e946578b2e0f4a2bac18b042215d232ac5290ab9194e0bf84468ca30cfc30486188c9b08ec1ff4647831607ea322c177027d19060bf844a8c7f14fc261857a85eb11c417a463d845e099a2d6c06b0b5918e614b8aa68c6314f454f45698ad22a5a1ffc3ef07fd10361f8840c881f0fc420746298cce18c22e4c6410b91174e32085d28b5719042d545f38c9a17ca2e3c64d0b8d16d632685b48bff18a42ff46378c8e18f2310c6470c89183632986508c13194c30645ed8bda) (ReplayFast.packedGroup 6 0xfc42568a6c98b725dc44b819b12f931664cc8a1f07a2286262bc3c1025e2ffa62ac43f088200b2629c31505e9302e50d8a1505be23ca5f4c3d317cf189432e8a3896370a6454042f385060a341794a71886a2f9a303c3c7022d17965308374869b062410c84b10699161624882130add13c614c8a3914e20b920fac5e509ea07d2228c29f17d1099e140826685fb0a9c02f82fc856713cc27b84fb08a10ab61598453055911861fa83f308910d36303834d09ea2c6a1a6c58509e2181a17dc4830add083e10784910312179c33180e50ade13d40fc41dd87de122c14a8460832707740c98208840f029c5bc8206807b045c01e811a84a70d2c1a6825305f602aa56ac01515aa1122308c24d0c210c5e14f831698130edc5114a6d853229b2526ca4d00952d36245804916992c463948bd30e45290e03c8073034511be23783108d2328e45218c0a8be7012445e451f870e1ada255c4af09621a4223dc533152a2c4428f443181ca0ea2200c38106850d160c585f285630a5c245823b07de100454886510c36186423d85fd0c6e182432682b1055612ac1a2816704f601cc0628430945714ec515433381120cca59fc483167d177e258818b043208442ef8c0898a3096c1be4bbd977a0ea25a7c3c50b151e7625384a90d5117ae211841d0f3910c62f58430948f2a541848a4688032a445a78400952f123c2788a971521313e14b8a80989b130c3324a6b89260124535463f879618fa572c62715c912de25b866498970a64624c4af1501311e06d802d05062cd614682f48b8f018417b413782e204dc0da814e8b6b16d42e38b34988b262c4ca833d12152bfe14b849300920abc13a8afe922b013c0288a5117a22c2c0058021014a24525a6c64d04762d3204bc549012d310e005802101492bae0c88aea98330fcc60c4c098a4a302244fc0f9113d1006293840097e312645f8464d8a4e1932620cbff00fa046a425c84b132d30fe005806289fb02dc005809900c60462231c58b145213fc2318a2c88bf186430f84fd154a117c0fc4317862e0bca61ec4c50cc930ee1db8a1e987301845254c37894e0c142694bf5846e106c55a45478a8e2fd20fac18b03e90c1e18382e096ab12c40c586368a3f147c5aa4771860a0c243b84b45863a2d12196c0b3065930d61c283d2986704bc5e44c27839e20ba193c327184d30c621186308f7b125c3de4a9989722a62617c30507a51b9625786e4985b125c2804c2b923e242c07880fd12022c7c4414c2988d211c42744023804600840f74c278932304a565c3bb07d1104e1e08acb07da0e345564259886e152425a825908252ee60e78bb8831f00840c74c25830e071c5ed4b5189822d42611c02103a9063e059812717fd016e011805b031d2a6618b8a98984314040de8175031d0e9e32f865909fa189c1d34c1f96f2029c0ef8202921f0a544874c03895e300c2c24c1d82ea055254ac533152929ee1d48a4314f5306e2528a7a9803073c4214bdd8b0619ac6008668978f0c5c5e34b65841a06242438bdc945f28bc5b24c1987ea110c4384b9b806e2e6a60bcb6d01a6089a60ac2ff1827073c5494c118836078c2a94c0f81da24b258ec2190962062c58e4c0d892e1012536ca6d075517ce14c85f28483018408d4235848208d2605c4af0b052c1e10c8b0694f329e42b8479988521e62604c2110ae1301e0b881d493ff27fc502854d13d530165da8bd109d5300e5218a38980313f432e83a697ff046c08b803d00c52ff614483a497f714141be4bf996da24c25fbc999126203e445e4bf58792162a1d7c0e5075d2fce0ff847e97bf126418b8bde8bd317a41d44bf1862e27a614f82d4807f00fc4f44615860a185451c4bef8c3628e2125c28904952fb61f884ad053218da5eecbdd03f12f4e1e18bd297d709ec1b54ba784762e9a5f4c4c705f12f4e18a8bd297cf15042094acd891e12cc56645f3896618da2e4c0e5075514d60768342829305242e485b6881f128c2118535081d08f630285f30479025e04b80a6969b2d3457f4be583122f6a5f1c0e50c722f862f481f693d30274075491b93d22db448d4bbf977e2f5a0fdc4a9031612145eb8bd909ee13ec30c861f09fa2a9422f81fa97b30a5c5ec4bdf853e0b5a5eec4fb0c6d2f6e024849303452f665368bd692b7246c45380f91305243e2498636913f03fc4c142cd921e256c079889e85770aec166847e97af0a5c1d64bd5949a01325e9c29f14e52f460418050979f118c23882d0880f12a426a4243947a101c121497b949a298a4afc01f0bf20c2a48ac97b121e03b44ad48a3922a257c07988a284bf097c00b4bcd810a1632203ca3d00560a2c09f84069797121c0d14bc98786018408c4a3d881228f409f4bc7893212e414f885305e616bc5b082d494e7131c5394bc5832208225a9c2970c6e186c31c4a81950229ea528c037009d192e1948a508073013c01c8b52865b0cb43254bb9825e08a2535c29714d51946293865085e301b41784acb87822b2a096c3c302592df60688bb88747036c1d14b2183022c82208c175082108fe150823e8c6312b43184433892a10ca201c28b080501660338058962f01b458b485b80f2216a561c0b915852d8613f8b6080f701ec5be4bc385122dc2043c467010d298613f8a609783131c03081c2977f17a40fc4bbd9486))) (q (ReplayFast.packedGroup 6 0x1e3dd800700e2019c3e3809f1012042c41a4007848a1eec033809f000e18ec11187c0800f091413e814104d20524133809f0032007400d809305ee088c4088807108e2034116834904aa02b42fb800702950bde122809f04461fba122c27d04d2215428581410a0615840a48267170e2ddc1f983f50e8a1d2439c824508510526285851502920de2177c0930a06142c2b083f307ea1f6c17b882905de218a17bc093067a147c3ea873884fb09f43dd42698f7601cc134885c85df0ff43a1426984d21eec038806700ca0a3416c80db05de1f1c13882f7066a0c4428585151662042c1be431188da119462a84e885ef0bbc3dd807100ce1f1c175883485df0b6413487bb00ce0bbc13887d085df088c177814110aa0bdc3e787c908161f12177c141051a088c17782f78282036c146850b0a2a140c55b855d16620df455682eb16590bbe04983f307ea1f3c3a183fd156e05dc3e142d9813e205a134c7bb013e09a413e83e707c2204a13ec07310b909a63dd80730a161454134837906ee0efc0e0885c84d31eec04f826904fa0b6417b82ef0fde0f943f842f790220f9443042d9812608dc23a846505b20f9440b42ef80e2019c04f809307e60fd417387c1101220340a0863b0692211c3bb823b0f250b9e1f2886884fb1eec039809f101e215c1ee885884d31eec033807307ea0fdc13382690f960bbc42c414985020b9a04fc14900de2e0403487a1013e18ec3d581410f7209c43d7840b07ea1ae20a4c06902921f42138c2e9038109160498237103e102c40d41c187ea0fdc0e04149806a027a0a0c28f04e10356116825081470524055409f80ea20da049c849178621241f983f7173e027c0ac809307e60fe40a088210b4d027e049884910d2027c1f983f7014609145bf80d50bd61eca122c0a3109221a41f983f70fc6092416587030f65028e051884907e60fdc13e8249109221a4122809f07a20b2c07c87b084fb027c05183d101262124434824507e60fdc5bd8b7f01aa1c1407787b0814721241f983f70ca621a4424824504fa024c2108311013e0e2c17b87bb01de028c3ef8a5b0ff5028e122842f01aa028c402442f8fc21f5c16f87bf02221f9217bc2f710910e2e434884907e60fdc3818b7f0f750c4604f80c9109209141f983f716e2092401482cb1702007c2fc830b0f6203bc07c87048127212443483f307ee10bc049831116fe1ee2188c84910d210bc049850b0a06158404f8511048a09f41f983f704922d8415482cb0f661ec43d6854d07a201dc3a083b10716293c3d1831087171ebc3d987a506920e2a217c3f307f20564217816d02ce050440e442f82b20fd41fc883b02be054c4154093885e027c42480f901de1f9c0498802885f027c424842f01f203bc3ee80930ff110be37c809f0a16140c2b08511109221a4122827d0e0610bc3f18b71005217ae05180ef0ffd10be04f806f1092153407780fd0e8209141f983f716e2092401482a907621c14188c3f307ea007c2fc85ed06220c2c26785eb085e1e7c2938a848bd72d242f547058fc2028c3fe470381f2027a37cc09f109221a412286f901f22dea210c42110911be604f884910d209145b88029014603bc41145118192031c41c442990c61fcc427441f87ea1be4288841f08521c0a329c2a90491139610686ae813f027c40b84e50fa114461fa87050df11396085886c86e700c42d6427187e60fd42728652813f2124636809f04e2204c17bc3f307ee2dfa138c0530a1611b423a83f307ee140c3d487d900ce2f0c4098811048a10845b68271101e0bdc4068249173e202c2b082df05522054065854d0f21027e636884907e60fdc637886917860914210809f06e62e7c6398511108203dc3dd45118a16140c5b682210abe2ddc3a6887118ca21721b9c84900a621a4210809f06e611d4122846d05ee142c28883dd18e114463f280f30f6d0dce2108bc30a1614541b9810906f110861f98b60813f1e9c033884910d209143fe805308da11d417b87fb05be108428585150a2e1444281809f02122002210c7fb048a1ff45e187ff04f2142c28a83f307ea0fdc1248b9f149e0aa440183790fda02fc1a4877f08421e02639c46d08ca139a637c849010231bc4344c718b020f32637c2cb00a1118623683f308ca0fd4221846109d531b64368105102d1e461f983f50f221e3c210c41d08420c32049c09316e200a40524c6b835a16b2633c4650a060cea62fc085058a0142133c3f507ee099a422c2c5076918ee0b881b90c751c2e061816503c900d601a8a628387070c42a81be82a311b423281510e16319c274470b8e1611942808c1302ea317a385c50b0a062084422441f883e1c2a422c8450ab931a620d855c98c7142c1f983f50a06318c2ae485587ea0fe40b88152909b145c634484587ea0fe40ba8152904f20b44138844908f211c406427d909a09f413d8854909b2134431424587e60fdc1224847900e102c40a482187ea0fe4066481f908e0ff440f47db90420cf43ed4c6994da2f125b9c87110920ff44124a6d81ce03a453e4827835220da3ecc7d901f203bc3eb47f581ca29b2230c17f08c11fa65b987e88fb31fd43ec415187ea0fe40e881cf02a1206e40d83fd104d319e0ba863a98cb134441b4c638abe0a443294c61851a0cd262fc28f08c13176299869094db) (q (ReplayFast.packedGroup 6 0x108c3cc44db80de01a443b44d989b6113c26c43ff9032148c1ff46c781821b1a37dc06b119909fe13f802c8dcb01ac03888748d8f031405c8938819302ec06488f885e3036c5cc42df88ca11d416a42db85be0bc416d80d482c31b1c0b0816b02ba26f20b0c6c7136e05844e846c782be05b40b489ba8d6326fc0ae89d28d4705b45f5468782ca07a20f2c0b901162e5c0f241ab8e9a0c241828772800306ac0004667835a000232ac87d05be22ca2f6c8c505be249a1d1c16502d2269a0ccc3a3033217b217bc2f7114119361c28be88147028c5ee462f8922061c14c84b30c5e190e31b8bee8c5f13cc54246258166037a2e3c3b914010b0605b811285572b2451c41b9909a06e2143c4850c4217f41558bf509a5032e06280c90196240a13ac085050e0b0211ec275047a0c2a261c0db07390bf60138c22827304e423f4145898e171a02dc05b0d760514243818905fa2d6452284c30d721fd435942fd828a0bf436086b50bcf129421f43e3801a0f8a29cc5390a761cd22afc3d112d513361848a6a81bf049c06f407d80fa00b225fc90b120203bc4414481930227c41e889ee8877129437243f9917625bc079892e827304e40cb83e38016078217ec2fd028b1ddc0a242fd85fa0514105805b0d621aec157c049090e062414b863901ca186c30f85fd0b9e2a941578bdb099a2d9217ecab105fa1ada0bac17500590bf62948145042a016c35d82fd0d5d0f7649980ed13350bf62a1820b0a8e0bf420d855b06fe1b041ee87490c4a1ae461784bf0d650bf624380e50d820f743a485870c8619c435c8c3705fa1aca1eec7490cd22a821ecc53b0b110ebe09a8142813b027428c8ae101d50cf625484a709461a8a103c0ff01fa2422100cb391435067e454891d01f226120a2c52914ce0ebc518843b028a22ac60b891f01f2261c1ee8a02828b10ec2948a31028a299c1d785e300b6067c37d820107c60e3c1ec8227173a18bc51342018a52299c2f18a2d08d6016c106819f0df61b24100850f0ab6106c5a686d8833f14a45168a670bc6179c21d8a31041a05141d7846b07f21b1c10082070a1e28d4240855f04460cf40cf80fd12ed0cf645888b9067a220a240c3e307b2120444b861781f6220a240c19f13650fe62948a67075e051421d8a2d0bce08341fc81c5090211ac3578569040a0b6407086170c850fe62948a31145a11ac2f18a67083618bc2ad83f90a1e0802317c24b07b22aa4458819f135917fe012802b03a90ff61fe8759060a1d5a2f3c229025e10ea2a0c95d12d613444ba443b8a521056533843a828b178c0a281eb082910fe0728a7a88770ed4518443196f2045a156c325065600b202dc66700b619542f38a890861016e3b086670432125c2a0877f00b60ab4338843f039e304c1958c5503da049c11542ad8d62106c326862f0bfe08ec02482ad182a19c202dc43f08761a1c3a284bb039e016a3bfc4970a0219c2333c6670eef085435747618fee1b0202dc05b03da08aa3a4c65d08611d16093812b18a91d0e4988b0d143d07de0c5821903ed15a62b486c08b6b03ec44b4551876a30320efc1df01ce080a22bcb5309f62efa118c28b0462091a187c0710b410bbe03b85510a9e0bbc18740a388b2115c56d40038c36187c5528b64800305742da85a900aa000400180a28e0b12c4344465581ca28da2a0c667092e150421a862d043a1952381c21510dd0eae5f083aa877f03941df46f98972125c273468b892e13aa190c32116e9194e51d8b948c7b04ac093802c8bd303942f481f8880f071c203463b890629bc60d440b936a26bc20589a08c5702f40558b9714b917de0aa81570056005413245eb896217aa056c26d015917b6455819b13550e6634582190e3904a60948398815702f4055448b89162e9a2f5c53b177915862928a8485fb0f1c17e41b98ad62baa06ac26d01a9006e0dc801a89c312943ce4307894e0c1a20ac17704490efe1088a7885df0324063855084c718f45f8413789320bbc20a83f5010e18b45ab83bf026e098c270454d887218aa288c0670b2513a60378077116d135624980e503122f6223ec061098e2b4217ec4c70a92098420c8c3905fa05345468339016a0df221bc1e7172e02ba217c1ad03562712214c8d711a206a447041a1890e061c0e381a08843247c07c88aa8027003c00980ea883b01fc59543fd86120c043b043f98a52106c20e855b0a821c621fbc49508762ec21f2c52514d20eb21dfc499096a0c9421b84e6875f2c2c5e882288747275c450819f134d0e2e29f8b4e862308640c583ae85ef03cc4ae42ef896a29c2173c52515f10b6625284d48563149c158427d81de03b4441426995ca1962133c1cf1135094624a8408848b031c489414b80c211f45e040ad845a007c2f88b2304a1006e03e8c068033039c0ef8bc4800f0b6400c82e70032001c2d78bb5058a006c003801900ca012c005858d0b5e02b416c83f307f22c640a088550296052459e826705dd052e0a0850b0a060a3406d8aad0aba0cd408e83c7074502b60038019176a0b142d782d90446006e419806b0f9900660038019012608dc23a846505a22c2442b806d0f99006600d82d9012608dc00c83e30fd1006600c82d9076e00762328503044228b200cc0070b5e006200dc2d9000e01945d08b3c80332e143e3806d1061) (ReplayFast.packedGroup 6 0x2e8c10f810b04d6058403885a080af16bc2c6811c803f166c00f85a50be21572002c36b000a164c2d485f500ae035447445d9916203e4492455d845a29dc12a4541924e03e4459451380f2122602d83b68273144c09c42eb86b22142167c2eb0f75092e12582ce880f0d7416b4077818201da1ffc48907fd0c860618686817712e419040af817602ba1d9c487080d0a862418c36838711b40e140c98182032211ac2a104690c5e25c831683cf05e409f40ad8f1a0c043be407f911a066c4ac407980f22db403c80dd015a01e40f3839303da016c03f85590a810d86011858c83cf01e410f81e700f203742ae81e70f6601e20f3cbf7179a1f2204cc11b0132005a0ddc2dd0ca502b65dd83a5051a130a03ccb0d00f216bc3e6407980f21f443e683b3099602b43df83b30f2102b61468b37074a036c3e040798f9a16bc3e987cd0fa20ecc04083950726152c03c854102ea10a450c893113ea27944b888f100da030c0b48b830b5217640f340798fa61f341d983950726132c5b5807905ba0f1c08e81bb06c2056449889f513ca23c450980ad14151f4e3e685af07661f22056c0c300d602b23e8cc670ace1f3402d8b8f0456036c1d2828d05122ba40258b0b179e0a8c24f847e8f830f1c3e081148f9f016c1d240d781ae2eb23e6cb0d0f9915765dd84c2887b14ac21e855c8f9b0ecc31f47cb956a29d41448af315bd1f26089835d02311f1e27f8bfa8f8b24ac4f781e512950ece1d98a228f870f1c51147c1878e02cc1b08b3507491efe06d8bbb0a81194e45e893111e2253c3298ac28f7701fc630451188ba159c04e447588ea11b417c416182c214421b1c35b06c6046a22ec56b08b918ae2b581fd14da1462139c8e704e62392046c93113ea27944a78971011a18aa16bca1b165e279a125c49b05120b5c125439987321d4a08bca4f022d1ee64b7892f01da265a3dbcae904111e065d587808f47264449480f911691dde0ef80a48c83230c43d80f31191162e57482048b03266445e80ef12e10f9e148864080f30a341f38b3680db01b403c88d889fb1edc2c5407180e21dda026c581009a2a9c1cd83a1189a04bc5ff80d109f910862108986827b04f43d147b79452143c57e44db911203e447e415f82ca057c4d0407580ea136a30bc0fd0c2d1eb606080bb11f91e2e06080c7122d18fe4b8893101e622f22c0c04d15f501be0be879c809b01bc5ad804c873b23044ce80f9126901be03787ac827b1ebc07c87aa80df0f141ce84cb027a18fc630406980d201bc43e43b3820a08aa1cec3b3073a156402681050e910ece29f858100b60ecc1dc878a8f4f03e4450478b809a04145fb4749975608aa1cec04d0a7e16041ce83b300b62eac2a043b380b612fa1cec04d073a04f458f439d873a016c1d98bf68dcb264c45b80f912550e76082804d878a013216bc2cf093e126c16b82a1048d013602684cb027a318431f839a85e302e4061894280f70a7c5d7404d873614fc09e804d0bde1b9403d805b0b020bc40f682890e910bc61cd805b073614fc2c083b7073a0bc45e74541876e130a217c7a30a8210bc07687a6873b0e6c29f8581022603441ce8289159e1d261db8bce8dcb0e6c29f804d00b6160425fc3b716650e8e1d186b080eb01d43724473897e11cc3e946fb81e603d445544d18b5e044a239c4bf01da03e444643fd92a62504268894a87bf1d2437d433793c227244f7894b016e23b20f9c90d137e079449f40b780d60002026c3c5076a04f40f984730f162c24026800b044e044c06e80b683e711cc26583df073604f402d83370c7e0ecc5808a07140225c450c81f307f91ece2ac84c28f63266450080f112e11ebe45088c109a222da3d5c7ab122111ce23987ad878a0e6a3d5c93509a224aa239cb0d08e5130e50c89e509a2289219bc28d066d11ce23983c5076a1e42239c3c500b6130c148853f0b0211cc10f855d0a0e1ea610482168f4f244426889348f4b264c49580ed12d51e863d089988f2324c44cc80ed12e110be2a087a301da24aa214c42f08521e444ec47a394aa25f23cccae90579000605e800085932f0c164478b8f161e6445380ef12c51e660788798838711dc0e14791836226e2362c6c306121b121d0c02500420e82288c5110f22268c0b389d08f43217c47f80ef10fd1e7606e81ee8f3705fc03e479981fa222a3c5c983112603dc4aa477b910e03e447d442f885e10a23b8c7710f161dc4180877a8f031e643c089068f33256c07e80fb10fd1e0644f88928eaf1d5c3c047419726046a0d5c1ab0e811e4e0688b928ee72b7c28c442b8ee610aa3c0c78111ea02f448145118f2214423b9c0750ee510ae3b9807900e22242212c42b085a10943cd407b879601ea3a4c0750e911bee37d87488eaf03043ab46fb80f21bea3c8c16b02c605a40b089a88a2314440b0c15916be0582288c16502da269202cc511157601620b8c1710059091606180c513e101de065824480e701cc03b889689d313a403988968a47148c3a047818186030405c89368eff1dfc50e8273141d1dfe13d826f142d1dde033807311a91dce3b9806f00ee22723b9c88f00e625e23b0ca8d1495136e26d88cb00ce223a3acc7590ec201cc03688748ec3224403388cc8eb301bc03b806910f11a8e06186a28eaf031c05d88f68e932c5c42d88d48a47)))) (q (q (ReplayFast.packedGroup 6 0xe2c39b83c5187a15ec19e83c50af6120c0268211025e0fb417f8739160a198431084d308461cd20d7c6b7010a0b941c5871b187a0f142bd833d0af61c6438a824f09060fc40d7851d186218a45a041af8d2e10d427881af14110b9635b808507160f140978665094212f426282e50e9a147434487470e5a0a641f884910ae90b96108804d09060fb417f82e50a3a15bc33086590c42189c269842314721caa172c2e50cb20fca172c62714721cba0c6c24f095a14f41f882990b92186c30c86010c6a183c17282e1060e18c41a58351099e0c0c2138bb3068a2fb42d4818d00a90bee2418560841f28e4544820e810b0bec233876b0f2e08443ca80850f120a640728af688cf1cec23387670f06084404344678906119c543875e88cf0844043872888cb13d415e446181e2266a22fc65d0b9111466258714889f085c11342fb85f61d3c39887550532129c54042fb8d66111417d86ba888b084435742fb8a4a0bec32c84450b221b021e5c3cb1721110651c8a890cc62c0a21ec45f075910d614c8642884b085410185070af910662588c4e88130edc5ef440784f6257a15ec0e50bd2116c53d42bb843228bc0fb40858cb22d0a01dc0510096021415e82bb093200ec16843ff85662b3213ec27d0fd50fde07f85b4837f003453281be87e708445a143e7889e15ca1eec3b517a21e82103c3dd12e5067e103819e81af035c4be42cf859e2802103c207112a03ec44043df8e820462179c4b907be0bcc27743df88d211c427343878b5a23ba1c0c53b148100064ed894911c627b400089c683cb2d8c549416d940a247c4f5894702da07921bec4c30e7d0dce2638ae9037d05fe4ca817f12d90b7e06486c71209024e049823705bd010e0ca804286bb00a4010833486570e1c1c086ee8643157c4ab4309912e0f4445b42018402266a019c03318d50be62ab85550a310ade1c086f082ff03bc45c4085810a0ada03dc17f14ae01ec0ea42b7976a2ba415b42eb8432191a07ec99901fa22f2167c99901f624c2164c20d0d9106460c88b288573129453d4291879a2882139c46908e213aa098c093046e20944168b730261082623b851714da0822138c5af009e2ed401d82f88497212c2c687b88477101c169803e84731dec49d41e992e622fc079893282d724844b380f31159058e25c868a82bb05ac0b1815d133d070e24e8a3c836b11b4232846109cd06ae139827704da23aa0bdc4bb1841056e148828d09d90556049827704da213a04fc499013d01c602d8071076e21a2068c2d309cd01c602d807104422c341db80d10b5e2fda068c3b70f922eac5fb40bb81ca0eaa056c0bb08d220fa04fc2d309d5021e54185990ae101c604f815b0726150c068807104160dfc0aa84ed05fe021c58186610bfa1bd405686d482ab027c0ad83930a860344038805b077a0e542a5801f04160dfc22084350ab22d2c20d874313ca27d44d8816901860c840bd85db02ea05542e98065157d027e0ad83930a860344038805b06fe027a0cec1ad06e5056e06884990c5a210c105837f033a06ac276850105fe021c58186610dee1b8433c849102b506ae068839507261564220849900b606ac27584bf005a020411541ab865631520bdc9f513ca27340bd81e90bae17742e2813103360ffc45e82390b5e00b4042808107be16720cec05b0d7d021e32b8aee80e3021c295849500e22e3421e415b830e2fb2068c01f0d7502b611d8b46813f1b7432886fe80e30fdc295819d15be2b9a00fc071015a2e1c1f983f5099608741108c6318321094068809307e60fd42658347104a20f440b8c1910ba059c063809f0a460c2400f82eb10d903462658c63051a142c28a83a501a217c40e18271059e0df2056c0ad0b4211e403884cb00b617c43e185670af20f1c1da829f02b61142056c5a108ce0d6c05680710996016c2f785f0815b16842338b0d036a0d7423c80710442016c1f3849b06fe092c3d184cb035602b423d877082c3058448b41b5899601c42d0805b0be208542b3846706b615dc586898d0af208841ae8479076a06d43e582b905920f9e5d584d085730a2415c824702b6004c3e442c985a600fc23941b586b20d6c1a9829107ce10242608419057206d4164440982fe0f9c22685490ee610222f6c4c1007d119e511846700e216bc58682210a2317b44cd44678b4215dc038822102361f241b183570a210a8e1518062815b119c05683050ee917c62ff82fd0749168603882210b42302408883b7161a1e422f6c93301f222fa2d2c3b70f211686604835d00e208840898b5b00e208845d5855d876e2fda294c5ed01f21952289c529074911e62658071051a2d9c11084790a26016c1d28027078e022408d806103a9144e03884cb051a2d9c1db87c288f30a3406887cf06ba3022233c30901590ff643381a9035a234a06dc9d312820794488407180e20ff406d8513177510be49188af01e625a217bc2f71221101e233847905a90ff6038851317760374115417b82d21ac20b0c0f91149035e3d3891081ab262c16d898e817305ec56f407991062b0c44440718a2601c403c828d074a03745d1822a80e3101c2898079068e0b5c03883fd171e035c2c687ab01722b0c2d8842f1746087c085826b02c2164c03687c480e30b5c3d7807907fa144c1a38b0d0f5602e456185b7027a) (q (ReplayFast.packedGroup 6 0x4bc02e82ff063e0c5418c81ed00a208ac0e284d9161e0f84042405d8d6e002c1e1812f05ba04a41f683eb07be0e5c58683bb00be017415481ed005a08ac0ac81c514c61b94239827d00e604341d6875708b2101c163404780060b7439e868f03e21d44023875280c30f0c097801900c211f45e4814d01d2026412e87608177002c16e800303e202ec28e86490d1e011e28e84830ada198431083b309521474241856d0cc218842e885cf0c9210b41098187038e014c61284d7008e0c2c3018abb0b462e5410d81b2817728ac3a9400b80161adc61e86b70006002c1e2838b09fa03941e284fd01d20e2c09780cf01760fb2067c12f078a163c1948b2717fe0f7c17e80cf045503961e2812f159602ee3c98c4117fe008c115400b80161d54005873b0016312c3744087832a0cc2005c00b08821cca005c00b0426021a005c00b00061ca4581853b0cb2189c1d480e1178a075c29283a68017002c340862f0dd5002e00587290c5e19da005cc4b0d65002602780510b5e002c01082c080071adc004800301760f0c0978ac700b604b4028865b0d8502ee00183cb0006002435b83c3025e2b1c05d831d092e12e43de8c1307da30140e28b0d01ca083439381478c72186c2e78be481cb03941d4819f0c3e082c55281f70ce102ee35d83c3025e2b1c0a380bb0e4d051e1e1812f158e129421f80bb0e4504b61d0812c810b2fdc5ad858080071adc0018085078a15ec38c838b0e2a1c5c29e824f05560e0c38e408580061b3c001800900b602143af8c5d0ed10216001845080a7121c0e381870345000e00486b700a6000c1e2858f0d75000e1e2857b187a013419e8003078a04bc1f484630762082c157872080a7002435b8085028e016c02986f3162a1bac2e486190c1a1c3c3898c2d184e0e0c29b8c1080a702140a3805b00a61b7c25780e50b920a6430d86ed0dde0c9c290820d03121b4c14a890e80a702140a3805b0a7604bc07283a90c361864300860d0d76125c25d8c2d039e309c54583271826301420d828f03c62db40c0820b05fe0cbc55c818b095e0a6417082e300a62aac08d818507b617a411c84f50d7a0d242a9418b94d61b420a3c1470dd6129c0014147828e1294001c0e50b920a6400141478bce1b7a05dc20d055d0216338808501760ec4558886f09362c5410586eb0966062c07285c90532186c14a8637091a1c0205dc18b0dd612cc2e48a890176082c2f1872703ba1c0205dc0e50e4e2efc27d84d4810b0214437820b0432062c05d82190c3a1b7a042c085096208640a3820b0bc607640c681db0a66300a0edc05b07b21bba0c6c05b096208640c5818d0a6616220c6c2b10f1d051e0a384b10432062c0c683d903e906365f1876e828f039410c818b075502162708085028e1a0427080e514f619da0a3c1470762062c24d84870e02083c3754147956203940c6820b10dd021602d8147010a1aa434f830114d502162708085052e18e430d8a890bfa19bc0ed830109162a5414386ac83b7306c350414789c2076c106818b0e4e12140a341db89c207642428219031603940fd84f317b1076610c80e50bd61c8a0c6c2bb0432062c2f583ab0f09051e0728456810b10fc34e400980121c7c04286b7189a002404286b7028e1d540c6831d0e9e12945e9872501ca18e414b8002834330ac1fb8420831b01841e18a73054a0a9c0978c330b7602620a5c8bd140203fc498414780121cec3aa868d0143086407285ea80131adc0428c4d010a002435b808b863a0f0c0978b4501160eea048c31d078604bc1f6812918aa0bca045c317178e214c21985af04c50026048875101221adc04283c3025e00240458bd30d32084c18a82dd05521494241856f0cbe182433086210b9e12a41f6837f067e0d0c0508187038e0ecc0d084d702ce09dc521895e8117084c3ae8525090615bc32c8627011630cc0708bd681171494241856f0cc2173c3ae8c250d31002639e812f078600245e98c3304822e4c06782110e4e0fcc4178189009219840e285cf17950026108812f09060f0c347818b0a4a0fcc32f86590c12183c3138a4901ca2f5c1f281f90e4e0a7414d84f903b2076c18a800907da16cc1bf8343067e022c11b834f049a2abc62985af05a5024604286b7028e1c6c09783c3029601845e98c33023602445c980210776092a0a5c5df0d11051e35b8085028e1c5c09784a50786052c31d4147828e1ada0a5c46114f5051e252843f090608441a682dd07e6196431386850c722c4209bc6610c6a128c211840f081a051c126814a810b1adc04284b7010a1adc09b8217177104de09b818d0e3d083e1f78434831b04dc3aa818d0f0e1aac14c820d0621063629d818d0b922a243378b070d190636353820d148104de09b818d041e1d943b68a390a3a2a243318584841f083c3af862f0d25083e2558ae316361d8a0c6c20f03190a5627b84fb0879083e1088087041e1e14350851d031608641df420f842214ec5718a410d4904de04286af026e06361078732826f0acc342818d026e14e414a42b3841e08441c08682852b084452041f58a76290434d418d842208643948723091e0a540c682b316aa07d20d7c02d155a15320c6c21107fd021635b8085035e1c7c3a783c5071615ec39d8731031a1d2c618845f0c6506360c6879e835f1adc04281af0e2e) (ReplayFast.packedGroup 6 0x272a010c0a9014e00845d0405f8a86017a031c2030a1e08140ca8a8f023a03ec031414782d60b343208169006631ac018888a828b2ba455541378ad6142401b413584b210e431e412d97fa1792094c54904c9048e2b58bf28193024c22e823a817f032405f4121817a10da07ec22d047903ee5ae81df002e0ce4628409789fe14141bb40298152009c014844b088e025a065c27904de2842063caf50f3902fe36382df017e23d2061c5af023501de03b80cb0185009653080c705aa009411940f784ae01f2048c445012103ce1468ba2818f27a415182d4806f00dc07640c392fe030c063890481e305940b388da81db16ec58980b501d503961ca83930059038e1fa85ec81c31b0434886b2819f0d6c1a9809c81631adc05880bb060a2f9c1eb40bb8e1e1d3421d8a3281631adc37586e70876147c27140438086005a056c3af026a070a051c17314c902860de808106622ba40df4099802609941408a6104760704049408b8cf219d433d86150cf9021e4e089f903622372030c3f5007d017e05480a7161a02c2026c2810669011e57a8ba48073020c3cc400b922e258407988a48013259437d891e80071ad4005800300b61af2001c00300be0e1429b8009148a0aac12786b88013000c005805b079e0e6c1c280090521000e00580090d6e000c023886f0bc600e436886e300b62b743734039853231242b4400b801200e400586df0de20134377859901322c12026c7f705f61bb2005c0390012002c02686e900c21c1c29e824f056e0aaa030c4bd0a8a2d642cf87110e1a0c14326404d80720024005805f1472186c54486210cc6013404386bc809b1fdc35d853f009a0a845a0841b0a36156a02fc0090d65014e0e7804f842e089201cc00900160f3c1e683cf181100261e586b5009e00e41e786c1015a159c004820b00a612e4606857d0bc613fc28183b5175230044218a9903a2074c5748bf105162e7c5b08ad480a700e4105853b00a62b941c2862307aa0f4c07882ff057229ec1d482c9096218645ae81df0cf6183c54686110289002601c804f0d8202b42b3853b079e002425c849715ca182c311805f10860e6c19581d310ca0f545268bf1117208dc07c834080bf14ec57286230b9a125c25c805f070a033c1e9851b09ea0bfc2be82bd02c6085436181c50175017e29d808b0db5002601c804f0d8202b429d83cf05ba2b94311864f00a60e141ea83d300120aa402f80610d92119417740618a42028202fc49f053e08540dc839b183e246407682b90e0a29ea004c0390d8214ec02780ad15ca188c029838507aa048409183d30bf617341e7800900c2069c05184a500bd028e36486d90312051c57f8ad90349002629d8ae50c460e141ea8121024617ec2e68a9f042a2d74004814301461b64627804901762bfc2588ad91131028e23d8a470dad014e29d874d094a0ae402980e1153e085410186fd03ae149c05140cf8c46193c1e9854f05fe106c37c40a18a760e14572864f0a9e188c1e9827b08460282056c0390d8214ec02780ad019e0e14571809115ca188c1ea80f1057229ec57684b104ce19fa067c2130e2102b601c804f0d82021c29d871104d202b2043c385079e021a050c53b15ca188c1ea8121094a306c15c8a810cd6038c14d860f04a5022e024849315ca29ac56085cd05fe19a42758583038a116c0d14087873630ea030c061010e028433d40878eb6106434a4061879e129460d866f0b2e014c61a805f887e1b12029c43f0d95013e01c804f00a6017c24c805b042e210c54c831b03a61d140f6822680bf0f3c2b5849909720a7c02d8209108611fc0e9819500961022029c6b50d82016c29d80610072014c02d84a5183619b431082b9087e2a040708453010e017c366408791362a3c5e281c5043a141c2878c6905b1014e02d853b00a601865768ae50cb202b4386405380b6018402d83cf076e0ae40708053041603dc07a8c1f040a1ec4043887e80a7306c33785970cda173c31d867f056e014c07783d480c30184045867f042219ca045c67f0c7619ea030c53b0962160c33586690cde18242f085950b2e01845788b3f0d9a0adc1ea80f101f60bac27a840080c314ec25885830cde165c335860900c21b3415b8587163a0f5427a853480c314ec258839e809f1b0401c8061009e016c1e783b90132022c10b8a008117099c004808b0be61a72045c7230962026404586f0809f016c02740bb97b6116c627404f80721b0403083cf0772033c10b804f01222802027c0bb1616013c16740cf879e0ee4133800901761b7433f8a91052e12c42498049030e186c3da8636817714ec51188bd15ca196405680fd01ee04144b840ad87ce0e7a004ca511616002204cc2130de1024610686cc80e7279c4e789f711e602dc4a8406180b61b0403086ed0072129403982130da6022e54b839e80e713343bc40618d820184576870d05ce1b62030c4a500be313c36e405f842618ea023c047042a000a027c04f1886014201cc6b7008e000c097805b042a1c0c60f8039025a0682023c6b700163134023405d897216bc4298270808f1afc35a86b70016022c515873d00ba1adc00583c30e261c3c28e853700be2d0402381370e11017e00580030d6e018405d405d8d6e002c1e1805d0122074c056405d8e1e14945a086610cb2188431386b70016))) (q (q (ReplayFast.packedGroup 6 0xedc04640418286110c0c1400b8016278201dc0d3045500e61008c5f144500ce1f68c5f07d100761e88c0f12d900661ae80a8802b1e2c092400792ae035446740018002005408082270006001c3a4822b03a202cc556801d0066085424b8a4f016a03ac02086b700320ab416a8289040100ce0808a4f0ab900760e88032802b001c0018015003a07440e98039024e08842be8097174a1f1a01cc01d039e074400a80070002000c113811b007a310410a8b790072010c01d831d0825010e25c805b092e159c1af8355050610741768261036a1be409c84490a5a146201dc0150006001c00e81cf1882125c3e38317154500e61ba80df01ed00760008225002a125c001882f000e08ac09380530676016c10a812b0b1a0ed424b80530676040c4298013005a04b400e809f01e60dd2016c4970ace152425a8060803b04b41328325013d0056003800100060054016835f06aa0a0c00e81d1039e074c5568ab701ca063c113811b09720ba41768217036a048c31584950a5d00b60038003003a073c0e9802d025e315c5a28317077500b60038c08804b248c45780ff13f5007600a8003045608940b3882f024e056c1d24015800e0004001837516f2037c00a812f003a2e6c1de80250442052a012c003000e15940008b7901be0dd400a812f0256040c00e822f077a2e6c04b8347009e0644012813304a22a6c2768c29050206ec5c540258002001c001837516f2037c00a8103025e00741de8082803b000c003837500022de406f80150256126400e81d104fe295c156861301a10076003800100060dd45bc80df002a040c4298499025e013c0c883b7003a058c2fb854d0559007607d89f2802b08ac0e78c4104ae2ab2003c001020a000c00a80070e920f0400cc3b517ed001e0008105044e006410a85bb0456073c0e8814f000600040888105004a0d8c1a9810f0e9208ac0e881d300322de400e8227042a16ec3228567000e02742bb8bf6800f1d5c0498141000e05542d3859b0b8a04c2012c0010222043c00181050e9208ac0e881d300322de400e87570552089c10a85bb0c8a073c1e084cb01be00b41358259064a294c35b84810eb21b940af830d0a522b5a00ec49906b2037c13f8a57055a034200cc001020a000c1e087490aba00565bc8000800b09b40024001800600040e881cf03a600542d78019044204bc093810b020e18f4031825901a6011424b85e3181a15f41da8bc70f8e0ab40124019802a16bc23980030002073c0e98015149e029c3038c3e802b00040e981cf000600540938019000200540978221003a1544000801d17a20054093812f044200e43bb83b9029500e609780910b8d00760008015044200ec21280d309ca0024000801500761094272822101a6303400e8567093200e426f80430212280a021c4e502d900ee0008015024e04bc11081d10076010c0228205076e0ab459d404581220022021c001002a08840e9858b012204bc0e783b7010e19c201dc0d3002b00040e88003002a0f0408a8033865a104a00cca5304b205c200ac001002a2f440a68112802b00040e880030232044c11387c90166293c1b3836f055a00542b384250d6e31645b785770a320f8c5318472802b00040e88003022602cc15681d3005a04641b68a4f016a1f2411382170326082453f8015047e010a00ac56b093225ec26f829305961e42000c22b0002042c06985af03d1000611584cb00022c2c00a80d3028d0056000822b025e0ed2005c9df11b2277416d895c800308ac00c84970256049c00080330016126c0568163002a0034192833102ea091c6148b88806730b40f2832502e9002e001822b0032125c0058c2d026a05ea005c22b0256006424b80010076034c0b78843024e132c0568163002a0afc19282ad035e05d4132815903d2034c084842f00160bdc022807f017a023c05580330b6e21f40d5830e807705141628162800308ac00c80d30ace04ac09384cb0002319c24d814715d20cc401d800f001a050c05c8b9f09ba2f3a000c22b01a600040f4800304560064000811d084a08942bb8567068e0cc416282cb07c61a2c2368371141a2854479897305b6286a000c0190006151c115842500b606f40698843000210bc17b839907fa1a3c62e8682800308ac0848019025e109402d86b7044a15dc069811f06620b14165800d0d16070c0a184a1037a000c2a3833700da00041cc83a3066e01b400081bd0006151c0f980db035228cc3404053812e056c289401984560064085816514450066112822b025601740a8816b0456049c02e801902ca132c0a34019844a029400c809508d61ea200cc0a5016e00640294147828e228a0b5c145042e2ba42b58193007612d40ab40b7814a0044056c0b7029d01760b28003015a0f1c08e8a4f00ba18fa056c165015a05ac08e8a4f07f102b6001822b044a0594097812b024e132c0b5811d016a085c2b581930f6e08245858ae9066229fc01d8499015a00bc05c84dd05a228fc0ac8429070e278a05cc0b909d905ae11581650212020a05cc183055902b628380b9015a09d42764167825e01c43a28562808b059c022819b18d6231a0b3c873006622120b2c22b025e0eda0b1c4eb09da12d460e414d949e11ca05bc54d02ad020e4a789cd13ea279405b88f08073020c01c8bd481f723bc4f1894d016e) (ReplayFast.packedGroup 6 0x159c52d85bb03ce02fc5fb80d70aee0ed401680cd02f60ff43418c5b002a00fc04c85410a521b9415f84dd0022057413681c8802b000c1e483c7001f14c4070400980020014082836114b60072002c00307820004007821f0032001410182050a0e11ac5168044800b0064000800f043e00142728008801f0014006c01908e500160018001002a0204002800d072607b2006c01f0002000c1e08015043e2c2c00280d914ce144c111815b078e0f240264005802a020400080030782087c2c582230662003408485af03c6001402d81eb012202840a783b7123627044fc89fd11ba25144ea80c5002d001600080150662000c10f8223001e2c2c084811f078e007c533849f09fe1414202837918be001400183c707820f24058401f8002005400183c1043e00640224015803e016c00a401f80060f040008015018e007c01182150b15007e00a801900060f0400084d101660d9c1b7802303de012c0be83e304521adc3c8856718be15dc5b785188037008c028401580320054001401996da000200bc06b0ccd00561e085a48027152407140118bb2262a005cbcd158a2942003c14916dd001627684eb050a12d41324001801600040018347000e00641e7812f0022159c02d801716f2007c5d5821517ee0ec42bb85790b76004c1218015000a0e341c883e1039a113400d80b516fa0d5c2e0401b8dca13a43ab803d023631040cb807d05ba06dc0ac877f0b26257c2d8804900f10016000801100b6002c0038019025e005c5bc8003003e08545d58bf70b76191400a83b1002615dc2bc8243049226242b383cf0a8e0fb4312801b016a043407581e1005e0dc40024015883e3062002c45500ee0d1c00281a7039607345a8826b02a6311403485410bb2005411685bd0b7e17d455d836b04aa0154078840a800b022403b83990bfe07542ea833302b201a42a085d905ba001200dc013007a046c1ba80ed05d20a040944017822e11cc3c883b117a1004600c812f079e001c0058001000600445bc801f17562fdc010838f071a0e441f08217039a1b940fe81ff01ce03a41dd82a909d2005c0868b7d164a0d5c3158c0b0a5e0fec11a801b080600942a080fd0bb100964c780fd1315006e274877f073a0c2c30285f90b8600544c086a31215005e27487570236310400d807d0f360b740ac81770276257c00b825b0efd00860978b790a8e0fb43128089004215ac0fe81ff14da039c07483bb062a0c8c15a82c30c9605c40e6847f02ee04ec264854904be105a010c12f089d007e0978bab003b00842104011803204bc003800b022e004200cc0070016000c00e81270256088400c802500b615fc1da8a670a0e007c0808202804b001c6044019803a034c005822100060d1c013810102062eac01284e50031009e00e800701a607a40018547003a002c11080d3008a016c00381270256105400f8107023e07140008029004e2bd462380b08053101424f8914804f001c001800b003a08840698045082a151c02d81270256007c083811f00020ed416280b10d7a01ec27289fe803f025c02387c6803b001c00e801f0a21008630b889701fe242a00fc00b000e00745d58206803b293c218401993d6237c4a388ab123e019c0188ac30b7216dc2ee85ab0e16172c4d5816f1385004623980350231001e0218053042a002c110805b00060f1c1e080010a8e0d1c35b8011000e043c08887490b761d5c322801901122d9c5b48a59165a09ac2ff8b5102a602c4034816102be2af401d401980060f0400580530442151c021805b042a1adc0088001000e1d245fb83b50aee159c1e38093019e1b9405883d1117203e449640078ace000c1a3804108e60f742bb8a630b5e211416583e302261f245b787a506e2007400340118086014c005822100b6159c00183c7078200041a38a4f01522c3400c8b79014e00840138c59022605fc008813f0aee006c014801e80a7010c02d8003078e0f040008547044e013608f80b08087000c1e0800b0086088408280d3008b0edc022404380060f041db804116f21d245fb40418f2200842c0403b815e136a00fc32109020c240af80ef127a1754090400b8086016c115812f00822bd40018225003e018401d812b023e00042a3805d0016311c08181e8808308ac097800300861adc030803b00020d1c02682dd0082014c080810306ea095c31e8159141224cc47989e712a227dc45f8a2105e206b4090838900b1014e00180010456010c030804d008200ec0f44041844a085402d85670256015c2d78b0b06622ba41b9849f001a0f8c52f815700a6317c189849b008218f2029c49f0ace0bd423a83710aee14b45b08a9c809b014c115812f0006010c112821500c200ec095800100c607a408081030b760dd4026807308220b5a031c22b025e018401d86130b5e282449988f312e6279c4fb8a21048a01ac0d68b8302d22aec5118bb7108a286a029c0610086089402d803b045604bc08f80010006151c02e800b03d2040c4f389f702d2014a005c2150ace04ac09783470c26015c2d78b0b06622ba424f800d07c60dcc52f868902ae10a441383fd0aee2114165837100150186021822b0006151c000811f025e016c1e380b080bb02ec35b4053941223cc0ce88be808708ac021804f825e3022022c93112e203d4500404384560414084803b025e)) (q (ReplayFast.packedGroup 4 0x41b08006801f00240638000801300040028009001e296c288400f801a002600280330b5e000c00280010072001c2c68bab14a22f3403280230a96150c2448137006e29b4061822901360024007836905f20df2007c00300020d1c4cc8bf901820042003c119000b003c0018007000a04140008a5b0782157410a801c801f001400380e901ce000c2b5810f020a000452d83c1068e16345d58a51179a01940118a7d0452152c2a1807101360dec05f8009001e155c1b2801198b2287c4cc8a1901962aca007c005020a316400183c106f9002643584ed04e6126417c823105a1001e0018007000a04140008a5b0782016c10b822909121e02003c0030782001c0008005020a296c5c7858d0012000400183c1000a296c082800701ba0e945c7858d05120a341ad83530452085c5fb85770af203241da4009843a0072003c009042e159c000821d00060014082811106c2296c5fb85770af2001c2dd81bd00260332003c009042e00040028a5b00060f041e3810502220d840088bf70af215dc08786b7000e087406b85670b76003c286803f01460ff4045400f800600041e483c1078e0014082836114b6043c004821717ee15dc35b80070ace003c04e401180060014082810f07821adc0038009042e125c2658001078e04441b0821d00ea) (ReplayFast.packedGroup 3 0xa000c000805b009d00060018001043e088c06c81ef02f2066400380051445001e001800101b207bc0158b0b17460b2c0008b6d000a2b4a001c00d001202140018009000a000400385af00160462006c001000a0024001800d0762003c5868510801f016c00d400d80060024000800780b6031a001c003000a001c02f8009071e01c41678007000600241c783b6800f002400380110109001e0088009000201bc00783e1000e2db41e780dd164207bc0bc83bb05520034086813d08560e74372827b18b61eb423740118b5e001e0048007010a001c000800900de003c5908b6d07c213b409e86ba800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15513 : (runProg 6 (evenMask 217) (s15513,get4 s15513 0) p15513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h27 h45 h46 h47 h64 h78 h79 h86 h90 h91 h95 h96 h106 h109 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u2 := (R (R (R (R Z4253 u26 26) u27 27) u90 90) u91 91)
  have u66 := (R (R (R (R Z4254 u26 26) u27 27) u90 90) u91 91)
  have u3 := (R (R (R (R Z4255 u26 26) u27 27) u90 90) u91 91)
  have u67 := (R (R (R (R Z4256 u26 26) u27 27) u90 90) u91 91)
  have u14 := (R (R (R (R (R Z4784 u26 26) u27 27) u78 78) u90 90) u91 91)
  have u22 := (R (R (R (R (R Z5073 u26 26) u27 27) u86 86) u90 90) u91 91)
  have u42 := (R (R (R (R (R Z5317 u26 26) u27 27) u90 90) u91 91) u106 106)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have good : Claims4 f s15513 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6282 u47 47),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1495 u95 95),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2585,Z3684⟩,⟨⟨(R u68 Z371 68),(R Z6745 u47 47),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u68 Z1851 68),Z2753,(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u79 Z732 79),(R (R Z7067 u64 64) u128 128),(R u79 Z732 79),(R u79 Z732 79)⟩,Z2033,(R u121 Z2931 121),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨(R u68 Z1016 68),(R (R Z7443 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u42 Z2243 42),(R Z3208 u128 128),Z5720⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6382,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1646 96),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2670,Z3756⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R (R Z6828 u64 64) u128 128),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,(R u117 Z1903 117),Z2806,Z5259⟩,⟨⟨(R u14 Z771 14),(R (R Z7141 u46 46) u95 95),(R u14 Z771 14),(R u14 Z771 14)⟩,Z2066,(R u57 (R u42 Z2949 42) 57),(R (R Z5443 u27 27) u91 91)⟩,⟨⟨(R u22 Z1098 22),(R (R Z7500 u64 64) u128 128),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R Z2292 u106 106),Z3355,Z5954⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z6566 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1744,Z2710,Z3823⟩,⟨⟨(R u4 Z557 4),(R (R Z6883 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1963,(R u117 Z2845 117),(R (R (R (R Z5326 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z7237 u64 64) u128 128),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,(R (R u42 (R Z2158 u41 41) 42) u46 46),(R u121 Z3027 121),(R (R Z5491 u27 27) u91 91)⟩,⟨⟨(R Z1180 u95 95),(R Z7593 u46 46),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u79 Z2434 79),Z3472,Z6042⟩⟩,⟨⟨⟨(R u79 Z327 79),(R Z6674 u46 46),(R u79 Z327 79),(R u79 Z327 79)⟩,Z1808,(R (R u53 Z2736 53) u61 61),Z3877⟩,⟨⟨Z599,(R (R Z7005 u46 46) u95 95),Z599,Z599⟩,(R Z1998 u47 47),Z2895,(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R u4 Z980 4),(R (R Z7352 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2224,Z3102,Z5535⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R (R Z7677 u64 64) u128 128),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2491,Z3591,Z6146⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6302,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R Z1499 u95 95),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2611,Z3696⟩,⟨⟨(R u68 Z379 68),(R (R Z6763 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u68 Z1859 68),(R u53 Z2758 53),(R (R Z5218 u27 27) u91 91)⟩,⟨⟨(R u79 Z738 79),(R Z7079 u47 47),(R u79 Z738 79),(R u79 Z738 79)⟩,Z2044,(R u121 Z2935 121),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,Z2259,(R (R Z3237 u47 47) u61 61),Z5724⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6430,(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2677,Z3763⟩,⟨⟨(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),(R Z6845 u47 47),(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106)⟩,Z1924,(R u53 Z2810 53),Z5267⟩,⟨⟨(R u79 Z791 79),(R Z7159 u46 46),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2071,(R u121 Z2973 121),(R (R Z5455 u27 27) u91 91)⟩,⟨⟨Z1134,Z7520,Z1134,Z1134⟩,(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),Z3385,Z5970⟩⟩,⟨⟨⟨(R u22 (R u14 Z248 14) 22),(R (R Z6626 u64 64) u128 128),(R u22 (R u14 Z248 14) 22),(R u22 (R u14 Z248 14) 22)⟩,(R (R Z1763 u66 66) u106 106),Z2716,Z3833⟩,⟨⟨(R u4 Z564 4),(R Z6928 u46 46),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1967,Z2857,(R (R Z5336 u26 26) u90 90)⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R (R Z7264 u64 64) u95 95) u128 128),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,Z2198,(R u121 Z3039 121),(R (R Z5500 u27 27) u91 91)⟩,⟨⟨(R Z1207 u32 32),(R (R Z7622 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u79 Z2446 79),Z3503,Z6074⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z1817 u67 67),(R u117 Z2740 117),Z3882⟩,⟨⟨(R u79 Z639 79),(R (R Z7015 u64 64) u128 128),(R u79 Z639 79),(R u79 Z639 79)⟩,Z2010,(R Z2907 u128 128),(R (R Z5371 u26 26) u90 90)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2230,(R u121 (R u117 Z3142 117) 121),Z5556⟩,⟨⟨(R (R Z1420 u26 26) u32 32),(R Z7693 u46 46),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,(R Z2503 u128 128),Z3596,(R (R Z6166 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6330,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u14 Z1510 14),(R Z7823 u46 46),(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2649,Z3727⟩,⟨⟨(R u65 Z415 65),Z6787,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u68 Z1864 68),(R u53 (R u22 Z2762 22) 53),Z5224⟩,⟨⟨(R u79 Z746 79),(R (R Z7117 u64 64) u128 128),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2056,(R u121 Z2939 121),(R (R Z5415 u26 26) u90 90)⟩,⟨⟨(R u117 Z1064 117),(R Z7475 u46 46),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2275,(R Z3263 u95 95),Z5744⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6470,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u65 Z1694 65),Z2691,Z3784⟩,⟨⟨Z523,(R (R Z6862 u64 64) u128 128),Z523,Z523⟩,(R Z1949 u46 46),(R u53 Z2821 53),(R (R (R (R Z5315 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2078,Z2999,(R (R Z5462 u27 27) u91 91)⟩,⟨⟨Z1146,(R (R (R Z7563 u46 46) u64 64) u128 128),Z1146,Z1146⟩,Z2388,Z3422,Z6006⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),(R (R Z6650 u64 64) u128 128),(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R Z280 u66 66) u78 78) u86 86)⟩,(R Z1787 u3 3),(R u53 Z2722 53),Z3860⟩,⟨⟨(R u68 Z581 68),(R Z6967 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1971,Z2878,(R (R Z5352 u26 26) u90 90)⟩,⟨⟨(R Z966 u67 67),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z966 u67 67),(R Z966 u67 67)⟩,(R (R Z2215 u41 41) u47 47),(R Z3075 u64 64),(R (R Z5505 u27 27) u91 91)⟩,⟨⟨(R u96 Z1226 96),Z7641,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2472,Z3540,(R (R Z6098 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z6710 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1827 4),(R u117 Z2744 117),(R (R (R (R Z5193 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R u14 Z655 14),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u14 Z655 14),(R u14 Z655 14)⟩,Z2022,(R u57 Z2914 57),(R (R Z5388 u26 26) u90 90)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2235,(R (R (R Z3181 u46 46) u61 61) u64 64),Z5657⟩,⟨⟨Z1447,(R (R Z7726 u64 64) u128 128),Z1447,Z1447⟩,(R u57 (R u53 Z2518 53) 57),Z3633,(R Z6218 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z6348 u64 64) u128 128),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1568,(R (R (R Z7839 u46 46) u64 64) u128 128),Z1568,Z1568⟩,Z2665,Z3737⟩,⟨⟨(R u65 Z424 65),Z6796,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u53 (R u45 Z1885 45) 53),(R u117 Z2782 117),Z5234⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z7132,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,Z2061,(R u121 Z2945 121),(R (R Z5426 u27 27) u91 91)⟩,⟨⟨(R u22 Z1087 22),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u22 Z1087 22),(R u22 Z1087 22)⟩,Z2287,Z3341,Z5838⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6514,(R u65 Z207 65),(R u65 Z207 65)⟩,(R u42 Z1726 42),Z2699,Z3800⟩,⟨⟨(R u4 Z548 4),(R (R Z6877 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1955,(R u117 Z2835 117),(R (R (R (R Z5322 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R u65 Z854 65),Z7197,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2123 121),(R u57 Z3010 57),(R (R Z5478 u27 27) u91 91)⟩,⟨⟨Z1161,(R Z7574 u46 46),Z1161,Z1161⟩,(R (R Z2398 u78 78) u109 109),Z3428,Z6022⟩⟩,⟨⟨⟨(R Z304 u3 3),(R Z6662 u47 47),(R Z304 u3 3),(R Z304 u3 3)⟩,Z1799,(R u53 Z2728 53),Z3873⟩,⟨⟨(R u68 Z589 68),(R (R Z6981 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1975,(R Z2884 u64 64),(R (R Z5359 u26 26) u90 90)⟩,⟨⟨Z970,(R (R Z7319 u64 64) u128 128),Z970,Z970⟩,Z2220,Z3098,Z5525⟩,⟨⟨(R u57 Z1253 57),(R (R Z7656 u46 46) u95 95),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2481,Z3583,Z6110⟩⟩,⟨⟨⟨(R u4 Z353 4),Z6725,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u4 Z1836 4),(R u117 Z2749 117),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R u14 Z663 14),Z7048,(R u14 Z663 14),(R u14 Z663 14)⟩,Z2027,(R u57 Z2922 57),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R u68 Z1010 68),Z7428,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2239,Z3204,Z5678⟩,⟨⟨(R Z1472 u61 61),(R (R Z7737 u46 46) u95 95),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u121 (R u117 Z2551 117) 121),Z3651,Z6250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6286,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1496 u95 95),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2600,Z3689⟩,⟨⟨(R u68 Z372 68),(R (R Z6747 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1853 68),(R u53 Z2755 53),(R (R Z5211 u27 27) u91 91)⟩,⟨⟨(R u79 Z733 79),Z7071,(R u79 Z733 79),(R u79 Z733 79)⟩,Z2036,(R u121 Z2932 121),(R (R Z5408 u26 26) u90 90)⟩,⟨⟨Z1018,(R Z7449 u46 46),Z1018,Z1018⟩,(R u42 Z2245 42),(R (R (R Z3232 u47 47) u61 61) u64 64),Z5721⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6394,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1649 96),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2671,Z3758⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),(R Z6835 u46 46),(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z487 u66 66) u78 78) u90 90)⟩,(R u117 Z1907 117),(R u53 Z2807 53),Z5263⟩,⟨⟨(R u14 Z773 14),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u14 Z773 14),(R u14 Z773 14)⟩,Z2067,(R u57 Z2951 57),(R (R Z5445 u27 27) u91 91)⟩,⟨⟨(R u22 Z1100 22),Z7501,(R u22 Z1100 22),(R u22 Z1100 22)⟩,Z2293,Z3357,Z5958⟩⟩,⟨⟨⟨Z225,(R (R Z6568 u64 64) u128 128),Z225,Z225⟩,(R (R Z1760 u66 66) u106 106),Z2713,Z3827⟩,⟨⟨(R u4 Z560 4),(R Z6897 u46 46),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1964,(R u117 Z2846 117),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R (R Z7247 u64 64) u128 128),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,(R (R u42 (R Z2159 u41 41) 42) u46 46),(R u121 Z3028 121),(R (R Z5494 u27 27) u91 91)⟩,⟨⟨(R Z1181 u95 95),(R (R Z7596 u64 64) u128 128),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u79 Z2436 79),Z3475,Z6046⟩⟩,⟨⟨⟨(R Z330 u67 67),Z6682,(R Z330 u67 67),(R Z330 u67 67)⟩,(R Z1813 u67 67),(R u117 Z2737 117),Z3878⟩,⟨⟨(R u45 (R u14 Z606 14) 45),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u45 (R u14 Z606 14) 45),(R u45 (R u14 Z606 14) 45)⟩,(R Z2001 u47 47),Z2901,(R (R Z5367 u26 26) u90 90)⟩,⟨⟨(R u4 Z982 4),(R Z7358 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2225,(R Z3103 u128 128),Z5539⟩,⟨⟨Z1394,(R (R Z7682 u46 46) u47 47),Z1394,Z1394⟩,Z2493,Z3593,Z6150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6306,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1500,(R (R (R Z7814 u46 46) u64 64) u128 128),Z1500,Z1500⟩,Z2623,Z3707⟩,⟨⟨(R u1 Z389 1),(R Z6775 u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u68 Z1860 68),(R u53 Z2759 53),(R (R Z5219 u27 27) u91 91)⟩,⟨⟨(R u79 Z740 79),(R (R Z7081 u64 64) u128 128),(R u79 Z740 79),(R u79 Z740 79)⟩,Z2052,(R u121 Z2936 121),(R (R Z5412 u26 26) u90 90)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7467 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2267,(R (R Z3259 u95 95) u128 128),Z5732⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6442,(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2678,Z3778⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R Z6847 u64 64) u128 128),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,(R Z1945 u46 46),(R u53 Z2817 53),Z5283⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z7162 u64 64) u128 128),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z2072,(R u121 Z2974 121),(R (R Z5459 u27 27) u91 91)⟩,⟨⟨Z1135,(R (R Z7530 u64 64) u128 128),Z1135,Z1135⟩,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3386,Z5978⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),(R (R Z6628 u64 64) u128 128),(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,(R (R Z1764 u66 66) u106 106),Z2717,Z3837⟩,⟨⟨(R u4 Z566 4),Z6934,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1968,Z2859,(R (R Z5337 u26 26) u90 90)⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R (R Z7282 u64 64) u128 128),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,(R (R Z2210 u41 41) u47 47),Z3052,(R (R Z5501 u27 27) u91 91)⟩,⟨⟨(R u96 Z1213 96),(R (R Z7627 u46 46) u47 47),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u79 Z2447 79),Z3505,Z6078⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1818,(R u117 Z2741 117),Z3883⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z7020,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z2012,(R Z2909 u128 128),(R (R Z5372 u26 26) u90 90)⟩,⟨⟨(R u4 Z989 4),(R (R Z7387 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2232,(R u121 (R u117 Z3149 117) 121),Z5558⟩,⟨⟨(R u96 Z1438 96),(R (R Z7696 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R Z2504 u128 128),Z3606,(R (R Z6168 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6334 u46 46),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 (R u14 Z1520 14) 22),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u22 (R u14 Z1520 14) 22),(R u22 (R u14 Z1520 14) 22)⟩,Z2660,Z3729⟩,⟨⟨(R u65 Z418 65),(R Z6789 u46 46),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1865,(R u53 (R u22 Z2763 22) 53),Z5226⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z7123,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,Z2057,(R u121 Z2941 121),(R (R Z5416 u26 26) u90 90)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7478 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2276,Z3319,Z5802⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z6478 u46 46),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u65 Z1698 65),Z2693,Z3786⟩,⟨⟨(R u79 Z526 79),(R (R Z6868 u64 64) u128 128),(R u79 Z526 79),(R u79 Z526 79)⟩,(R Z1950 u46 46),(R u53 Z2822 53),(R (R (R (R Z5316 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2079,(R u57 Z3000 57),(R (R Z5463 u27 27) u91 91)⟩,⟨⟨Z1153,(R (R (R Z7565 u47 47) u64 64) u128 128),Z1153,Z1153⟩,(R (R Z2395 u106 106) u109 109),Z3424,Z6010⟩⟩,⟨⟨⟨Z281,(R (R Z6652 u64 64) u128 128),Z281,Z281⟩,(R Z1788 u3 3),(R u53 Z2724 53),Z3861⟩,⟨⟨(R u68 Z583 68),(R (R Z6970 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1972,(R Z2880 u64 64),(R (R Z5354 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z7292 u64 64) u128 128),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z2216,Z3076,(R (R Z5507 u27 27) u91 91)⟩,⟨⟨(R u96 Z1228 96),(R (R Z7642 u64 64) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3548,(R (R Z6100 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6714,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1828 4),(R u117 Z2745 117),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u14 Z657 14),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u14 Z657 14),(R u14 Z657 14)⟩,Z2024,(R u57 Z2916 57),(R (R Z5389 u26 26) u90 90)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2236,(R (R (R Z3182 u46 46) u61 61) u64 64),Z5660⟩,⟨⟨Z1450,(R (R Z7727 u46 46) u47 47),Z1450,Z1450⟩,(R u121 (R u117 Z2538 117) 121),Z3635,Z6226⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z6350,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,Z2666,Z3738⟩,⟨⟨(R u65 Z430 65),(R (R Z6805 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u53 (R u45 Z1888 45) 53),(R u117 Z2784 117),Z5247⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z7133 u46 46),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,Z2062,Z2946,(R (R Z5427 u27 27) u91 91)⟩,⟨⟨(R u22 Z1088 22),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R Z2289 u106 106),Z3351,Z5854⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6526,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u42 Z1729 42),Z2703,Z3801⟩,⟨⟨(R u4 Z551 4),(R (R Z6878 u46 46) u47 47),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1957,(R u117 Z2836 117),(R (R (R (R Z5323 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨Z859,(R Z7198 u46 46),Z859,Z859⟩,(R u121 Z2125 121),(R u57 Z3011 57),(R (R Z5479 u27 27) u91 91)⟩,⟨⟨Z1165,Z7576,Z1165,Z1165⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3430,(R (R Z6026 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u79 Z315 79),Z6666,(R u79 Z315 79),(R u79 Z315 79)⟩,Z1802,(R u53 Z2729 53),Z3874⟩,⟨⟨(R u68 Z590 68),Z6990,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1976,(R Z2885 u64 64),(R (R Z5360 u26 26) u90 90)⟩,⟨⟨(R u4 Z973 4),(R Z7339 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2221,(R Z3099 u128 128),Z5528⟩,⟨⟨(R u57 Z1254 57),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2482,Z3585,Z6114⟩⟩,⟨⟨⟨(R u68 Z361 68),(R Z6727 u46 46),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u4 Z1837 4),(R u117 Z2750 117),(R (R Z5204 u26 26) u90 90)⟩,⟨⟨(R u14 Z664 14),(R Z7049 u46 46),(R u14 Z664 14),(R u14 Z664 14)⟩,Z2028,(R u57 Z2927 57),(R (R Z5404 u26 26) u90 90)⟩,⟨⟨(R u68 Z1012 68),(R Z7430 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2240,(R Z3205 u128 128),Z5687⟩,⟨⟨(R Z1473 u61 61),(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2560,Z3671,Z6266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6290 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1497 u95 95),(R (R Z7768 u64 64) u128 128),(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2607,Z3691⟩,⟨⟨(R u68 Z373 68),Z6748,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1854 68),(R u53 Z2756 53),(R (R Z5213 u27 27) u91 91)⟩,⟨⟨(R u79 Z735 79),Z7077,(R u79 Z735 79),(R u79 Z735 79)⟩,Z2038,(R u121 Z2933 121),(R (R Z5409 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z7450 u47 47),Z1023,Z1023⟩,Z2248,(R (R Z3233 u61 61) u64 64),Z5722⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z6398 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2672,Z3759⟩,⟨⟨(R (R (R Z490 u66 66) u90 90) u106 106),(R (R Z6838 u64 64) u128 128),(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z490 u66 66) u90 90) u106 106)⟩,(R u117 Z1909 117),(R u53 Z2808 53),Z5265⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z7151 u64 64) u128 128),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,Z2068,(R u57 (R u42 Z2952 42) 57),(R (R Z5452 u27 27) u91 91)⟩,⟨⟨(R u22 Z1101 22),Z7510,(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R Z2294 u106 106),Z3359,Z5962⟩⟩,⟨⟨⟨(R u22 (R u14 Z236 14) 22),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u22 (R u14 Z236 14) 22),(R u22 (R u14 Z236 14) 22)⟩,(R Z1761 u66 66),Z2714,Z3829⟩,⟨⟨(R u4 Z561 4),(R (R Z6900 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1965,(R u117 Z2847 117),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R Z7253 u46 46),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,(R (R u42 (R Z2161 u41 41) 42) u46 46),(R u121 Z3036 121),(R (R Z5496 u27 27) u91 91)⟩,⟨⟨Z1182,(R (R Z7601 u46 46) u95 95),Z1182,Z1182⟩,(R u79 Z2437 79),Z3489,Z6050⟩⟩,⟨⟨⟨Z334,(R (R Z6686 u64 64) u128 128),Z334,Z334⟩,(R Z1814 u67 67),(R u117 Z2738 117),Z3880⟩,⟨⟨(R u45 (R u14 Z609 14) 45),Z7009,(R u45 (R u14 Z609 14) 45),(R u45 (R u14 Z609 14) 45)⟩,(R Z2003 u47 47),Z2904,(R (R Z5369 u26 26) u90 90)⟩,⟨⟨(R u4 Z984 4),(R (R Z7361 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2226,(R Z3104 u128 128),Z5541⟩,⟨⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,Z2495,Z3594,(R Z6158 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 (R u14 Z1508 14) 22),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u22 (R u14 Z1508 14) 22),(R u22 (R u14 Z1508 14) 22)⟩,Z2634,Z3710⟩,⟨⟨(R u1 Z392 1),(R (R Z6778 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u68 Z1862 68),(R u53 (R u22 Z2760 22) 53),(R (R Z5220 u27 27) u91 91)⟩,⟨⟨(R u79 Z742 79),(R (R Z7106 u64 64) u128 128),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2053,(R u121 Z2937 121),(R (R Z5413 u26 26) u90 90)⟩,⟨⟨(R u53 Z1043 53),Z7468,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2273,(R (R Z3260 u95 95) u128 128),Z5737⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z6446 u64 64) u128 128),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R u1 Z1663 1),Z2683,Z3780⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z6852 u46 46) u95 95),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R Z1946 u46 46),(R u53 Z2818 53),Z5300⟩,⟨⟨(R u79 Z793 79),(R (R Z7166 u64 64) u128 128),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2073,(R u121 Z2977 121),(R (R Z5460 u27 27) u91 91)⟩,⟨⟨Z1137,(R (R Z7545 u64 64) u128 128),Z1137,Z1137⟩,(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z3388,Z5986⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),Z6634,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,Z1765,Z2718,Z3854⟩,⟨⟨(R u68 Z574 68),Z6940,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1969,Z2869,(R (R Z5338 u26 26) u90 90)⟩,⟨⟨Z956,(R (R Z7287 u46 46) u47 47),Z956,Z956⟩,(R (R Z2212 u41 41) u47 47),Z3072,(R (R Z5503 u27 27) u91 91)⟩,⟨⟨(R u96 Z1216 96),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R Z2448 u109 109),Z3527,(R Z6086 u46 46)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1822 4),(R u117 Z2742 117),Z3884⟩,⟨⟨(R u14 Z653 14),(R (R Z7026 u64 64) u128 128),(R u14 Z653 14),(R u14 Z653 14)⟩,Z2016,(R Z2910 u128 128),(R (R Z5386 u26 26) u90 90)⟩,⟨⟨(R u4 Z990 4),(R (R Z7391 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2233,(R (R (R Z3179 u46 46) u61 61) u64 64),Z5585⟩,⟨⟨(R u96 Z1439 96),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R Z2505 u128 128),Z3613,Z6170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6342,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1530 96),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2661,Z3733⟩,⟨⟨(R u65 Z421 65),(R Z6790 u47 47),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u53 Z1874 53),(R u117 Z2780 117),Z5231⟩,⟨⟨(R u79 Z753 79),(R Z7124 u46 46),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2058,(R u121 Z2942 121),(R (R Z5420 u27 27) u91 91)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7482 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2278,Z3331,Z5813⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6482 u47 47),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1706,Z2697,Z3789⟩,⟨⟨(R u79 Z532 79),(R Z6870 u46 46),(R u79 Z532 79),(R u79 Z532 79)⟩,Z1952,(R u117 Z2833 117),(R (R (R (R Z5318 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R u65 Z845 65),(R (R Z7172 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2081,(R u57 Z3001 57),(R (R Z5476 u27 27) u91 91)⟩,⟨⟨Z1156,(R (R Z7566 u64 64) u128 128),Z1156,Z1156⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3425,(R Z6013 u46 46)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z6654,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,(R Z1789 u3 3),(R u53 Z2725 53),Z3866⟩,⟨⟨(R u68 Z586 68),Z6976,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1973,(R Z2881 u64 64),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R Z7303 u46 46),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z2217,Z3087,(R (R Z5508 u27 27) u91 91)⟩,⟨⟨(R Z1231 u86 86),(R Z7648 u46 46),(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3550,Z6102⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6716,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u4 Z1831 4),(R u117 Z2747 117),(R (R Z5197 u26 26) u90 90)⟩,⟨⟨(R u14 Z658 14),Z7038,(R u14 Z658 14),(R u14 Z658 14)⟩,Z2025,(R u57 Z2918 57),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7397 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2237,(R (R Z3183 u46 46) u61 61),Z5662⟩,⟨⟨(R Z1469 u61 61),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u121 (R u117 Z2544 117) 121),Z3642,(R (R Z6232 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6358,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1643 96),(R (R Z7842 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2667,Z3739⟩,⟨⟨(R u65 Z431 65),Z6823,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u53 (R u45 Z1891 45) 53),(R u117 Z2785 117),Z5249⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z7134 u47 47),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2064,(R u57 Z2947 57),(R (R Z5428 u27 27) u91 91)⟩,⟨⟨(R u22 Z1090 22),(R (R Z7488 u64 64) u128 128),(R u22 Z1090 22),(R u22 Z1090 22)⟩,(R Z2290 u106 106),Z3352,Z5860⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z6530 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1735 u2 2),Z2707,Z3806⟩,⟨⟨(R u4 Z554 4),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1959,(R u117 Z2843 117),(R (R (R (R Z5324 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R (R Z888 u2 2) u26 26),(R (R Z7201 u64 64) u128 128),(R (R Z888 u2 2) u26 26),(R (R Z888 u2 2) u26 26)⟩,(R u42 Z2151 42),(R u57 Z3013 57),(R (R Z5480 u27 27) u91 91)⟩,⟨⟨(R Z1176 u95 95),Z7586,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R (R Z2400 u78 78) u106 106),Z3469,(R (R Z6028 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u79 Z316 79),(R (R Z6670 u64 64) u128 128),(R u79 Z316 79),(R u79 Z316 79)⟩,Z1803,(R u53 Z2731 53),Z3875⟩,⟨⟨(R u68 Z592 68),(R Z6997 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1977,Z2891,(R (R Z5361 u26 26) u90 90)⟩,⟨⟨(R u4 Z976 4),(R (R Z7342 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2222,(R Z3100 u128 128),Z5531⟩,⟨⟨(R u121 Z1279 121),(R (R Z7666 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2484,Z3586,Z6126⟩⟩,⟨⟨⟨(R u68 Z366 68),(R (R Z6730 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u4 Z1838 4),(R u117 Z2751 117),(R (R Z5205 u26 26) u90 90)⟩,⟨⟨(R u14 Z666 14),(R (R Z7052 u64 64) u128 128),(R u14 Z666 14),(R u14 Z666 14)⟩,Z2029,(R (R u57 (R Z2929 u41 41) 57) u61 61),(R (R Z5405 u26 26) u90 90)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7433 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2241,(R Z3206 u128 128),Z5692⟩,⟨⟨Z1479,(R Z7759 u46 46),Z1479,Z1479⟩,Z2576,Z3675,Z6270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6298,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1498,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z1498,Z1498⟩,Z2608,Z3692⟩,⟨⟨(R u68 Z377 68),(R Z6760 u46 46),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u68 Z1857 68),(R u53 (R u22 Z2757 22) 53),(R (R Z5216 u27 27) u91 91)⟩,⟨⟨(R u79 Z736 79),(R Z7078 u46 46),(R u79 Z736 79),(R u79 Z736 79)⟩,Z2040,(R u121 Z2934 121),(R (R Z5410 u26 26) u90 90)⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R (R Z7452 u64 64) u128 128),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,(R u42 Z2254 42),(R (R (R Z3235 u47 47) u61 61) u64 64),Z5723⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6418,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2673,Z3762⟩,⟨⟨(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),(R Z6844 u46 46),(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106)⟩,(R u117 Z1913 117),(R u53 Z2809 53),Z5266⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z7157 u64 64) u128 128),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,Z2070,(R u57 (R u42 Z2954 42) 57),(R (R Z5453 u27 27) u91 91)⟩,⟨⟨Z1129,(R (R Z7511 u64 64) u128 128),Z1129,Z1129⟩,(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),Z3382,Z5966⟩⟩,⟨⟨⟨(R u22 (R u14 Z242 14) 22),Z6602,(R u22 (R u14 Z242 14) 22),(R u22 (R u14 Z242 14) 22)⟩,(R (R Z1762 u66 66) u106 106),Z2715,Z3830⟩,⟨⟨(R u4 Z563 4),Z6903,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1966,(R u117 Z2848 117),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨Z917,(R (R Z7256 u64 64) u128 128),Z917,Z917⟩,Z2189,(R u121 Z3037 121),(R (R Z5499 u27 27) u91 91)⟩,⟨⟨(R u22 Z1186 22),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R u79 Z2445 79),Z3501,Z6054⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z6688 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R Z1815 u67 67),(R u117 Z2739 117),Z3881⟩,⟨⟨(R u79 Z637 79),Z7014,(R u79 Z637 79),(R u79 Z637 79)⟩,Z2008,(R Z2906 u128 128),(R (R Z5370 u26 26) u90 90)⟩,⟨⟨(R u4 Z986 4),(R (R Z7366 u46 46) u95 95),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2228,(R u121 (R u117 Z3136 117) 121),Z5555⟩,⟨⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2498,Z3595,Z6162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6326,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1509 22),(R (R Z7822 u64 64) u128 128),(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2635,Z3719⟩,⟨⟨(R u1 Z398 1),Z6781,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u68 Z1863 68),(R u53 Z2761 53),(R (R Z5221 u27 27) u91 91)⟩,⟨⟨(R u79 Z744 79),(R Z7114 u46 46),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2055,(R u121 Z2938 121),(R (R Z5414 u26 26) u90 90)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7473 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2274,(R (R Z3261 u95 95) u128 128),Z5740⟩⟩,⟨⟨⟨Z175,(R (R Z6448 u64 64) u128 128),Z175,Z175⟩,(R u65 Z1689 65),Z2690,Z3782⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z6855 u64 64) u95 95) u128 128),(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,(R Z1948 u46 46),(R u53 Z2820 53),(R (R (R (R Z5313 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z7167 u46 46) u47 47),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2076,(R (R Z2998 u90 90) u106 106),(R (R Z5461 u27 27) u91 91)⟩,⟨⟨Z1143,(R (R Z7551 u64 64) u128 128),Z1143,Z1143⟩,(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),Z3390,Z6002⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),Z6646,(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R Z279 u66 66) u78 78) u86 86)⟩,Z1782,(R u53 Z2721 53),Z3858⟩,⟨⟨(R u68 Z580 68),(R (R Z6945 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1970,Z2871,(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,(R Z2213 u41 41),(R Z3073 u64 64),(R (R Z5504 u27 27) u91 91)⟩,⟨⟨(R u96 Z1217 96),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2454,Z3531,Z6094⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u4 Z1825 4),(R u117 Z2743 117),Z3885⟩,⟨⟨(R u14 Z654 14),(R (R Z7031 u46 46) u47 47),(R u14 Z654 14),(R u14 Z654 14)⟩,Z2021,(R Z2911 u128 128),(R (R Z5387 u26 26) u90 90)⟩,⟨⟨(R u68 Z999 68),(R (R Z7392 u46 46) u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2234,(R (R Z3180 u61 61) u64 64),Z5654⟩,⟨⟨(R (R Z1444 u90 90) u91 91),(R (R Z7722 u64 64) u128 128),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3620,Z6174⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z6346 u64 64) u128 128),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z7832 u64 64) u128 128),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,Z2663,Z3735⟩,⟨⟨(R u65 Z422 65),(R (R Z6792 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u53 (R u45 Z1879 45) 53),(R u117 Z2781 117),Z5232⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R (R Z7127 u64 64) u128 128),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,Z2059,(R u121 Z2943 121),(R (R Z5422 u27 27) u91 91)⟩,⟨⟨(R Z1070 u86 86),(R (R Z7483 u46 46) u47 47),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2285,Z3337,Z5816⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z6490 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1712,Z2698,Z3799⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R Z6873 u64 64) u128 128),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,Z1954,(R u117 Z2834 117),(R (R (R (R Z5320 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R u65 Z849 65),Z7191,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2082,(R u57 Z3002 57),(R (R Z5477 u27 27) u91 91)⟩,⟨⟨Z1158,Z7567,Z1158,Z1158⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3427,(R Z6018 u47 47)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R Z6658 u46 46),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,Z1796,(R u53 Z2726 53),Z3868⟩,⟨⟨(R u68 Z587 68),(R Z6978 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1974,(R Z2883 u64 64),(R (R Z5357 u26 26) u90 90)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z7306 u64 64) u128 128),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2219,Z3093,Z5521⟩,⟨⟨Z1235,(R (R Z7651 u64 64) u128 128),Z1235,Z1235⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3582,Z6106⟩⟩,⟨⟨⟨(R u4 Z352 4),Z6719,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u4 Z1834 4),(R u117 Z2748 117),(R (R Z5199 u26 26) u90 90)⟩,⟨⟨(R u14 Z660 14),Z7042,(R u14 Z660 14),(R u14 Z660 14)⟩,Z2026,(R u57 Z2920 57),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7410 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2238,Z3203,Z5675⟩,⟨⟨(R Z1471 u61 61),(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u121 (R u117 Z2550 117) 121),Z3649,Z6234⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6374,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u96 Z1644 96),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2668,Z3741⟩,⟨⟨Z436,(R Z6825 u46 46),Z436,Z436⟩,(R u117 Z1900 117),(R u117 Z2787 117),Z5257⟩,⟨⟨Z758,(R (R Z7136 u64 64) u128 128),Z758,Z758⟩,Z2065,(R u57 Z2948 57),(R (R Z5429 u27 27) u91 91)⟩,⟨⟨(R u22 Z1093 22),Z7499,(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R Z2291 u106 106),Z3353,Z5866⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z6532 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1739,Z2709,Z3808⟩,⟨⟨(R u4 Z555 4),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1961,(R u117 Z2844 117),(R (R (R (R Z5325 u26 26) u27 27) u90 90) u91 91)⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R (R Z7226 u64 64) u128 128),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,(R (R u42 (R Z2157 u41 41) 42) u46 46),(R u121 Z3026 121),(R (R Z5490 u27 27) u91 91)⟩,⟨⟨(R Z1179 u95 95),(R (R Z7587 u64 64) u128 128),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2432,Z3471,Z6030⟩⟩,⟨⟨⟨(R u79 Z322 79),(R (R Z6672 u64 64) u128 128),(R u79 Z322 79),(R u79 Z322 79)⟩,Z1805,(R u53 Z2732 53),Z3876⟩,⟨⟨Z595,(R (R Z7000 u64 64) u128 128),Z595,Z595⟩,Z1984,Z2892,(R (R Z5364 u26 26) u90 90)⟩,⟨⟨(R u4 Z978 4),(R Z7349 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2223,(R Z3101 u128 128),Z5533⟩,⟨⟨(R u121 Z1280 121),(R (R Z7672 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2487,Z3589,Z6142⟩⟩,⟨⟨⟨(R u68 Z367 68),(R Z6744 u46 46),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u68 Z1848 68),(R u117 Z2752 117),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R u14 Z669 14),(R Z7064 u46 46),(R u14 Z669 14),(R u14 Z669 14)⟩,Z2030,(R u121 Z2930 121),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R u68 Z1015 68),Z7439,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2242,(R Z3207 u128 128),Z5719⟩,⟨⟨Z1481,(R (R Z7762 u64 64) u128 128),Z1481,Z1481⟩,Z2581,Z3677,Z6274⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15513 ok15513)
