import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s39286 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3440941) (lf 104463939911706) (lf 155655)) (node (lf 8486285992611741450374) (lf 117656804573262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 125351037091916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 96766418878476) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812062219) (lf 3473755) (lf 103365099356196) (lf 1812062219)) (node (lf 130304812884109) (lf 11543363628) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139655) (lf 9372026976508780085344) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315693613) (lf 87970459942926) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 3441023) (lf 127555697705016) (lf 14161240211)) (node (lf 3959840787) (lf 8855419035764380090414) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 16845553686) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 6493974571253223391252) (lf 2007251) (lf 2007251))) (node (node (lf 2214813711) (lf 12483338298) (lf 2214813711) (lf 2214813711)) (node (lf 16711622809) (lf 8855401027962940342330) (lf 16711622809) (lf 16711622809)) (node (lf 123160269373654) (lf 1022431477910601798) (lf 123160269373654) (lf 123160269373654)) (node (lf 14020088509751603462204) (lf 87970996813846) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1335443) (lf 3227961) (lf 738678305993293856) (lf 1335443)) (node (lf 11879653541) (lf 1080981567239487574) (lf 11879653541) (lf 11879653541)) (node (lf 963880284776317062) (lf 1135030259721961548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803301) (lf 9395994636) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797121270329483268) (lf 3506533) (lf 7231952430489609371686) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 1080958476085723180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434569) (lf 1022420478901846028) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735143) (lf 999895883829346318) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 1008900883457245228) (lf 108864402407486) (lf 1677910037)) (node (lf 33538930286629) (lf 12080234548) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967257) (lf 15235022880) (lf 8120967257) (lf 8120967257)) (node (lf 8389566517) (lf 7674674278363839266836) (lf 8389566517) (lf 8389566517))) (node (node (lf 6509830161) (lf 14630469637) (lf 6509830161) (lf 6509830161)) (node (lf 103916399648923) (lf 16912449612) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025113761) (lf 124809066020952) (lf 123710025113761) (lf 123710025113761)) (node (lf 1148555359906676926) (lf 101165136543766) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 319495) (lf 3162439) (lf 7305793446681575456800) (lf 319495)) (node (lf 12550791339) (lf 1035953267681312868) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 1026938369496236110) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 5903633721598635327502) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3285391) (lf 999903582692556848) (lf 3288473615)) (node (lf 131404458745999) (lf 837765193437495342) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080987069898621072) (lf 1022425976594284558) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129454063665) (lf 7674728318260832927758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877013) (lf 981880385338818606) (lf 936856480807256132) (lf 14563877013)) (node (lf 134702591025301) (lf 1080962874132250676) (lf 134702591025301) (lf 134702591025301)) (node (lf 9150593986187843141784) (lf 1022435873809694758) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7986798679) (lf 999907978860085268) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894308389) (lf 16107044871) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665325) (lf 136353804124246) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280644) (lf 5903597691702104670220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293453) (lf 8560181045397803286550) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1187973) (lf 3260753) (lf 14899478560) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 1144052852743716988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521035) (lf 1144050653250650190) (lf 6107521035) (lf 6107521035)) (node (lf 2056431) (lf 7231817309306648477710) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 3424633) (lf 846777891189915704) (lf 14027071633)) (node (lf 11216124826914660876304) (lf 981880382318805038) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973254165) (lf 1130511268542185492) (lf 5973254165) (lf 5973254165)) (node (lf 1085498367650955440) (lf 5682272796012252938260) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805797005) (lf 98965106819124) (lf 972891874896052304) (lf 10805797005)) (node (lf 12013854871) (lf 131953878499386) (lf 12013854871) (lf 12013854871)) (node (lf 6510321755) (lf 936849884207251512) (lf 6510321755) (lf 6510321755)) (node (lf 1121530463204868280) (lf 7305604289999667413014) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8412526040113556504708) (lf 119855693643852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 126459138850916) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 675616916093714444) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359007) (lf 7010483408616565243930) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 108861986488346) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 125351037091847) (lf 3825541159) (lf 3825541159)) (node (lf 125357547602052) (lf 139646433083468) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642313) (lf 103363488743436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3342685) (lf 882795693092667428) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 125355869110316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197523471) (lf 9298276031209849946212) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175177957) (lf 7674584203072756809742) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268876947) (lf 98965106622469) (lf 107764756545596) (lf 10268876947)) (node (lf 12148170915) (lf 8486529190285791756334) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 1044959918455324698) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 87970862596116) (lf 2056371) (lf 2056371))) (node (node (lf 4228128783) (lf 102263641702458) (lf 4228128783) (lf 4228128783)) (node (lf 1531963) (lf 9371927876426256826426) (lf 1531963) (lf 1531963)) (node (lf 139652943790294) (lf 1044959921408114758) (lf 139652943790294) (lf 139652943790294)) (node (lf 139105000063164) (lf 91269531746326) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1089541) (lf 3391803) (lf 999895885037305888) (lf 1089541)) (node (lf 15637815465) (lf 1035947769988956250) (lf 15637815465) (lf 15637815465)) (node (lf 1035945575395639430) (lf 1117018059967332428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 5682263785514463297550) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 774698310208405636) (lf 3424615) (lf 855775194840023078) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 1080958476085739564) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 1022431474018287628) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735087) (lf 101164599672846) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 1035922481355735084) (lf 972881979291402302) (lf 2214797333)) (node (lf 64324987297813) (lf 125356405981236) (lf 64324987297813) (lf 64324987297813)) (node (lf 103972048137830297584074776) (lf 1022418281489170468) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980582645) (lf 7305757411287486660628) (lf 16980582645) (lf 16980582645))) (node (node (lf 123156108083344) (lf 15033171973) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227824150620029098) (lf 15033172046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958062240) (lf 16846094424) (lf 123709958062240) (lf 123709958062240)) (node (lf 3547567) (lf 7231979443291280621590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3375437) (lf 107762877497376) (lf 1368199)) (node (lf 6862972516324592599178) (lf 1117018060974129252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 1135024762163740750) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 7010438366023221690382) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3457393) (lf 107763951239216) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 11677564974) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 1022435872199081998) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 107761669537806) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969822190145161576596) (lf 1035923580867362862) (lf 972885277826285636) (lf 7969822190145161576596)) (node (lf 9002857885867424759972) (lf 9371927873127721943092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388745191374874) (lf 16845684774) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 13872496543863466164312) (lf 972858889547218964) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (node (lf 16980091067) (lf 125358956118106) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132933) (lf 639588119074684940) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178773) (lf 8560226081394077073430) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253521) (lf 3473749) (lf 7231916400593078714404) (lf 1253521)) (node (lf 97318390292621) (lf 783720898263105580) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688581) (lf 8855419057754612645974) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859755) (lf 693632414114856974) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 3187075) (lf 999903583229427768) (lf 1812111379)) (node (lf 132503030849681) (lf 1080959575597350958) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308438262711205908) (lf 1022435872601735188) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 958547) (lf 7010438369321756573716) (lf 958547) (lf 958547))) (node (node (lf 12684845197) (lf 1026919680013271092) (lf 1044949469739319376) (lf 12684845197)) (node (lf 101167016493206) (lf 102259816497210) (lf 101167016493206) (lf 101167016493206)) (node (lf 8389369947) (lf 1022425979681292348) (lf 8389369947) (lf 8389369947)) (node (lf 1040507) (lf 999883789738131478) (lf 1040507) (lf 1040507))) (node (node (lf 10846892702916925472774) (lf 125353251864652) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4765294659) (lf 139653278580836) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 7231844329804901122060) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 720660608948895770) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 972862188082102298) (lf 1597573)) (node (lf 7046766629) (lf 136348502523982) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 1144031961552699468) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 7969876222341210996748) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476885643) (lf 3440993) (lf 118758262374436) (lf 11476885643)) (node (lf 26941189349415) (lf 138550008840236) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758518798) (lf 9372081028500401651824) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15906676909) (lf 7305658328797149446158) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 11543085061) (lf 114361826410556) (lf 1237015)) (node (lf 1466515) (lf 9150620984139798331438) (lf 1466515) (lf 1466515)) (node (lf 972895731106496662) (lf 1022413883174158368) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1126034062429536434) (lf 7674584206371291693076) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 4228046863) (lf 622597) (lf 4228046863) (lf 4228046863)) (node (lf 94905178124558541550665754) (lf 639052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555735073) (lf 1022435876628267088) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544902529086) (lf 7305703369191469744150) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3522875) (lf 101165807632416) (lf 565253)) (node (lf 3959791659) (lf 1135026961925505114) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 1117019159478976588) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063144) (lf 7010429358823966933006) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81605370723237347941498886) (lf 3260777) (lf 114360350015526) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 8265123224305089069100) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 16845471756) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194287) (lf 7231979438893234110478) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972959257) (lf 1144008871808172037) (lf 12751437886) (lf 5972959257)) (node (lf 101716973740181) (lf 138550545711156) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043081) (lf 936838889090973732) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549813) (lf 103364025614356) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422871587) (lf 15301910628) (lf 3422871587) (lf 3422871587)) (node (lf 9224227823600260169882) (lf 16643981390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 2056284) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 8560145016600784257046) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3408207) (lf 108862389141536) (lf 598033)) (node (lf 33538124898341) (lf 1135033558256893957) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638077641) (lf 1144037459110920270) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 675618015605342222) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3391859) (lf 114361021104176) (lf 9731956877)) (node (lf 26941189365777) (lf 123156980039726) (lf 26941189365777) (lf 26941189365777)) (node (lf 14698569923) (lf 1044959917650018318) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856721) (lf 8560226076996030562318) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698111123) (lf 1144009971924451374) (lf 14899773508) (lf 14698111123)) (node (lf 9002857885867424645268) (lf 9372080995515052818484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066955) (lf 936845487771353136) (lf 122610245066955) (lf 122610245066955)) (node (lf 13872496542763149099064) (lf 14899380244) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125906229436579) (lf 16912449543) (lf 125906229436579) (lf 125906229436579)) (node (lf 16980091053) (lf 138553095848026) (lf 16980091053) (lf 16980091053)) (node (lf 128108474179749) (lf 6936642381429482881036) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 122055857766422) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646745) (lf 3424599) (lf 96768029491236) (lf 1646745)) (node (lf 103915728511141) (lf 9297942734051098345516) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 8486511200076538052698) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 6789122473134578204686) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10134659219) (lf 3416479) (lf 107764488110136) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1008901980485697582) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106587159) (lf 1022405086409916438) (lf 48934106587159) (lf 48934106587159)) (node (lf 974931) (lf 82473304375316) (lf 974931) (lf 974931))) (node (node (lf 12684796045) (lf 1035926879402246196) (lf 122060286951512) (lf 12684796045)) (node (lf 1405154423310975000) (lf 1080966172667117626) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 68725987057741) (lf 12617277500) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089211) (lf 6789122477532624715798) (lf 2089211) (lf 2089211))) (node (node (lf 96218610196643) (lf 131950321729612) (lf 96218610196643) (lf 96218610196643)) (node (lf 13624729795) (lf 139653412798566) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 6493992581253686394892) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195173) (lf 7010555466210603302938) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 14899429402) (lf 1597575)) (node (lf 11342766245) (lf 1026938371710943318) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 1117012562409111628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404873) (lf 999913475881435148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887652990688889487364) (lf 3375461) (lf 6789194543922755797030) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 981879282807177260) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1022405085738827788) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 91268994875406) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429659287) (lf 94563100622853) (lf 12617220156) (lf 14429659287)) (node (lf 31339638579237) (lf 9372062977818008420398) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288983) (lf 1022435873407041568) (lf 6510288983) (lf 6510288983)) (node (lf 991349) (lf 7674638249566820237332) (lf 991349) (lf 991349))) (node (node (lf 1288063580436086798) (lf 1089614) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 105016045559987) (lf 15301640268) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401323032608) (lf 124809469624400) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 140203773386943) (lf 6936804516513626652694) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1613957) (lf 3350935) (lf 7969849211738563002400) (lf 1613957)) (node (lf 11611234467) (lf 1080987064931844192) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 1135039055815114828) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052578913616040) (lf 666610816350584846) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95667109314694) (lf 3391851) (lf 101166881374256) (lf 95667109314694)) (node (lf 131403519221903) (lf 9298194935630231552044) (lf 131403519221903) (lf 131403519221903)) (node (lf 123159329702032) (lf 792711606386950158) (lf 123159329702032) (lf 123159329702032)) (node (lf 1974385) (lf 855762000700489742) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 95666437718062) (lf 999907982081310788) (lf 12416393367)) (node (lf 103916265447589) (lf 1008905279020564532) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867454570696) (lf 16845668388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147495) (lf 7674728321559367811092) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860077) (lf 123159664394326) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859747) (lf 2056414) (lf 1859747) (lf 1859747)) (node (lf 3178765) (lf 7969876227838769135638) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187975) (lf 3539279) (lf 118757993938976) (lf 1187975)) (node (lf 33538393350157) (lf 1135039055815114757) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 1144040757645852750) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 6493947546356924235790) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 3539315) (lf 11811913776) (lf 10805715085)) (node (lf 62125695672361) (lf 136351119769646) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973368901) (lf 1022405086275698708) (lf 5973368901) (lf 5973368901)) (node (lf 1085498367919587536) (lf 122055320895502) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 120409073868947) (lf 12080021511) (lf 122059078991942) (lf 120409073868947)) (node (lf 12819308695) (lf 119859250413626) (lf 12819308695) (lf 12819308695)) (node (lf 1126021967331868826) (lf 15235153968) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136904835801273) (lf 6789095455934860443670) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125906229502117) (lf 8926117964) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705583) (lf 131956428636256) (lf 69823216705583) (lf 69823216705583)) (node (lf 8707908163813707907236) (lf 999880490532110348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 127553416003606) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1006739467) (lf 3277145) (lf 7674692301558441803812) (lf 1006739467)) (node (lf 130304812916909) (lf 102266124582956) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 9298194960918998990938) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 7674566188674247294990) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403111059) (lf 3539325) (lf 972878680756518968) (lf 10403111059)) (node (lf 1080961228892078224) (lf 8855401021365870575662) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12618104419007622332438) (lf 124804636835862) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 679987) (lf 7969687075554907602964) (lf 679987) (lf 679987))) (node (node (lf 103364831690892) (lf 1144013269854748677) (lf 127558247841884) (lf 103364831690892)) (node (lf 12416622761) (lf 1008908577555464250) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 936853182742134846) (lf 140202833862875) (lf 140202833862875)) (node (lf 14020088513050675347548) (lf 7674566193072293806102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745419427) (lf 138547525812300) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 138555109113976) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 7674593209172499939340) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326245) (lf 103364428267546) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548875) (lf 3457325) (lf 7969876230037792391194) (lf 548875)) (node (lf 1384489) (lf 119855693643854) (lf 1384489) (lf 1384489)) (node (lf 125907571876035) (lf 131948912164940) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642341) (lf 7674674273965792755724) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3490139) (lf 855774095328395300) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 117659287601196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139599) (lf 9372081019704308629600) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501005) (lf 6125057700878335901710) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 855787289467928636) (lf 7748434236364146507923)) (node (lf 11289668610479358230546) (lf 9298140893534214635566) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 122610110881943) (lf 1022405086678351898) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 6789122476433113088020) (lf 2007219) (lf 2007219))) (node (node (lf 4228128795) (lf 12483354682) (lf 4228128795) (lf 4228128795)) (node (lf 136901614280873) (lf 8412697184591615311930) (lf 136901614280873) (lf 136901614280873)) (node (lf 1144037465621479638) (lf 1022435875957178438) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139105000128748) (lf 6789140491931134230550) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1597587) (lf 3277113) (lf 7231871362397781671968) (lf 1597587)) (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 1035937878814244998) (lf 1144037459110920268) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 14899314700) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731940491) (lf 3539301) (lf 8560118003799113007142) (lf 9731940491)) (node (lf 91277957880799342247591950) (lf 1135001672419475500) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192783) (lf 1022421578413490188) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 96766553096206) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 1026915279751708677) (lf 936853182272372798) (lf 2214797335)) (node (lf 33538930286613) (lf 117659824472116) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288921) (lf 16845635616) (lf 6510288921) (lf 6510288921)) (node (lf 958565) (lf 7969822183543728963604) (lf 958565) (lf 958565))) (node (node (lf 1297089471455625232) (lf 14630821978) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916399583387) (lf 17046683724) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622460577) (lf 124809469689944) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162371) (lf 7969840199041750106134) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3211591) (lf 7674728328156437577760) (lf 581639)) (node (lf 11745452171) (lf 1080989263955099748) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 1035945568885194830) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 6493929531958414721038) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3375473) (lf 104465416306736) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 8043618181331607306286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 936826794463068174) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 7969876223440722624526) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416458905) (lf 1008901982968873006) (lf 999913479639531588) (lf 12416458905)) (node (lf 103915996881045) (lf 1135006070466002996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454455960) (lf 124805710577702) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 108861583835156) (lf 2039929) (lf 2039929))) (node (node (lf 55528894341157) (lf 16107233392) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685107381) (lf 138552827412566) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 6493893502061884063756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326221) (lf 108861718052886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253509) (lf 3342673) (lf 127554087092256) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1144052852273938439) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 1144052852273938510) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 7305604285601620901902) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3449251) (lf 8560136028093227171896) (lf 14027202705)) (node (lf 97318524526737) (lf 1008901980485681198) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241689621) (lf 1022425976996937748) (lf 6241689621) (lf 6241689621)) (node (lf 1085497268139327664) (lf 5903633724897170210836) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12684894363) (lf 98965106835508) (lf 999917878491414608) (lf 12684894363)) (node (lf 12819161239) (lf 136351925076026) (lf 12819161239) (lf 12819161239)) (node (lf 53332555817037) (lf 124806918537272) (lf 53332555817037) (lf 53332555817037)) (node (lf 136904768684216) (lf 7674539171474529533974) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 8412526040113757855876) (lf 119852807847943) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866543) (lf 131956697071716) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 82472767504396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408159) (lf 7231844337501482516506) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 936833391063072794) (lf 1138821)) (node (lf 7046766631) (lf 125353386082382) (lf 7046766631) (lf 7046766631)) (node (lf 125357748953220) (lf 1008923970718318668) (lf 125357748953220) (lf 125357748953220)) (node (lf 66528037642281) (lf 7231979437793722482700) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403045515) (lf 3318163) (lf 107763145932836) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551622) (lf 9298240003512342544486) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980517101) (lf 8560027918612425900046) (lf 16980517101) (lf 16980517101))) (node (node (lf 12147925139) (lf 1105925) (lf 7969885255928744820796) (lf 12147925139)) (node (lf 12148170899) (lf 8855464071760653877294) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 15234973722) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 6493992585651732906004) (lf 1859795) (lf 1859795))) (node (node (lf 1812127759) (lf 981886982408585274) (lf 1812127759) (lf 1812127759)) (node (lf 34638710399003) (lf 8486529196882861523002) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843297) (lf 15235334214) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 6789194535126662774806) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 106501) (lf 3440955) (lf 96767761055776) (lf 106501)) (node (lf 15637881001) (lf 1080983766262743130) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 1135032458745249868) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 5903624714399380570126) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3457383) (lf 104464745218086) (lf 1171471)) (node (lf 105015240155307) (lf 1135001672419491884) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553310987325458780586000) (lf 124803965747212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 7969840194643703595022) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410069) (lf 1080958477495304236) (lf 999917877283455038) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 126455917625396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 1022420480512458788) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114405) (lf 7674692292762348781588) (lf 16712114405) (lf 16712114405))) (node (node (lf 1335331) (lf 15033475168) (lf 1335331) (lf 1335331)) (node (lf 9224227824150620029082) (lf 15301640270) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709957996704) (lf 15235530844) (lf 123709957996704) (lf 123709957996704)) (node (lf 3383707) (lf 7969849206241004863510) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3440973) (lf 7674737335355692335136) (lf 1630343)) (node (lf 1417261) (lf 1135032459483644004) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1080983764853276750) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 7231799294908138962958) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3482023) (lf 108863462883376) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 11677581358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 78071970103310) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074449) (lf 999907978457432078) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 1116988373152940039) (lf 118760409858116) (lf 1269787)) (node (lf 9002857885867424759956) (lf 9150611980239078457396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696388745191309338) (lf 1022418282294476848) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 13872496543863466164280) (lf 118757188632596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (node (lf 12685058221) (lf 126458467762266) (lf 12685058221) (lf 12685058221)) (node (lf 130307766132901) (lf 999877191997177868) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195157) (lf 114359276273686) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384593) (lf 3490133) (lf 7674638258362913259556) (lf 1384593)) (node (lf 103915460059301) (lf 8043564137036567134252) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 9298140915524447191126) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 999883789201260558) (lf 2056395) (lf 2056395))) (node (node (lf 3422724115) (lf 3219847) (lf 104465953177656) (lf 3422724115)) (node (lf 132503030833321) (lf 1135002771931103278) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262308438036) (lf 124804502618132) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 958515) (lf 7231799298206673846292) (lf 958515) (lf 958515))) (node (node (lf 10805747853) (lf 1026919677798285319) (lf 13959397456) (lf 10805747853)) (node (lf 104465954029718) (lf 981886979388571706) (lf 104465954029718) (lf 104465954029718)) (node (lf 68725718605901) (lf 1130512370738184252) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 8559982887014198624278) (lf 1007707) (lf 1007707))) (node (node (lf 88859811084653856798556166) (lf 125353386082380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277955) (lf 131956831289446) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 7674566187574735667212) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 999887088541499418) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138823) (lf 3260721) (lf 118757591285786) (lf 1138823)) (node (lf 3825606697) (lf 138547525812302) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 1008926169741606988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 999906878811570188) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624369291) (lf 3473761) (lf 122056797290532) (lf 13624369291)) (node (lf 34637904994347) (lf 139649520484396) (lf 34637904994347) (lf 34637904994347)) (node (lf 12322920480632667160590) (lf 1022395190134030348) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484269) (lf 7674593210272011567118) (lf 16980484269) (lf 16980484269))) (node (node (lf 5838675991) (lf 11543814188) (lf 8560262131081817030716) (lf 5838675991)) (node (lf 12550824099) (lf 9298194936729743179822) (lf 12550824099) (lf 12550824099)) (node (lf 999917878962077846) (lf 1022424878290599968) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2007157) (lf 90169885884436) (lf 2007157) (lf 2007157))) (node (node (lf 10551816850932691550222) (lf 1089612) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 94905178124558541550600218) (lf 14362001484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287299617) (lf 114355853819984) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141374) (lf 792716003963699222) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1155205) (lf 3195197) (lf 846764697050382368) (lf 1155205)) (node (lf 3959808043) (lf 1026943869403299936) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 1135033558256894028) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 7231790287708884205582) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 783705509597364358) (lf 3309929) (lf 14899527718) (lf 783705509597364358)) (node (lf 131403519221927) (lf 9298140892434703007788) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353737) (lf 1022398488803180558) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 7305766415188206534670) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 1144008872278605868) (lf 14899724350) (lf 5973155865)) (node (lf 103915996995749) (lf 139650057355316) (lf 103915996995749) (lf 103915996995749)) (node (lf 136903762043033) (lf 124805576359972) (lf 136903762043033) (lf 136903762043033)) (node (lf 16443547829) (lf 855765299235373076) (lf 16443547829) (lf 16443547829))) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 16912449614) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 127558584352872) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 104463671476246) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335897) (lf 3440975) (lf 936836689597956128) (lf 335897)) (node (lf 24741897609229) (lf 1135033558861054054) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143177) (lf 1035953265466703950) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 999881590177972238) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3424627) (lf 999917876343930928) (lf 10805715087)) (node (lf 62125695688749) (lf 125356003328046) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 15234875406) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856689) (lf 114358739402766) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550627467) (lf 837768495663366196) (lf 127556503011396) (lf 12550627467)) (node (lf 12819308723) (lf 12482871354) (lf 12819308723) (lf 12819308723)) (node (lf 122610245066907) (lf 1022435874480783408) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905641238745) (lf 127553281785876) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413531813) (lf 16912539772) (lf 99517413531813) (lf 99517413531813)) (node (lf 1135011022429913260) (lf 139652607492186) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705543946405) (lf 7231790286609372577804) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326229) (lf 10067083286) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646761) (lf 3473751) (lf 7674674287159932289060) (lf 1646761)) (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625501773) (lf 9298167939321234718810) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941613) (lf 6936696425724523053070) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3441021) (lf 999907981276004408) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 1080959575597367342) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 1022424877619511318) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 5903651739295679725588) (lf 974899) (lf 974899))) (node (node (lf 846764701211852940) (lf 1080962874132037639) (lf 14496268376) (lf 846764701211852940)) (node (lf 11511308765289616048152) (lf 1135009369000869946) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389369933) (lf 15235252284) (lf 8389369933) (lf 8389369933)) (node (lf 2056411) (lf 6936696430122569564182) (lf 2056411) (lf 2056411))) (node (node (lf 11342766243) (lf 131950455947340) (lf 11342766243) (lf 11342766243)) (node (lf 14161600707) (lf 136355548954736) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 6789140486433576091660) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3227941) (lf 7231916395095520575514) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 127553684439066) (lf 1204363)) (node (lf 11879653543) (lf 1026938371845161046) (lf 11879653543) (lf 11879653543)) (node (lf 118210990497987) (lf 1135026961187029068) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404841) (lf 114358605185036) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797105876965343236) (lf 3391845) (lf 792724800056721446) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 1008900880974053420) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 1022407284762116108) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 7231916388498450808846) (lf 8523751535) (lf 8523751535))) (node (node (lf 14429642899) (lf 94566926090284) (lf 14899707964) (lf 14429642899)) (node (lf 31339638579221) (lf 9372080992216517935150) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901719) (lf 124805307924512) (lf 8120901719) (lf 8120901719)) (node (lf 8121131061) (lf 999895884231999508) (lf 8121131061) (lf 8121131061))) (node (node (lf 1288063580033433614) (lf 1105998) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 105016045559979) (lf 15435874380) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401054597152) (lf 1044959922079203408) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204511707358) (lf 7674674279463350894614) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1105927) (lf 3547567) (lf 855771896305139744) (lf 1105927)) (node (lf 12550774955) (lf 1135030260460388448) (lf 12550774955) (lf 12550774955)) (node (lf 5973352521) (lf 1144046255204073548) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 999880490666328078) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3457387) (lf 103365904662576) (lf 1187857)) (node (lf 105015105904807) (lf 98967723868206) (lf 105015105904807) (lf 105015105904807)) (node (lf 131955422724240) (lf 1022413881966198798) (lf 131955422724240) (lf 131955422724240)) (node (lf 62129856913489) (lf 999903580410855438) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563877015) (lf 95666571935790) (lf 8560181070686570725444) (lf 14563877015)) (node (lf 103916265447573) (lf 1080962874132234292) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905540248) (lf 1130506871703568422) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 7969876226739257507860) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013854883) (lf 15436144742) (lf 12013854883) (lf 12013854883)) (node (lf 68723570810925) (lf 125358687682646) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 15571116136) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 882787996511272982) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253511) (lf 3178833) (lf 122056528855072) (lf 1253511)) (node (lf 59926672416781) (lf 1135039056419192944) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107537483) (lf 1135039055815114830) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 6789095451536813932558) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3252619) (lf 14899609648) (lf 11879456909)) (node (lf 62125695672337) (lf 138550143057966) (lf 62125695672337) (lf 62125695672337)) (node (lf 5570600981) (lf 1022407285298987028) (lf 5570600981) (lf 5570600981)) (node (lf 1085498367919587504) (lf 9530212366) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120409073868939) (lf 12080701492) (lf 13288308806) (lf 120409073868939)) (node (lf 12416508055) (lf 123157785346106) (lf 12416508055) (lf 12416508055)) (node (lf 1126021967331803290) (lf 11812167728) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905574121688) (lf 6936669408524805292054) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 6641602578041397330052) (lf 9060335692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341883) (lf 136354475212896) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 81373255860236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 6493974574551758274586) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1812045835) (lf 3359067) (lf 7969840206738331500580) (lf 1812045835)) (node (lf 130304007577741) (lf 837764093791649836) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 9372081016405773746266) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194605) (lf 7969714093854136991758) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 3359103) (lf 118759604551736) (lf 12013723795)) (node (lf 1466419) (lf 9298122879135705120814) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 124809469149206) (lf 122610110882003) (lf 122610110882003)) (node (lf 111830139851395718072385586) (lf 693635712649740308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103364428988556) (lf 1144013270325116980) (lf 1818716) (lf 103364428988556)) (node (lf 12416622745) (lf 1080966172667134010) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 16845881406) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088513050675347516) (lf 7969714098252183502870) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005338427555) (lf 139646903238732) (lf 127005338427555) (lf 127005338427555)) (node (lf 6778560579) (lf 139654620758136) (lf 6778560579) (lf 6778560579)) (node (lf 66527500755045) (lf 7231916387398939181068) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162407) (lf 7969849208440028119066) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286739) (lf 3522861) (lf 882790195534528538) (lf 286739)) (node (lf 2751782949) (lf 119855827861582) (lf 2751782949) (lf 2751782949)) (node (lf 109964384813188) (lf 136347495546956) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500738633) (lf 999900281741705228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 3539291) (lf 104464611000356) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 119858310889516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 9298194966416557129828) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 6936714440123032567822) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 3506559) (lf 999903583497863228) (lf 1220629)) (node (lf 1482931) (lf 9371927869829187059758) (lf 1482931) (lf 1482931)) (node (lf 119311441649815) (lf 1022431474957811738) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 6936696429023057936404) (lf 2056419) (lf 2056419))) (node (node (lf 2214780943) (lf 102263507484730) (lf 2214780943) (lf 2214780943)) (node (lf 136901614280857) (lf 8855419042361449857082) (lf 136901614280857) (lf 136901614280857)) (node (lf 139653010940122) (lf 124807858061382) (lf 139653010940122) (lf 139653010940122)) (node (lf 1139548161054703804) (lf 6936714444521079078934) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597603) (lf 3309881) (lf 91270202834976) (lf 1597603)) (node (lf 15637749925) (lf 1117010364392734806) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 1035953265466703948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 127552744914956) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11610988683) (lf 3359079) (lf 101166210285606) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 1144008871808434220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412305) (lf 1130511268005314572) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 6936804512115580141582) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 1026915281966759980) (lf 999913479236878398) (lf 3825410071)) (node (lf 31339638464533) (lf 119858847760436) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901705) (lf 1022408385884373028) (lf 8120901705) (lf 8120901705)) (node (lf 7852564533) (lf 828743701471100948) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813465) (lf 14630469639) (lf 15100813465) (lf 15100813465)) (node (lf 105015911276699) (lf 14362001486) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958062288) (lf 1044959922616074328) (lf 123709958062288) (lf 123709958062288)) (node (lf 3416479) (lf 846759199492243478) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171591) (lf 3293511) (lf 7969876233336327274528) (lf 1171591)) (node (lf 12550758563) (lf 1117018060839911524) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 1080981565829988430) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 6789077437138304417806) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3408241) (lf 7674728336952530599984) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 8412553062806469427246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 712787) (lf 1022431474152505358) (lf 712787) (lf 712787)) (node (lf 13577312605488510992432) (lf 882783598464761870) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563942553) (lf 1008901983103090734) (lf 8560226106682844512324) (lf 14563942553)) (node (lf 134702322458773) (lf 8043744285419708792884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 1044959919260631078) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 999913476418306068) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021045) (lf 139652339056726) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678058756990325784612) (lf 7674485122781442850828) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162383) (lf 936831192039817238) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384581) (lf 3375445) (lf 91270471270436) (lf 1384581)) (node (lf 97318390292645) (lf 1144052852877934716) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 8412697199984778100822) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 7674539167076483022862) (lf 1958059) (lf 1958059))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 103366441533496) (lf 7674638256168252850316)) (node (lf 132503030849709) (lf 1026916379263598638) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262711205956) (lf 936830092997951508) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 974965) (lf 6789077440436839301140) (lf 974965) (lf 974965))) (node (node (lf 10403094669) (lf 963869285364187188) (lf 118761215164496) (lf 10403094669)) (node (lf 104465954128038) (lf 138550948364346) (lf 104465954128038) (lf 104465954128038)) (node (lf 68725987057755) (lf 16845832248) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 7969687076654419230742) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 119855827861580) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 136354743648356) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 693631314603229196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473695) (lf 7674566195271317061658) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 8560226083593100328986) (lf 1204357)) (node (lf 3288670245) (lf 126452763508814) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 1026938369496236108) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 7674701295563557027852) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 3375457) (lf 108862657576996) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 131952938975276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 9298276032309361573990) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175177901) (lf 90169483231246) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147957909) (lf 1089543) (lf 108864268189756) (lf 12147957909)) (node (lf 1532083) (lf 9150611976940543574062) (lf 1532083) (lf 1532083)) (node (lf 999917878962176198) (lf 1022407286104293408) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1859763) (lf 6936714443421567451156) (lf 1859763) (lf 1859763))) (node (node (lf 4228079639) (lf 1080966174076698682) (lf 4228079639) (lf 4228079639)) (node (lf 33539064487979) (lf 9298185936127558189114) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555800657) (lf 16845946950) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089087) (lf 7010555464011580047382) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3473723) (lf 6936804522011184791584) (lf 172037)) (node (lf 1400875) (lf 1117012563281772634) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 1144039658134208588) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803241) (lf 6493920524759159963662) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301739535) (lf 3506535) (lf 107763280150566) (lf 5301739535)) (node (lf 97318524510351) (lf 8043744281021662281772) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 1044959917515800588) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194343) (lf 846754801445732366) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893717) (lf 1116987274514333740) (lf 118760007204926) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 131953475846196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930391) (lf 1130506871569350692) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114357) (lf 7969840197942238478356) (lf 16712114357) (lf 16712114357))) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150619963546) (lf 15435874382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709555343520) (lf 127558583386204) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178761) (lf 855766398747000854) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3457357) (lf 7969885240535582031904) (lf 204817)) (node (lf 33538393350187) (lf 1080990363466727526) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638012101) (lf 1135026961187029070) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 7305586271203111387150) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3506545) (lf 936845485690978352) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 117659421818926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 124804099964942) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 108861181181966) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6107389979) (lf 1135002772669693998) (lf 122058944774212) (lf 6107389979)) (node (lf 9002839869819446395028) (lf 9372026952319524274228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584816600607743361050) (lf 882802292242808880) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466033208) (lf 122055723548692) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99517413499043) (lf 16912449541) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 131956025983066) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644037) (lf 78074720927756) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227925) (lf 972859989058846742) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646737) (lf 3359063) (lf 792723700545093668) (lf 1646737)) (node (lf 95119232770189) (lf 8486285994806401679404) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688525) (lf 9298194958719975735382) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056363) (lf 84671925010446) (lf 2056363) (lf 2056363))) (node (node (lf 1812127763) (lf 3375485) (lf 7969876246530466807864) (lf 1812127763)) (node (lf 132503030833297) (lf 963865983540903982) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308438262711091220) (lf 15234924564) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1007735) (lf 7969669061156398088212) (lf 1007735) (lf 1007735))) (node (node (lf 12684894357) (lf 1035926879268028468) (lf 14899871824) (lf 12684894357)) (node (lf 104465551376534) (lf 1008908577555447866) (lf 104465551376534) (lf 104465551376534)) (node (lf 6510321741) (lf 1022431477239513148) (lf 6510321741) (lf 6510321741)) (node (lf 1007675) (lf 84672461881366) (lf 1007675) (lf 1007675))) (node (node (lf 10847144904496058220550) (lf 126452763508812) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 1071984270166999238) (lf 720652912367501324) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3277089) (lf 87971265249306) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 122056126201882) (lf 1204359)) (node (lf 7046832169) (lf 139647037456462) (lf 7046832169) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 1026940568519524428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 107761535320076) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 11006607396) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 94563235102764) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 1022399588180606988) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366828) (lf 747675609643401230) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5838659603) (lf 11543085063) (lf 118759872987196) (lf 5838659603)) (node (lf 12550824083) (lf 9371981913024715604014) (lf 12550824083) (lf 12550824083)) (node (lf 999917328870719638) (lf 1022425977802244128) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389599349) (lf 6936723450620822208532) (lf 8389599349) (lf 8389599349))) (node (node (lf 1288063580436119574) (lf 1105996) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 94905178115550791936065562) (lf 14630469708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401323098192) (lf 124808529150032) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1720444884832075838) (lf 999895884366217238) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1220741) (lf 3244349) (lf 103364830920736) (lf 1220741)) (node (lf 3959775267) (lf 1035951068658057312) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 1144040757645852748) (lf 5436416069) (lf 5436416069)) (node (lf 9150634525732254580904) (lf 7674512145478718750734) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79174434898054) (lf 3342697) (lf 828759094633889840) (lf 79174434898054)) (node (lf 105015240155279) (lf 9298167914032467279916) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353681) (lf 1022399588314824718) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 7674701296663068655630) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 11678031918) (lf 127556100358206) (lf 10268893333)) (node (lf 103915996995733) (lf 98961281613876) (lf 103915996995733) (lf 103915996995733)) (node (lf 136904298930377) (lf 1044959919126413348) (lf 136904298930377) (lf 136904298930377)) (node (lf 1135043461982748852) (lf 104463537258516) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (node (lf 33539064504365) (lf 17046683726) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 1818723) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 7305793441184017317910) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3457359) (lf 114359947362336) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 1135033558256893959) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 1144039658134208590) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958125) (lf 82472901722126) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3473779) (lf 118759067680816) (lf 11879456911)) (node (lf 62125695688745) (lf 126455514972206) (lf 62125695688745) (lf 62125695688745)) (node (lf 981902380672499858) (lf 16845488142) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057660081) (lf 972855591012335630) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111115) (lf 12080021509) (lf 114362497499206) (lf 14698111115)) (node (lf 12416606359) (lf 12482887738) (lf 12416606359) (lf 12416606359)) (node (lf 122610245001371) (lf 124806381666352) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905641238713) (lf 5903651740395191353366) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125905692598437) (lf 17046741118) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 7674512144379207122956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 1044957169407819798) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7379454317793767374980) (lf 3490135) (lf 828752497564123172) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 810742496027377708) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140365) (lf 9298185953719744233562) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194661) (lf 7010483402019495477262) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 3473789) (lf 999913478834225208) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1135002771931119662) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419557713788998) (lf 1022425977131155478) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 811091) (lf 6493947549655459119124) (lf 811091) (lf 811091))) (node (node (lf 87971266199692) (lf 1116991672560844852) (lf 14899937368) (lf 87971266199692)) (node (lf 1405189058262794264) (lf 1144016568389828666) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12839492374438441861196) (lf 12617474108) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056379) (lf 7010483406417541988374) (lf 2056379) (lf 2056379))) (node (node (lf 11745435815) (lf 136348502523980) (lf 11745435815) (lf 11745435815)) (node (lf 14161633475) (lf 138554572243056) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 7674584201973245181964) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260709) (lf 792718202986954778) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3473717) (lf 6789140497428692369440) (lf 1335435)) (node (lf 12416524455) (lf 1035945570965700694) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 1144034160575987788) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 118756651761676) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 8560081975002093977638) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 1026915279751970860) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523155985) (lf 1022408384273760268) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211023) (lf 7674638246268285353998) (lf 7584211023) (lf 7584211023))) (node (node (lf 963853893275631750) (lf 94567060308012) (lf 127555966140476) (lf 963853893275631750)) (node (lf 33538661834789) (lf 102266661453876) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401625) (lf 124809469231136) (lf 5973401625) (lf 5973401625)) (node (lf 8389566565) (lf 96766955749396) (lf 8389566565) (lf 8389566565))) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 16107044940) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025179345) (lf 15235416144) (lf 123710025179345) (lf 123710025179345)) (node (lf 140204511707326) (lf 999900282412793878) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 122887) (lf 3195205) (lf 999903581618815008) (lf 122887)) (node (lf 11611234443) (lf 1144037459715145824) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 1144052852273938508) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 81373390077966) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3506539) (lf 7969849220534656024624) (lf 1140973581)) (node (lf 105015105904783) (lf 8412526041208705155118) (lf 105015105904783) (lf 105015105904783)) (node (lf 131956429430928) (lf 1022420479036063758) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856913457) (lf 104463134605326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805780629) (lf 981880385204600878) (lf 108864805060676) (lf 10805780629)) (node (lf 134702859493557) (lf 1135006070465986612) (lf 134702859493557) (lf 134702859493557)) (node (lf 1117015867454570648) (lf 1022425978204897318) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523800679) (lf 999906879348441108) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 16107044869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1423171021246464044) (lf 126458199326806) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 59930430971941) (lf 16846225512) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244301) (lf 107762206408726) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384583) (lf 3211601) (lf 1044923081460252704) (lf 1384583)) (node (lf 33538124849165) (lf 1144046255673950320) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 1144046255204073550) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 6936669404126758780942) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 3375481) (lf 127555160834096) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 139649654702126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241853509) (lf 1022418280415428628) (lf 6241853509) (lf 6241853509)) (node (lf 8892402629997261095088) (lf 14899331086) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 981886983751221386) (lf 98961147199493) (lf 14899789894) (lf 981886983751221386)) (node (lf 12819259559) (lf 125356808634426) (lf 12819259559) (lf 12819259559)) (node (lf 1126020317460381850) (lf 16845766704) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136905574121656) (lf 7010456384819777716246) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 8412490009117514285188) (lf 117656670355532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 138553498501216) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 7231799293808627335180) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293463) (lf 6789122479731647971354) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2885787659) (lf 3391835) (lf 846766896073637924) (lf 2885787659)) (node (lf 103915460010125) (lf 8855274919476792344620) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 8486529217773582450784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 720654011879129102) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 3383707) (lf 122058139467832) (lf 14161207443)) (node (lf 3959857203) (lf 8412697177994545545262) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 1044959918186889238) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 84672327663636) (lf 2056437) (lf 2056437))) (node (node (lf 103364831641740) (lf 1144013269854748679) (lf 15570108508) (lf 103364831641740)) (node (lf 16711622837) (lf 1135009369000886330) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 15235317828) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050675216444) (lf 720658409925640214) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15503515811) (lf 139647037456460) (lf 15503515811) (lf 15503515811)) (node (lf 6778593349) (lf 139654889193596) (lf 6778593349) (lf 6778593349)) (node (lf 66528037642343) (lf 7674638245168773726220) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 999903581216161818) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548899) (lf 3359023) (lf 107762474844186) (lf 548899)) (node (lf 3288670247) (lf 125353251864654) (lf 3288670247) (lf 3288670247)) (node (lf 1026930679425286276) (lf 138546787237964) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 101164465455116) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476770955) (lf 3195229) (lf 7674728330355460833316) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 123156845821996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43435743043599) (lf 9298240002412830916708) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315497005) (lf 7305649321597894688782) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 104466221613116) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 8855446057362144362542) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 124804905271322) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 7010483405318030360596) (lf 2056403) (lf 2056403))) (node (node (lf 4228128791) (lf 102259682131975) (lf 4228128791) (lf 4228128791)) (node (lf 1116994424494424216) (lf 9298140900131284402234) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 139653010940118) (lf 124809469542470) (lf 139653010940118) (lf 139653010940118)) (node (lf 139105000128700) (lf 7305658333195195957270) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7674638256163890004000) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1135024762902249558) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575462789254) (lf 1080989262411497548) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835899593) (lf 5534689832924518449166) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11611021453) (lf 3408231) (lf 103365233573926) (lf 11611021453)) (node (lf 91277957943850287122137102) (lf 1008900880974069804) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192781) (lf 1022425976460066828) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 999900281875922958) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893719) (lf 1035922481221517356) (lf 114361960628286) (lf 5972893719)) (node (lf 33538661720085) (lf 123157382692916) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901657) (lf 1022413883442593828) (lf 8120901657) (lf 8120901657)) (node (lf 958517) (lf 101165002326036) (lf 958517) (lf 958517))) (node (node (lf 15100813457) (lf 14630838362) (lf 15100813457) (lf 15100813457)) (node (lf 105015911211163) (lf 14630469710) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976446263456) (lf 15235481688) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3514795) (lf 103364159832086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3342663) (lf 882793494069411872) (lf 1237127)) (node (lf 12550758539) (lf 1117018059967332359) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 1117010363385823310) (lf 15638012103) (lf 15638012103)) (node (lf 1007727) (lf 6936651389728249266190) (lf 1007727) (lf 1007727))) (node (node (lf 3288473613) (lf 3441009) (lf 882802290162434096) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 9297996778346138517550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 745555) (lf 972855591482097678) (lf 745555) (lf 745555)) (node (lf 111225344864161882050265136) (lf 999906878945787918) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14564139161) (lf 1026916381612605486) (lf 114362363281476) (lf 14564139161)) (node (lf 6936804533563976614036) (lf 8412679166894570913844) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388745191374922) (lf 15235072038) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 66527500640313) (lf 114359142055956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414891845003001860) (lf 16644087928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107373) (lf 123159932829786) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076771388835266596) (lf 7969633027961332547596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 999913476552523798) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646725) (lf 3424597) (lf 6789194542823244169252) (lf 1646725)) (node (lf 103915728511147) (lf 95669054717996) (lf 103915728511147) (lf 103915728511147)) (node (lf 119860392116362) (lf 8486484176279750525014) (lf 119860392116362) (lf 119860392116362)) (node (lf 1859787) (lf 7969687072256372719630) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 3506553) (lf 855785090444673080) (lf 1543675923)) (node (lf 132503030849705) (lf 1035923578652557358) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544200349672228290580) (lf 1022431474555158548) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 958563) (lf 6936651393026784149524) (lf 958563) (lf 958563))) (node (node (lf 12684845205) (lf 1008905281637974068) (lf 122059750080592) (lf 12684845205)) (node (lf 104465954128022) (lf 139650460008506) (lf 104465954128022) (lf 104465954128022)) (node (lf 6241869901) (lf 1022424880169648188) (lf 6241869901) (lf 6241869901)) (node (lf 1024123) (lf 693636812161368086) (lf 1024123) (lf 1024123))) (node (node (lf 56628003282983) (lf 123154362794060) (lf 56628003282983) (lf 56628003282983)) (node (lf 139650796044462) (lf 138553766936676) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 6493974566855176880140) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490079) (lf 7969714100451206758426) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 114359544709146) (lf 1335429)) (node (lf 3825541157) (lf 126452897726542) (lf 3825541157) (lf 3825541157)) (node (lf 47834057990211) (lf 1035945568885194828) (lf 47834057990211) (lf 47834057990211)) (node (lf 108807751488355205487591464) (lf 104463000387596) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624270987) (lf 3408225) (lf 114360215797796) (lf 13624270987)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 9298276037806919712880) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484325) (lf 7231871352502177021966) (lf 16980484325) (lf 16980484325))) (node (node (lf 810731505810817156) (lf 810742499852582956) (lf 7969930291925018607676) (lf 810731505810817156)) (node (lf 1466531) (lf 8855473078959908634670) (lf 1466531) (lf 1466531)) (node (lf 999917878962176150) (lf 1022408385615937568) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1728691) (lf 7231862348601457147924) (lf 1728691) (lf 1728691))) (node (node (lf 4228079631) (lf 1135009369605242938) (lf 4228079631) (lf 4228079631)) (node (lf 94905178124558541550665770) (lf 9298239979323086733370) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800609) (lf 972891875365814352) (lf 53332555800609) (lf 53332555800609)) (node (lf 1720444884832141422) (lf 7231916392896497319958) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 303109) (lf 3506491) (lf 999900283083882528) (lf 303109)) (node (lf 3154485291) (lf 1135026961791287386) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 1080990361923141708) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063176) (lf 6936642382528994508814) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301985295) (lf 3178857) (lf 108862791794726) (lf 5301985295)) (node (lf 105015240155303) (lf 8855401020266358947884) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298454544) (lf 15234859020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114734831) (lf 103363622961166) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825475609) (lf 1135001673023848492) (lf 122058542121022) (lf 3825475609)) (node (lf 101716973740197) (lf 136351522422836) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509721) (lf 1130511269615927332) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549861) (lf 8560136008302017871892) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885984291) (lf 15301640197) (lf 2885984291) (lf 2885984291)) (node (lf 9224218816401005428890) (lf 16107044942) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 1859676) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 999903580947726358) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3490125) (lf 891800693324169248) (lf 335889)) (node (lf 26941055131661) (lf 1117019160485757030) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564335817) (lf 1035951066443415630) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 7969669057857863204878) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3359091) (lf 999913478297354288) (lf 5436219409)) (node (lf 1450033) (lf 119858445107246) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 124809469083662) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 936826793993306126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627475) (lf 1144009971790233646) (lf 13154091076) (lf 12550627475)) (node (lf 9002857884217955877012) (lf 9372062981116543303732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388194831515674) (lf 936845486160740400) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496543862660726840) (lf 9932865556) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 125905692565667) (lf 16912523388) (lf 125905692565667) (lf 125905692565667)) (node (lf 16980091061) (lf 136354072559706) (lf 16980091061) (lf 16980091061)) (node (lf 134705812644005) (lf 6051198665889813790732) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 118757322850326) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384601) (lf 3408215) (lf 8560081973902582349860) (lf 1384601)) (node (lf 103915460059277) (lf 8855220876281263800364) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140421) (lf 9298239994716249522262) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 6493974567954688507918) (lf 1663147) (lf 1663147))) (node (node (lf 3422773267) (lf 3391869) (lf 882806688208945208) (lf 3422773267)) (node (lf 797232803100295312) (lf 981880382318821422) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 16845537300) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 675621314140225556) (lf 974947) (lf 974947))) (node (node (lf 12684894349) (lf 1035926877187244039) (lf 127557308317776) (lf 12684894349)) (node (lf 1515577) (lf 1026922976333365306) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 1130531062436134972) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 6493974572352735019030) (lf 2072827) (lf 2072827))) (node (node (lf 10847144907794660253702) (lf 126452897726540) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14161584323) (lf 138553901154406) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 87970325725196) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178789) (lf 91269800181786) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 10335518746) (lf 1335431)) (node (lf 7046897705) (lf 981902375571374166) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 1080983764853276748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 108861046964236) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3514795) (lf 127554355527716) (lf 1155085)) (node (lf 34637904994343) (lf 963864884029259820) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523156041) (lf 1022401787203895308) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 999890386271125518) (lf 1957999) (lf 1957999))) (node (node (lf 10256777027746147745798) (lf 11543830572) (lf 122058407903292) (lf 10256777027746147745798)) (node (lf 1482805) (lf 9298239972726016966702) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1022431475360464928) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 7010555462912068419604) (lf 8121131109) (lf 8121131109))) (node (node (lf 1288063580436119566) (lf 638981) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 94905178124557991190806554) (lf 15033172044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401323098144) (lf 122059750137936) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 14093884496544902529086) (lf 96767089967126) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3309885) (lf 7231979448788838760480) (lf 1351813)) (node (lf 11745468587) (lf 1080987064797626464) (lf 11745468587) (lf 11745468587)) (node (lf 5973286981) (lf 1117024657037197388) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579047833768) (lf 7969660050658608447502) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 95667176464518) (lf 3359083) (lf 8560118009296671146032) (lf 95667176464518)) (node (lf 131404458762415) (lf 8855473077860397006892) (lf 131404458762415) (lf 131404458762415)) (node (lf 131956429430984) (lf 1022405085873045518) (lf 131956429430984) (lf 131956429430984)) (node (lf 17114718383) (lf 7969849201842958352398) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780631) (lf 11678048302) (lf 7674737355146901635140) (lf 10805780631)) (node (lf 99517816152213) (lf 981883680853688372) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930329) (lf 15235055652) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523817079) (lf 7305793440084505690132) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013838499) (lf 15435874309) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 1859806) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 7674728322658879438870) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1106053) (lf 3490127) (lf 972865486616985632) (lf 1106053)) (node (lf 26941055082509) (lf 1135033558995271782) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1135033558256894030) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 5903651735997144842254) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 3506547) (lf 122057602596912) (lf 14026940559)) (node (lf 62125695688721) (lf 131953073193006) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241853523) (lf 1022399588717477908) (lf 6241853523) (lf 6241853523)) (node (lf 132506789224625) (lf 118756785979406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698373275) (lf 12080685108) (lf 118760544075846) (lf 14698373275)) (node (lf 12819308711) (lf 117660227125306) (lf 12819308711) (lf 12819308711)) (node (lf 1126021967331868874) (lf 11811971120) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136905641107641) (lf 6493947550754970746902) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 125906229469349) (lf 17046757502) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341807) (lf 126458870415456) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229092) (lf 7969660049559096819724) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 14899396630) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3227993) (lf 101166076067876) (lf 1138699)) (node (lf 103915728511117) (lf 8486313016404165951532) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 8855473103149164445786) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389533805) (lf 7231844330904412749838) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 3506557) (lf 114361557975096) (lf 14161191059)) (node (lf 1080961229026295952) (lf 8043744282121173909550) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713788950) (lf 1022431474689376278) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 811059) (lf 7231817312605183361044) (lf 811059) (lf 811059))) (node (node (lf 103364831690900) (lf 1116991671687872519) (lf 127557845188696) (lf 103364831690900)) (node (lf 11511308765289616048152) (lf 981886979388588090) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025195735) (lf 16845865020) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072701) (lf 7231844335302459260950) (lf 2072701) (lf 2072701))) (node (node (lf 15503532199) (lf 138547391594572) (lf 15503532199) (lf 15503532199)) (node (lf 8338874188302428700867) (lf 139654083887216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 96767358402586) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3211577) (lf 6936714450018637217824) (lf 1597579)) (node (lf 15637749927) (lf 1035945571099918422) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 1035951066443415628) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835915945) (lf 122055186677772) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887797121270128132100) (lf 3457381) (lf 96768163708966) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 1035922479140929580) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412361) (lf 1022413881831981068) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 792711605917188110) (lf 7584210991) (lf 7584210991))) (node (node (lf 1253401) (lf 981879282806915077) (lf 999906882167013438) (lf 1253401)) (node (lf 29140480991253) (lf 12080218164) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 1044959918857977888) (lf 66526963769431) (lf 66526963769431)) (node (lf 1024117) (lf 7231952420594004721684) (lf 1024117) (lf 1024117))) (node (node (lf 6509830169) (lf 14362402902) (lf 6509830169) (lf 6509830169)) (node (lf 103916399648939) (lf 16643981388) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025179297) (lf 16846028880) (lf 123710025179297) (lf 123710025179297)) (node (lf 140204511576254) (lf 8560117995003019984918) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 188423) (lf 3342661) (lf 104464342564896) (lf 188423)) (node (lf 11745452195) (lf 1035953267547095140) (lf 11745452195) (lf 11745452195)) (node (lf 7047159881) (lf 981902372551442510) (lf 7047159881) (lf 7047159881)) (node (lf 1007725) (lf 5682272792713718054926) (lf 1007725) (lf 1007725))) (node (node (lf 2214731791) (lf 3539307) (lf 855780692398161968) (lf 2214731791)) (node (lf 105015105872015) (lf 102266258800686) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080987069898621072) (lf 855762001170251790) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129722499121) (lf 7305793436785970806798) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416393365) (lf 981880382318559239) (lf 7969930296323065118788) (lf 12416393365)) (node (lf 101716973625493) (lf 1144013269854945332) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117012018962432152) (lf 936839988602601510) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800663) (lf 107762072190996) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 16107217008) (lf 1351717) (lf 1351717)) (node (lf 1423205656064065580) (lf 131955757547606) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 57731139018789) (lf 5682236762817187397644) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 891795195766030358) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646727) (lf 3244369) (lf 10738171936) (lf 1646727)) (node (lf 59926403915789) (lf 1144050653250650119) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107521091) (lf 1135043453861691470) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 7010456380421731205134) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 3408249) (lf 7674692312553558081592) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 95662746730542) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241853461) (lf 1022420479438716948) (lf 6241853461) (lf 6241853461)) (node (lf 1085498367919390896) (lf 127552879132686) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805797013) (lf 98961147199495) (lf 127556637229126) (lf 10805797013)) (node (lf 12819259543) (lf 126456320278586) (lf 12819259543) (lf 12819259543)) (node (lf 9224371956382669815962) (lf 1022420481854636088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905573990584) (lf 7231817313704694988822) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 8412526037914533249156) (lf 117656804573260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 139653010145376) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 7674521151578461880332) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 6936696432321592819738) (lf 3326231) (lf 3326231)))) (node (node (node (lf 5033271307) (lf 3440987) (lf 999902482375606308) (lf 5033271307)) (node (lf 130304812884133) (lf 11543347244) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 9371972933313251541088) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 999887087736193038) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 3408255) (lf 12348784696) (lf 12013756563)) (node (lf 3959840803) (lf 8486484154289517969454) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748119) (lf 15234940950) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 6051252713483388846100) (lf 2007267) (lf 2007267))) (node (node (lf 2214813719) (lf 12482723845) (lf 15571075176) (lf 2214813719)) (node (lf 16711622825) (lf 8043744288718243676218) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621479638) (lf 16845930564) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 114852565098911132447113276) (lf 999887088273063958) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503581351) (lf 117656670355534) (lf 15503581351) (lf 15503581351)) (node (lf 6778626117) (lf 123151745400908) (lf 6778626117) (lf 6778626117)) (node (lf 66527500755017) (lf 792710506405560332) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375405) (lf 8560145018799807512602) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p39286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bee5ae83b915114be64d889b500e94bde8f192db0dfa1d74316862b1aee4be497b83b717cd4be63ba8b5ca5ef1c2437e8b2906962f9c01a866d077226d4544807505da4bd60538288a3c74b6c38487750dfa4bcc3108d7723c61d7c6b28141069633bc1918b28a3c718845f3862123c54bce37e875b028e1d728f1d1e3076e2d72978c41114154bbe2c88db0a5db15fc6dc52eb8fe21eba96dd2db17ce1dcc6d892e98ad215cc60a52e78f62236c42f52e585da01d23f9c8db0fe54b6e38286610eea1bf431092db0db6175c13883d2a5c7035c03a52e1920622ac94f52df828e01d296ec68515114b6e382872d0c421d7419c85d6a5b308c41dc8392a5af0b9496ac6b105914b4e8ca871f0c821de2968c3932592153a967c4cb07e61082966c36d06ca03e409c811ca5974a842ae867109a6134411e8239004d46861e391a0a4e71dc435b9272a59320c441d8884a58f1dc4359879ca383470443d52c5846208d40e248b981be06a2438c8e310e112f625e88b8a587225c42b52c1828e089c95fc0e300e94af641d88309157232c45552318ca648c441652bb91f6209c3c8c7690f221bcc1c752b9911e165a95bd1c711d94ad636282cf05894ace2648546a5631db40a6854aa55f01cc17c52ad8822362a955d2530ce14aa6478888ea47316c491c52a78e7a1a843c752a583fe0b1a951c0d501694a86333870b0ab94a7e20885e2a4ab225492a529d844e0e1a94dc50b06d949b62268074917321f445c926ca53317dc36c525f8eea46241d7918b06260c5492f51bd8eea1e1c3c4870323791ece3d98054a3131dd43378245048e462294bc7eb1043236c4105295844a18da949c0af1db94a4645c88f110a120964458824a51f17ac31a528d8d361e3a945c8bb0ca54a26357879aa50f1e1c3808556a50b1dd42ac870f07611e963d288eea507126c36447ab8f5623b43bd5281848219c293fc77507c61adc3d0527d91fa21ea92ac76b0a96152432492548f2b1da43ca527b8d4e1e5244ac76711f623fc3d587a511da21f493d47a78f4e225290cc05524320dda93dc54b0a92190437487788a7b146427b45398a7201c429e42f584520bba178c2f500d60bc293cc7690ef249de40692758ed21cf435087908bcf16c42f347818d061c7c3c0527387c61e72938c3e50f3949be2da85b9040122de43d88b724db151c37a8652a4d71eac45b865291071e9c441478b8eea1e2a934c6830ad6499e3b492650ef246de47687ab10f623ec8db526588ba1a9c3b486e50dd21e3c92d8546a4c723c443e525f88ca497a930c09302b2497e2318026a4bb1e3c92dc4bd10f9496604983f50202009a92bd23d12014956378878ea4a716dc2dc8026a4a31cfc3c7524f91ea2136465884ca49b1b14925c8ef11e22312924d18f1185491e362880711fa230a922c4c70ace151a3c5c3c90f15490e34d92418ed21e4291fc5b30e5e1a3c2eb480da44e23ea3d4c7a9101948f647188a8a4770f1c1d45199a332194a91cc4110bcd48de45588cb10e548d606d82f6a4471e5c91182a0a467194c4409231919622ea917c4c509e91e3e3b4878ea45b151c23e922b90f623f4424522990f6489e47e88ec9017232c40552258ed208cc1ec82a90f2e488e40588cb1205488605c80b7003601a408e521f81e2043a90ec3752437015490cc8230f6723043d9521786221c4407e83668bd30fac21142b3809217a4159820086a300dc10c81b303bd0d1e1a3870306a14856265855881eb03dc07a8710a4270c1c1d45211860a0d9a907c443097548362d086dea40f03cc1f99206a41713ec38852098202481e2a984d4a40b00d409f8074a40706cc0ee51fd809647f2900c049046e08e410051ffa3f619c43b9815ca097086c10c8284a0834104217842d208541068258435208147f61f88420a3f71dd411d8670a3f3012410e8074a3ef084c1b851f582ca05a478251f38aaa19c28f8c8eb101d47be025844700e947b683186c120a947ae2da91e98ee21c428f3c15f02c60d3a8f2c16b02de0d3a3f8c8eb0fe1478e1c28621165147860a181a8908323a442051df8ece476c2a5839110f61bac8eec7ab11da1dfa8edc767104e20bc3d587a711da220c2a4854b0dd219043bf51d987ae02bc0cb51d78ede1a3c3978784a3ab114403a51d3a3a21dfc47687ab104e233c1c7864f0df5474631e86430df60e3c8e7c8d311c620aa8e6c0690a75472e42786530f4e22f28e4c4c50a3213d28e3c8fd104d47168d58790a38746c42ca51c191fa223225ec7a511fd12de25b806d097946fe24c845908f9461e8c3855ea34f16bc3928681234d46f632e83a8a37714642ca51b98b6617528dbc7690d4e11743c786f10a8d46d6225875aa36705341cb51b1a31e22328d7c7210d0a0eec3bd51ad8ed21e4c3ca86e50c761dea8d5c8ff105323c441451a985fa0e3a8d3c1c30b8d469624c8594a3471da443d887d0f561e9447688ff0ef218ec3c751a184760eb28cfc14d0466152437c8396a33b1da4354822f0f22466e32988ff233323c445c51978e2a1a0c3bd51958ed6131c2b48546a3270fac220872b080d46463b5814d0725463e47e88faa31b1e9c482518b8aba1c3c1d751898aba461e26884d3004d46162da86b503fe17d28c1c3f10851460622c8411091518c6034806f05f118be31780730c61) (ReplayFast.packedGroup 6 0x1d9c019803903561d9465889d5126a1aa43d58981076e08cc17e83d9071e209c41688fd119623b445d877f0ca6264c23684691c153a2e3bd92272575215646588548f570c3411d923a8ecb273c1ea867d0e421d9c49a876513020edc11982fd071e1eac4134e878ece49dc3bd44fd89fa1c42741d0ad0bc244f269dc72d1a751d9601980370ec936a601a8037060e0f0c1a7489f8656207644f88cb103936361e990809aff00cc01b82e5046e0a1a400c89d11c620026b5c6650dbd359611982fd24620e3a6a4c43b1a5d35168e786fa9a7700d401b83051a75201e47e88069a770df41a64d39840a3512697d30300a934b67418e8b0bc23a1a677c055260602823b2c23b0ec93386030806505dd32c6357879c994b1ab42f74a618ada46ea43dc87b11fa22342ca4a2fa45611e24c7c52d0eb522de2d988b6915322a44718852921f0c341b248b78e5618842ea4765878e0a2a0d5c1ab006600dc69d8d6b0cda329436b82870c2e16bc3b987710eca1dd445b867f121e28bc530898f14a624bc22d82310d42194c45d88cb11024912487c5f7121d2616465889e9237357469c8257196122de4fd89ed130a27dc48d89e10d4208c433e871d0772276422e856923ba22da652ccef0355243e38e867d006a00cc01b80390b5e1d9438486fd07fe15cc2e08ca519c234bc44e88e311e61dfc1d9825d064e0d3c4874cef806600e44c98d9f1afe11c46584c738ee21dd415a83e690ef1a842f147b18b1216aa330c8db0f620152257c4af097b4b9c02a41aba6121bf497e8d3b0c5a198463986df1ad612f469693070c2e17dc2dd87650e121ae43a18d9f1a4621dc3ac8da900ea14cc09d814119de4c3c6c6842f262a00b4680803f1aca04bc6cf80cd0cc21b7c986824b05ca35240d593171a72083c19292eb80aa4bac0e253178e120d441b453158e3a19f42d7834d069606fc1d985c30ef64c4e44e88e311e54c363ba930ca61f33bc01680cd0e121dd437e8425004a0fac6bf84351a920b940ee834d261b0f4c8f88d769a93340401f8d65025e08046a48209243936a606a82e919aa1dc43ba818907ce35ea43bcd9f0dfa4c1c69180cd0e8636a421d81310b2612bc42f88db10ee14a427787730ee216246dc53098dfa4bf469d862d0cc231cc36f8d2d260e185c35c87431b3e348c066930d0ebe36a40988593261e109c98480d5070201d2987cd9f1b5210ec38384ef0a5221dc46d885f09624c3c984851101aa4c4609c8074a61f17a46bf846f1b614c36986853300ea035498485011b714c363b98771084e4c2406a80751b7214dc2bf530b855e0802983d2db23c61d7a3eac8e90fa94bb629b8074a3c7050c8f14d2d808a012c696875925da4c2498348d191e2234437d53099b3e36342428cd4a60f1c1c023804b0a2228046d484f31b194bb60238d00a3e347c453c83b714e547c61dc83bb16391f2e47587ca98e74bf46b58d3b18e64bb23ddc7bb23e20b82976c5bb25da36a2982c05501324c0e97987ae8fd71fac0d152ed881635fc26e8db098e731cc25a8db90ee61dc42c24c738eb218b46398d2d260136f62b98c1298e731cc696c049008e1c241b44c738ee61dc403a853325d930862b48bc6897b34ec31692fd0e12198437e8d2d0dbe12f43af8dbd26021dcc6d88821904215842b38c20904331cc2b68c1a9023208440853018a6e4bbe25a8074897b198469686df1a7618b497e866d097a0f54977838100ea035c16487710eea2d9497fcbfd07b22b6a977c3d50e124b86023804906d912f669d862d25fa12f41c092e0897b4bbc3308d2d0dbe34ec30b8d6b0ee61dc43b28775096a2ff45e88b6515222fbc5ee8bb317421a8439e82310d0211742b184bd0f2d4bbe69d87590cc234b436f86170c5a35ac2dd92fd0cda0e0497080dd05124bbc14352f98e4a234e47188d30df54bbe3b987710e0e0ce40ef8025002e01d425a8d7b08460d6428892eca38b236c43b47c591d21f12696cd3b1ad64bf437e91c50ebe0e0431686fd0ebe0df469692e193a601d2696c5bb0eea0bb40f18b650eea0f4c5488b31076a070c69652378e8213d491b85e2a38b47143b88bfca38b34ec3ac86d70c2e18b42fb8d6b0b7616bc97e86b925de162c29b852d17864be439f87650092295c8e286a10f2e4b8450952f980ea02ec06d80d5081636c46cf8cb119aa35fc015847500f210d4258809b25ef2174979c8eb0f754bbe5ee8d3b0e121d646de92fd1a761b5c31692db1b3e4bbc69152db828a478e06f8074a38b1c241ea83649b7b011c02483689a7735ac97e87050cc21bf436d86d90eba4bcc11380e31a7636f403a91f9009617bc6b78a569a7734ec6dec037007236f469c85bf1afd34ee07186fd0eba4bcc69d4d6f9b7a35242f08d8c9a77198438291f90bde089c03a804b0eea260c4dd8d6f05ca245c1dc8d3b06fa0f4a6b7c77113ae1cf4350877513061d9449b83d904660df44ad83b705fa47141c74d6ba5fa1c1433087750dfa4b6c8f192f70c421b6c36c85d50eba175c11380e3007201d48fc804b0bde274c4c189bb1a760ee41db891703b2256a69dcd6f1a7617846b552f7a5fa198497b92f9044e18b436d52fd8cc21bf431586d925f7113c3ad52f9a3c64b6c97e8be70eea35dc97c82ed25f54bf68f192db0cda19843ba86df17ce35dc97c80dd0512)) (q (ReplayFast.packedGroup 6 0x467a8e9c76723a540960229024a3eb16c491b51e389664c028e8d2e1259946ce3b392d2a30f1dcc8c3463f8c7e47422eac5b30ba9462e3a0929ea3031dcc9434d2d8d52489247ec775231523c63b691b291d71a8c8c048578b62215a3b2c7710ec923a63b8927091c71db469648778b6221da470c0492615236e11391e291b300bc96248d78eda4b6246ac76b2565233e023922091971dac92248c189f6481a458c16123e9229627d920887271db41c945c18b5e1702083c02d020d178e2d885e2838f00bc0e341c5805e0712200c03108010276015809c813f00ac04f40998056026204dc02b0135028601580a0822f00fc08b40b1807a02c20f5c04103d507b602081ec83d301040f441ef808207ba20ac0430829105e02184168827010c2094419808610623c9c7690f2517962d885e4913723c444d481791fa205a44bc8fd114921b647e886c8fc323f43f047f591821fd23dfc8c10f7d218646088b090272304409483b918221823ecc8db0fb11f3646d87cc900b20ec4024875912e21d2435c89710d5213e44b884e8fcf225c3f348c991964a2a45ac8cb1191227647188e09037238c40d486791c6219a444c8e3113920e641c8888907f20e441f48b3907222d2431c83910c5211e41c88469117222c4594837911620da40ac88b10291ff644587fc8fef222c3fb488791d6221a41ec8eb107920ce4758832860723a4181400991d200223fdc8e90ff51bee46c86fa917f235c37d48bd91aa1bea40bc8cf0df5194e45f86528f6f22f43294303902e0c0a02ac7b700a91ed63da80548f5f1ebc02a47ad8f5a01529a0c3ff0cfe1c8c23f8097051606fc2e34831906220ec99fc90724814cf61ed814d07221be43b483930ca21bcc325924110fb23fc478887d0a9d49ee3b4927a871f1db41c743978eda0e5a1c8c76d07210e563b683948ef31d9c3bc477f8ece1dfa8cbc767232d152e3b5854a8a9f1dac2a745478ed6151a2a4c76b0a9115363b5854c8b8716bc2e145c58b5e17122e3c5af0b8d4c960259324a64701149914cb18ee232c2951c045254532962da8ca483571dbc0d552cf80964b3a8d0c77523414b5e11b92d6a5131dc494442b384360aca90fc035243d17a602585e8a6771a9c92852158ee64852909c7752425480e10c920284030124100442580961092214c04b0851108e02584228843012c21044278096109a8c1c04b23051e7e3b8879e8f3b1dc43ce479b8ee21e6a3d0c7710f41077601b81dc8ab71dcc2ad45598ee615621d8c7750761157e3b9855e8aaf1dcc2ab455d8ee615723c3c76f0f0d06f62dc81bc87ef16dc1fb40b9808a02e22fac5b50be90476023811c816f011405b40b3808a02ca05ac045016902a601980a8821f00d408745d78b66175a2edc5b30bb517ce2da85f28be316d42f845ef8b6a17ba2f6c5b50bd9076e01b81da83c700dc0f141df806e077a0f0c03703c1101601c8404881300e420444078072101a205c03908150ea63ba83a887571dd41d543ad8eea0eb21d7c775075d46be3b391ae8bb316cc2ec45dd8b6617723c4c76f0f111e163b787848f071dbc3c15327808a4c9a98fc767263d3dde01b8f76916f1a2445b4d7f8d1a35fa950c773254149be024926ea32700e48c95291a522194a3d1c25904aa37da004c7a3001112be21784aea04b02cc046808f0ce13fbe7f7902503023a6299ccedf0302406a413c82711fa23743a45337a1ba43543a390b8a66b2fd456d82d315214cce21285b707e61c42998c669048e0914388932f899a133c013532da06a44442c99114a657008c00d8466a6530fd4233801b09a946360be8177010a02a242bc6a10bc91e5e3b486a7091e1e5c8c68856a64f035c991532587e2108a991c08f01694c8612083df059122ee2da81ff11754c7e3b5876d170d4c7639586210eb54c6e1d38670a6331a040e18260a62f012c28953158b5e16c4642530f88b2126424750ab9d7a0a6485552fd87024bf28bcd179212616fc8a64e839d06454a986c38102320da22eac72b236a1752810d0470b7e4082981c3f108c64c0c2c453098b5a4bb629a92eca60f04ec09c875ea60714cc28852fd86fe01d27f1cbef08222f0a7bbc05d002e077a73bce771eee062c7f14fe99fd23df40c58e7ca5cf463c44c52bb8cfa1c7411983d925754aa60e1908491df4aa447752bb8d523a2e3b38e8aa47704ac90e52278e0213fc3af51dd8b5e226440c85c3065617dc1b7875ca39f1c7433e85af0ece226440c88ed0b8e0cb4271877e9c171c7433e877b8ece1dea6c6c5b51175015e70580571afe273c01c88b7006e0c5c4d889130776070c6c681ab139e015c01c88b7136235fc48981c304821ac401b830d07be0ec40ab89a3239e264c338856b1a65473e005801108cd200e4658802a3534204798832521c942b622e919480af015c705cd3b12ad1df63b3877c9a5b08cc8d448fb873a05d245dc617194911a6133867080af00e445b805713610a863d581e5059e0a8202bc9cf062e018403281ab08d20bbc3d5805707a600dc48983bb0386420202bc7210eca275448981c3126a0f7433e876713721cf449a86a900ca015c00782010b5e018400580b3117617dc2e1889911fa23ec3cb48bb9372015c008803700ce266421180af1a591eae30b86ad0db51d961f08cb088d3273c33e85af0e42) (q (ReplayFast.packedGroup 6 0x8840ef524da49a1de2a6cc71f0ade1df2a6bc0df23c149b601c926ca9ab174420551f1a3e22cc454883b516c9534e04180a8a9a3132c28748e7913a1d2a43ac87511cd533e26a8710a99b2a3c1dc8b62a99718ec92054c99a8a238aa63c81711b95316379838ea9870d5c6524f0f827e0cec1c34d83805a00c40178f0e9a83360c6a085e11b4931ce06a82b518e64092308c7b511161842a60c6850e3e1dea5a7c7190e4e2d3aa5fc73d24ea495c43b522d888248b2a5ec89d120152ee0d681c4a97309cc0ee45998f2a46c42cc54858eea5212a53c30d294d52de26284e8a96b034c05b47d7820e1f2c3eb54b38d524902a58c18b1ce952be186836690db1464436853ca8a30904a2853838e3e4e0aa46c30d07c25234a4754ad861a0f841d554ab8cfe5152a54c06905ed529e1ef82410761529622d847ea9471cdc3c954a18e521d6aa4fd331075152760ff836ca93703e408e486d8b2e21b444654998de2525e3248546a92b08bc152538186fa4e02a49c23b078e0ea2a48c7950f2618ec3728778a91f0f843ce548d8cca0ec2a45c233232152261ed8b60a90f1a4c3c25485861a1c429f1c51727c551963969464a9071cdca225477910a220c95e890528ed48263549208a903114c31c547f83861c942e1547d8ca20e5aa3dc14d28ad51e61ee8792a8ef0f6c3ca87930c961bcc1cb547387ba51caa3ac3b711c551ce3548794a7030c149c054718e3e1df2a37c7310f0923a635b88e8a8db1ca43af546b8e72234aa34c30f0401519e1eb823311e151961be875ea8c70c141be8348a8c308dc144545f8e661c42a2ec0c50141516e0a68394a8b3070c1955457898e1522a2ac3ff0b8d514e0ec834ea8a30f0c9095433878650caa27c3072662484aa26c22105ed512e22e86ab092551261d08710a88f116c958538b8e664e2aa22c779101a1e4aa21d331075d51063268546a86b1c843429434a87f020c013543d8d0a1de2a1dc51b09ed50e63419384a86f07642eb543587761dfaa19c307075548de3559236a863091c1d6542f859e0a9605786ab054950b640b88eca85702bc355930e8a7b131429e54298e2a4daaa13c66f0511509622e80af0d56123aa11d1db07214aae35b879c82b3056c0ac83a7255550860a2854300da06a2a0fd2290a95204640882e0a83b01a4260541b860e0d2a9d1c3c7274509fe13f8670a77713149dd540b8d4e49ec24c940b261d50660ec94178d221772a0ac15724bd504e349941187a21e12a07c4c509c9503639f85190f2646c42cb540b83121662a04c3070e21501e433889d11a613a418d874ca80b10f410b84bd897a12b2a01c883120a1e4aa00c7370e2a468a9ffc7a50ef14ff633e871d0ef14fee04680b8a7f308ec90953e5898e4f92278c4f111a54fde38f873f0a324fd69f58596a7e70ffc23c53f18e224fbe1f78404a7db1acc3cd53e58e3e15a48d1d1b32346151c47f93e4a7d7223c44687a5231e4fa63bc863b0f1d4f9e8c7854727cb19243c753e38bee1d6a9f0c3ff0cfe1c8c26284e510d221944c2886d0b8213d49efc5f7081a17b29eec8830a914f6e0578ebca7b320343bd53d78d6a17b29eac1b703b521ae43588f6a7a7035c16453d187d610829e7c57126d612649acd35911ed4ece33f85190e4613142b683ff09ca11e44268868a32b1c5439d939f0a364654206887f276617b29e6c7170992146c9c653cb8d66111422985eca7931acc2fa85ed043e18e29e3c1a70b594f160bf8fb2a787415482884851d014f067548edf0e8e3b5a41ec83d08014efe9318546a77b20fc02a53bb8a3613d29dcc68f0e5e1e0a9dbd18b0e924ed644b88dca76722742fb87488bab189c2ea53b18ed20f6c17e924111a223fa9d7c36f06914df6347937ca71b0ffc9c653ad811602ca9d5c7a511bd3b2e0578ecaa753051c2a153a7845618ca9d2c7170bf61d2a9d1c23b075d4ae68d992b8a7430f0c1d748ad88ba132445388ad24c64b0c43a854f0926062c27c539f8992146c8ca84f510e221fa9cec8150f694e6e12083a8a7334e142a5483187b620c499e53978c661d6a9cac1c323b94e4e04580b8a723418c82c874720610b7e3da881505bd4e3e2fd92b38cfe4aca9c6c5672616232a9c5c1d906914e2647f926311954e1e7d984f322594e16914877ea7071a143bf51b3a4c61e948d953818e5a0d2a9bfc1170faa1eb29bec72f23714dee04592a2a6f3022c05a53778cb61e0a46ac56308b623529bac6b70f354d562b19354a6e71adc3d0537185fa0e5a9b7d1c10b2d4db6272886b11414dae2b893698d061de29b3d2290ef923ae24c88eaa6cb1c549b1c6830ad64d5c9b0d2290ef14d7e06b80b6a6bb2154440535b8a4215842ca53598f4e16528ddc56f23754d5e264856b26ab116c2a353538cc61e6a9a8c8f510aa4c3a9a7ce81030e39529a6c21324394d2e11081e2a6931ca43ae5347845218ca9a2c4c7268711742a3530b89ca4c06433887ea5b31c642908748a5a7116c2a552d18f6a205417052cd833a0662965c577258b132c2ab52b387fe170294fc67d0efd4a2e34982f0a50f08cc1cb527190a621c427a524581aa02da91bc22f119148b61f58424a44b146c3a448cb88b6232a8eec72523b912be02184ae99df00ac67752238ee64b2a910c76d25a148263b49222a40f1dac916519f87ae) (ReplayFast.packedGroup 6 0x224054409f813e53d4a5d561181d20c94083560f80d201c425c560d84120dc2b05c5cf06a1582609d85030239581e3da882506e1581602084330bc21ed43fec7fd03d9580e01281deac03141c07e811ca39b01b48e655ff840a06b40e355fd8456088c2eb53d188824f428eac0e323a957ee2798cfc9abf2f542fc8bd699bb022c9294cdb99b634a46af832719b9504634986ff282157e614b82dcabef26541ff89b4abeb0c8c09581069a6b17f45f04c378b6a34d41ff8c371a7317e46184d358c0617ec1ff8c2e9a4b349469c8d34abe70c9ca5d55ef81a257baa6dc03700660a2a695c07b0131337e2d985b929b5336e6958cdf0642336a695c323064a34aa692c21104163492975c1ad25d557c606280cd1951571e19f95c6abdf020c05955d9888a5762af6c8c9105a0e52af5c06b00d20e1aaf4c07100e60e1aaa4c6752a91579e2fc8becabcb2ca41ff8b1eab8f16cc2dc95c69033471c40c4d138b7e344a67ac043007e33d2968c0cb25a1578e38585b50b6e108c28855e188a618d2aefc5b30b7208940ef55dd85da1b7aaedc5b30b6e101a445c88b0f6957662da85b70a021092aebc449080d575647f88290721574e2d985b500be01743194a398b6616d451a8a330bf228e29ced39d05b9573e0a38075044e573aae8c3510589573e1118286ab9b037425c55cb84020da297dc6ff08a24beaae4c7fb0f59571e11181de9b471c942df832a99f7361c6d184f319f5571617286daa86f16cc2da807100de18ca999c885257a0e42947c3d10e5e1e12523c15502a2009a4b5c69b0e6e49024a5c733286d0d1601f83451ca917363da882523ed0b2632a865d0591141634891b8868b010474c80431d9a252c1ad8ea90b9a1cb439985051dae25ac22384411dbe0d14764496b8e661cb40208e9900863b344bb8ec9251e3b7c1a2ca471d1a13841a28e3c8a0b04ec28285d3888a14fa2e6c0411d320d6c754894b00863b3490f8e3d0b9a3b5c09d8505088a14fc8c9872b0ea63b241a8896b1dbd173690f8e3d00863b342708ec90882487c71e894b00863b348c983eb12ee17342e98edea51f087c9474a478e8e16fc523497787d6101a2e9c94b00823a641ad8ea90e8e25dc27083251d923a342e9840692d73a3419285bf12d5252e0208e9900863b3466a894b02761414222853f008e0d841ad875d0bd64ccaae1c3f30841142628487109297252c0218ecd0a163b7252fc7cb020d252e76b80411d32010c76695c50bd6570c76f836306b607fc75e92c71d521d1c4a583dd14bd57160208e9900863b3466a8cd306c21c441f98428ab8717ac3ad521f826a487aae0c1b303b556fe1898245075156f62ee8225237156ee25384a315bd557e38b955eab731b543678670ab6f13242a755b587c21e82aa7d54f11b956ce11181e2ab631ab430b86d8ab5f159429092b8ab5b1a2c1e2946eab5723743a65439a6ae15aca1c51a3a7b21e3a371c56523451b8637186550dc1462e2d8918aab5304dc08e55a78e1e154cad2d1890761568e3bc9229268556868e0935aab3f1de49d58748ab3b15f43d0559bab061b0aaccc443084d4ede34e85b10bfa4edaacbc89711d9565647a88b50d85564e265850cab23154c92f47eb8cc21faaac7c459091556363018748ab1715dc90a558984420bba407c0c705ba0264979880eab0f55743a453b58e924ed42f15585a482192c1c75583913a231aac0c30d075155fe23c84950db155f630986ad0db155ee44485c2917b232445e5579930a2202450c5c108f2213e42788a0a36b102c22691b4aaef15e43cd5575844a078aab9c44d081555c6208933b12062154245556f882247d2ab6c7712ad70c14388556984620e3aab3c5f7059e1b12aa4c69b0e6e180caa49240a75f240c4808985113a170c3a581bf275d5556aaa8902aacb15dc286556383b21a44142489b91362312ab0c8e71201557e30185c0aabb226c46f555b828a556607081a8aaaf0c2c085834aaaab22d4362555382224842aa8c37d2421553e8c7878eaa9b1c841db877aaa97050429d54378d2250daa27c775289d552692486c2aa8f15bcaa2c71f0ef12aceaa1813b023a13fc1af954095632ac42b0856f15652ac655885691569550e07d80fd2a831d4c388553f81fa03ec38854f9827653e2a9ec5f50c6554ee1898245075d54e60838371104a1f420f5c5e103d554de01580c90f5954d636886cb0ce154ce19f810eaa071134a8155318d1218d2a97c7330bb91f7e42387deaa5b1acc3d0552b8c6e01bc2a055298e5a1d6aa93c0e3098154960348540aa47037425f54a980de52a2a90c2f7044e08a43b1551f888e109aa8ec1450a81546e360917eaa331d6431b551784420a2a926c677249954562198660aa2701cc17b5511860a0d92a87c6b503fe17baa86c65b0cde0a12a85c69328dd5426107802f007e04943d955078456114c3ac8638aa0b102c202853b0a7e006431492ecaa07172420354d381a2534a3ecc7d9022d540607f8710a9ff008c21054fd836e077aa7dc5cf03bd53e6282811ca9ef0d8438854f58fee1f02a79c5d1080d53c62858420a9df07b4a76c7fb0fdd48b61f5922d0c2a101aa75c079016153a604180d101691e468c791c70f21539e3868368a9cb1db4a7094e3919220b44818790a9c31bbc37b94dfa48253768d5838ea9b7)))) (q (q (ReplayFast.packedGroup 6 0x321c2fd8c8a991b180c64657298e460ffcb9492d2ae5f26144269340ae5b19d4301955f11361b12b95c81711315ca6abc85c6ae4f0fb420457258896101a819c69f0d893e960be80db23193ab67569033030a3e92b91c1d1004d59ce1ef9672a17f0fb420250bd80aa218c2554f17a17e3c5c26f90bcae431cec28d874cae3f050408750f98096107c01350ef843a0802792d0f91e4a1384877571d81c60be21fac3f509a94a16942866f0ab50e8638783a10ab95c6e16292a305995c66ac086650f415c5e3518411115a179ab8ac01f09a95c4e06a82f8ae231c649db570f8bba56f40ed570d9156179a9dfd25109924efc47f570ba4d6230ab84c22b088e18e2b83c68d0dbd5c1618281cd2de95c0e0ff96d906da0d94011970182720472b7fc1ff2a1e0d942fb836f0e955bf635a82c52ace17bab7dc5f70d8902369c980b9011a0ebab7cc57b26e95bde35882e50d1a1b6c14285f7037e5bc2b7ac23f03f206f2b79d50f230a111c8fed2cf23fa1572b78c67d0e3a170ab77d6e9148e15642ad84d32ddb119401356eb83fa06f2b74c4d108c6155aa0fc45b0ad6507c9fe56e7839a06f2b72c30727455b8e346823b05095586301956112d55b8611986a52bdb1db4af655558d3619d44b586032aa95b7ea4786652d214ad635a950f03fe17dc95a56c391da192cb61504b84761a3482556dd84765602150c2a11b195b6e11b868d0ce148860a687950f26192c32486f124415b668c28a5f2a1d5b5e8d7880d28e5065e35480af032e4902b6ac7890caa1e728c0c7890cb646029ecd3d924814bbe25992eead9b553495b9474aad30bf41da9568ad5b0c34b56550588965412a21c7752885527e3ba949e82b31dd40ac530387ea4c0ab65c7692d9919ae33596ca813f081404f5605841658121a0c13f06814ae62b092b8aa7304aca9c539f8e764e7a998c7752661481e22d9206a33f1db48cf540f8e3e503ab29d26f2ca555c63539570aa57114ca9554e18c8a53829c6c72327195b4e34596c6ad331124b4c561182565842a2fc5b328bd0276061809cabe70814af941eb841607aaa8cc22b2a3148b6226922ca36715a48d953a58e724e92b59c0db2d65077e11281deada30f3ca3754fb844a53eab14c1452c5158be09a962eac331674b0c557d8b46556aa5dc2052975557e33a955ea51f1a3c9475533827e54caa88c37d2a21462e351918aa9e31a24abe54eb888653c2a5cc0bd29d525de11094b890af1cf442b48778e7a21da470c21b11c122961f788a4868b00f41a24441888225daa0cc73328315b3e2219324835719640d545e9888217a2901c03724055b362d8919b24e95b2ea80809302b95b260c28ea6ad230f84ac0430b86165a42a30c2e528c15b1e1e88788ad8b4af447c877cad87471c1c756c18c4222dc35696bfac9617b2b5ed2c907295aee31d864329bd5ae605786ab07ba4904481880b10aa0aa43288492ad6f114c2a156b582be0594072529ba30a07fc94d52df844e4b7ab59c22104e60be2b58c43b019e1eb2b57c44f0a7d5ab61ef93a305dd5aae01f81270cc15aa6039806d05de1ac417c56a78e56175a001c00301615a9602481fd004d5a8e06b9378a9ab1134a6a41df8ba2077ab50c0d527595a7e35c84baad3b4f24317569b8caa199414256998072037403a8019080d204e40987ecad2f0374054569581ae40928eac22923a95a4e04980910ce15a461848026ad1f035c25c54098eea5022b46c153029e494ab45c2ad01aa4092a07c573281d5a2622c8478aa4b1c043af46ed8886108a165c06d2a490b0e16586650585194e37786ed0ca55a1e2d8869924d55a1630a950ead071e1c3948731165d5a064838794acff156c2ae84cb0b0d59e609b9679023a134c2ab567d839e06f2b39c30d2735065eb398196acf7034c9bc5679826e59deb00949b0ab959d6265857d0aad59ce3f38904a76f1d0428d93b6ace319dcaa6566f8d5a17b28fac4110bf247d2b36c4110bf647d2b35d6010e2159a6285811c90f31ecc43c8528accf4bccb21550182025402b32c4752cc301e4b30566380de01ac0d45661817a026a0f4c1ad03d1597e01884350f6559762228074acb71d5c07a56598b4206a2b2bc6b9096d595622281450a02167c29d4d2f80f603246979646aa17035c05a428d88a6542a141c2830cba0a323efc1170fbe105aa85c1452a15594e1888710aca3110c210562b828e58aa282c1db0a0a077ab27c1470eb25936229853e94bf111c210484394be210aa2fc30528bd592e1f5844108095926225853aac8f0324238809aac8b032423a809aac8701ec04d4413885e104ab20c22b00e958fe0a280d3035158f606c81a8ac77034c05a56398c421a2436d5637aa7e0472b1ac35f0e2158ce09d811cac631114210562f81e20472b16c3530e2158ae1158386ac53113c2d18540aa2b010ca8a5627801a005403a56258016004c03a562388ee026ab10c06900da150ab0fd53f2c1158761f684068683043c19883410e21022604380890ce1586e2819612ac33113c09d85030a7553ce22694f2ab830864ae0561780d601cc054801f0809585613c82f0813b01e4238809cabbb1a34aee56138276526aa85c03301b201d26dec7150ef50f361e6950a90430fbc20442b9857220842b78dbc857315a441042ad855a0ae433854f581ba) (q (ReplayFast.packedGroup 6 0x2f1c568856911c62c9cba4939e91c70edc471539f97ba15a45ea93fd11da49f49a28ba8a6cf10449cf4c4f8e32313c9b3584f829a476ca45536796b62f745e38b27309e15a41db9366b0bb48a4be3487590ea48929dbc71917b22ee45eb93b71751313e9638c4f17b931c633a88c8989f32c4182871917b219dc5e38569236631c43bc88a706de23b41b2927d03ca42b4bd28c4eb0b7471ca2d4c718cee1c643bc88f311da227493e979718e24d14627585982ee05f4042815cb0af5f8403a585587ae5b32b70c5b12dc1614e91b8880b0a32d6c5438bdd178e0ee4a6088ed24fa613aa45c3d72915613e0a697c6b09b055c9d1584b8ae64da2c24c57d26e95dee187977ab08f53a416358458d2208dc35882e50dbe1b6c14486232b99610eb9388210abd5bde11b96f6b08359d43319804b07f19bc231846529b6009ac1ed811300a0e74c1bc663306d60ee2be9288b0731a2c3c15831b062199cb3a48d7a56e235a2ebd7e10bad5bf641496fd233160d63c387010e0660d2c1bc4cb0afa157ac1ac157075e60ce337855cb0631dcc265982ab05f00dc01a834eb05b1a9c22c94e4b0571cc4ab5545586de0ffc38c888910ce515495981bf0e8e0d1c08284ecb0534e243c956bf8d5a5afabaec84d130a16bc33f975d2681497692e88caa5cf25ac9739776ad7f184cb5f91b8b04f0534a3b8548aaff19fc1ff845b0d5e1a2c4658881130a2134abf92b2b04b55cc20584490db155fe2fb957eb047220c4654d458b5e3512c10cf4f22e613848a7544191a6498ca2046fb8ed21beabc7d2a12f1e1572c0fd18f12d556160ab94a6a9c3180caaf84dd0e911bee32786fb11a64af448095848c9f193ca7056c5878659ca471d6c511c54a063589280b03b445488484e11e61606e39b93e4adb71ac4b6d58198e021452c0bc21b05dd605612190f8b027055ca1958118afa1e7aa89c06d2a253f3e82c8ed7030a3f3ac07c569301b4d84856580b87865b7ac04c3c90f11601e0ab9188b00b15f43cd5803878e2ac21d1c3a30ce1600630986dcaaa72274438851b2aa55e3e26884d32f1e19c2aa9d72106de554c27b57ffa592515abfec30707865fb281dceb91f5a061481d57f782225fdabfdc44908155fe60a68f9cafef0dbc908536f8ac24dbcbf557f58ac24dbca2b55a189465684bf557f3879259cabf8c14503515fbe11d9690aedf5adc229976eafdb0f8c9cd57eb8ac24d12bf4c305021a0dec1a557e78d6617b2a63d4c724495f96225840aafc71aac8e5d1cb2d1121ee2b6887aa6db15b429087192eee180c9b689850de223943a45767898e5d9a43dc49910f6232abf0c039006e1772b91c5b32fc1175eb9185d6afc3502418384cd2886175c0a981d1265d4db638c83ff26da5dda8e0d1c111954e36263938ca75357a49d45261ae3607e493057df827e043abeec15704824e82bedc74909ba1702becc5b10d46117446444cf8236133c08157d78c26543aa35c5b128d55eee28d92252f761392beac1070f9a217abe9c5730ad23072be8c72d060e4cc49d0538b87964e2abe7c30b0e215f362629764adfb193c37b838ea9a314b4a6841fb83f65bf2be5c5bf08015f26019803502e95f1e2b49456af8b15a42a557c38e565c3a9d0c30727415f0621e8660af7f1c042ae57bd87fe5a22bddc5f707f246e2bdcc12b09d15ede22c88c8af6b062c76c57b38d562322bd8c74909b2557abd7c5f72a1d5eb6024804b0be95cc634c9730aeab131cbaa57aba5ee12aabd4c3c728295e9e0d98200af4b1a642fe87390bc95e8e1e19414af431a442ec579f82ae562abcec157191d5e6e0a5819aaf3300b401884eaaf2f17f439c874aaf2b1ccca21571987c25c62bc9c14d2e655e4634e86c4aecb16c4bb256f5861e5bd2bc7c243047e009abc6c49b2d111aee1ff87230b5e116c2b38679130a213446492b30d7611e2a31c72d28c55e2e2a98178af13041427457878d021702bc2c84f29495e0e2d886a311915e062658710aeff15dcac9577d8d4649aaa52c56729495dee1888026a44b1c6491257798ca20e4ab90c7192e415db634e976caeef0ffcaaf577583fe0d92bb9c1ff06d15c26a8797092309489639d9224aee301c4bb7c06f0c715db624d86c291371a74301867507fe126caaf889b0d855daeb5e8f9caed3534c0ba464d8c9a234abb3d7591f395d963a088d2aec707941b78364aec317dc4a556e786125b9ab9ac4c70d3e08cc3b686791f3a5cd437786f72eb15d7e35985eeaebb08b4464575b81e6043abacc76d10fe221446992bd0c9e0e5ababc44b08093e762b392d2915b1044456918a9e4b15e4b774f1f9f3a3c7c792575588ba1532ba9c76d029a5cd62b3845b2e695b9e11c96e6aea30fbcba2574fae2a0572ba6c03700660a0aba5c15d01e605f22ebd52f2e86175aba4d4191296517cba3c3ef2e8550ee39d943aae8b50644a59743889a1012615c6790cea30aaba0c02302b95cfea80815ca8a71ccca29573d87fe5cb2b94c5672e515cee037806905dd5ce622c847eae6f036c0545735a4664b4a404c2a52e66498c40456c98d0e2322876c22705dd40be0b2833f05053e7679284df09c643b2791cf9d205d3c7e78f84dd1e453e76b648f9ca7f30f049fc5733898e11742a752838d3a4a0ab98c5fd0d89323e2ac855b0e1e19bc1d74c87991e) (ReplayFast.packedGroup 6 0x62ce2518c38a8ab15b4a2a558f8932563ac00c6ad300162c69f58594a997237c46e87a5231e532aa2ac89d28a9559e4a595672ac551f6a3e854eb15f19f42e357b78d065edac56c5af0cfe62ae3b686a904662322c54c7310f0d515629094550e99629e3b682310cf6232246cc60711b1563638b958cb14b128c2538c00a7134e249205221a67a46ac91058a3846e1ac417282c4b1434af4483882f1106132492086490a9d627e35882c6b13b4ee43c1868b17c5153637a854cb1371a9c5d95899a7722f8ac4bc6a7168162561ff84952d114dde2ac855b0e024ddac49c6a7248162460a08174b1171aa4c45588f846e0b1ac46c65b0cc61b6a13ac5a92d5e16aa132c26504ea19c2c45c6a715e95ac636286c32d621d22c44c0f32e3d17c635685f0883b1864356841d0bd9621e0868148a92b0b4ca4a5885815e3aeaa63c719298d620e057944ab1030f248eb5837b06e6012c3fc23b05dd61f634485d78e66175a9ecd6bb27b105662aa8158b0f708ccc395863b0c61e0ac3cc6ad0c2617b2bcac3072f29538638c94e0b0ef055cbe4925f30ee05e400980592dca02a2c3bc1572f9205dc92f9865802a6192c3ac68d0db561ce1c79871a56e1dfac1ac6ad306961be38c83ff302961b633182c6b0d71c0432d855cb0d310342fb85f2a1f343e42fa58678cee1de2c32c05b021d50b62d7942d27f90eb60ab9833075948c622b923092d761944b558638e02155a209c84108255c3622c86c327be122a9b3c45d26cd21ceb868872b0a74da4406933a83f708fc0fd53ffa7fe237ac1ac68930c560c622884b8b05b08ccc2f58158c06561caaf5811879246f2bddc76d04625b2622c96c8a71f1c649c757b18bfa178a12fc25304be2322bcbc73725195cf639883c5289d494634d9250a8831dac3c78901288223fab9ac5b50c5e36eab69d20306d1537e33a82d328fe20064009318a98f1314bdd546b85fa0cb29dbc0cb0fd520760e1947f103a0cb2980c3dd248148c60a5855e90330bf411881c3072a2064196519187b655a27d5c6ad30c122fe1ec86a90466537a31ec4cb29090c6630186750e6e1c644818901117e261444e85c306321d2a168d1910c7a1cdc1688fab16b60f24b398ad128f223fc93188cb172d46467d582d120732f1c5ad8ffb879260d27d5c2d10c7a3eac5ea8b970cfe16bc31e87370ed21c645d484590d4e517c481898511924acc11985f70bf62b44a878bd69f574a3c8eb8a87076608c45cb868707b660b45d44d4591a621fc2a34cb989d24c042a348bf8c0616bc39b87690e32240c4808985113a5ec446948bd8ed216c435088bc90eb0e54404d1c7113118f65ef82d10e3218f41ea83e523222b443b688091772131439d887517b222fc59382fd0e76131438c93b917aa16bc30194c6917f1a7c1e683cf172e2a1c8eb82d32e7a2f5243ac76d0d165b4cb6893b9150e2c9c5ea956905fa3512326c14d0eda519cbac882b0c9a153a404c63d07ca2b448c882330eda0f541688809178e15f4c18967525124854593845717522f645cb84b702964e4c17e86ab015e126c33c8397198648c2404c3d50e32202443a8bd89013053411986af0d162ea4bc9880911020b3c42a86df092a509231ec2d119622f6431e8ad1117e2d6c186949307922a1c17894ad306a0b4c33d814b19722f1a75bd1d717a932e63b58ad117520234057845d2e6632e4c2948bf95a232c45ec87190e860f5c45f85391772146c5d480af1d6e4e4c46780b71ff63eac069817f207122fe43a9811178d21d61eb814d2e6a2e5a31ec2d119625fcc5ad863d1772131428d873b276e4614a87840d10e918f63b686b726ea32c45ec87192b3a2ea45e3845d2f26131c34e89ad1356220442a863d0e722f5c0ff91852536103420f84932ef602ac12182cc8c7b220445a888310fe26acbcb82fb061e0c4445f946b0c7a2f5c8c2981525695e5e43f889d110222acb7f8bd72f4a5d8cbcb586591fe20a4ab458638c261b6ac2fc6ab08b249aa9c1c3b911ae4e0a8c8c3e116b523e60a68569232220bc95e888311f2617abd9c45d2f65617e3bf86412f890b461688bdcb0a3131cc13580d8cca0a22168c2d117be1cdcc0688ff0f4a1c64c28580da8be2ea2bbec68923715c863468286addb07e41b254cba9961de2b02d6e92dda155aad2c15508ca157aaa9c1f92e35517e353878ea87717ec42b5361842e54e263ec68d0511313e2d8977c8bcf1a842f342d197ba0b4462783e113560c3497081572b49313e16883e1061a524c38c8bc717522a1c2b48685301926a634293608c7f180c63e42d18e32313c31f83d507ca2d6c5ee8ad105a22c9c4718573172d0b461f28ad117ba0f54a2f8bb90a3613144d487710e322ea435582d1150e5d245ea966d17ae1accc30985e85a31aac057873b0a36131411983b9273e23d447988ed101621c444e91c7054a0aa4a1d84f52e4248941c782d1024a0bfcb02545f87ca2b44119876d0ee21c64265945f17aa19f4c2888f517521aac2d788c908ae59d231fcc4f2aa6604431f58618e76146c2628871113a13d49ef922490eb17dc43a84f48c7f1c645ad8bdd17722c9c262873b076e0bf44748ad107ae18fcb665553989e604438c8bdd1772131439d955330bf23ccc28d84b172d4e7e1dc94c0989f1dc438c9851189e0f541f28b5b17ba))) (q (ReplayFast.packedGroup 6 0x179c33b954711da463c94645e7b27a179c4d948b3842e14842b78595087a65222f3c71318821cdcc9e860105a21484479889d0e9a4b6410b856f10ce4d9c47b87a711da463c2f387330bbe4fd43c78595025e1a9c066843d0c1a22cc50480548c031804476918f232a310439b873328f22b4a300d93d1882612c8ca85e70e664c04acf8601260264f4399984b16de4e7c54e46018e6e2b9460080af28e62404438889d13d218045b749e993d227acb7396ef0aee3034262851b244a61a427a559fb27a310439b93e50e662f22980c733327a31041e1984b0e6e4f945e4815713d627a492f51958bce4654974c3df2ce60cf4980519598821cdcc9e85e70e661cb4389870316ba07fc8ca96ff2602237cb8487a531464e7c54451958e6e1c4c1ea8b990d0615cca224c41b286179c9f6994705a2650cc9e87330af24ba4ca1994705a215e42bd85e70d6664f43998c4118ca6184479984b18293106ca382d1328615ec2f386b3327a1ccc38984c7232a3104ad1868318194656389919530c2190447987788fa719dcaa344018fa61002acbc57d32894d8629088f311da219c44e91c7072e1be4379830109d24b649b0874ca8973e749ffd22930954c06381977491af235c9cf4b8b8da619c22ffc88110aa512a2f3c5ff0bce1aa439b8b8b11da463c980460183ca34b22f3c6013285104e02180410bcd079e35287390b6215a426387670cee17f4acb959f0ef249349ff804103ce149c47a88f3052222ac45a97b31192219c44e85e30d86117cbcc84132d614d9e016803109d9229ec2e95468c03651c16885ff327a1ccc389870117c21ce435293670cc61abc5f18bab0bfa5c445dd857b0c02143428b959f0ad24b2c5e44601881a178c30088a6a6cf55dc5e4879b0af62eac9b38bbab293165c2ca812f019a581aca3c521327a1ccc3898bab279e2e62ca2c7030e020f0c0ab83af0cde157a9d5d3ab3095567635795768bff1ccc2ff8ad298a71c042bc98f12aed17fe47499430bfe0f543998be124ea23fc3d28b8bb27a26cec258733173117fe4d985ff05a25674629993d0e6651445c5927511fe1e94c258b6e98a71cccca28c530e662f24c9e88ff0f4a4e7cc2587330e064b84ca3857713d22a74b8296eeb28f64f447f87a53096240439b8733181a5fde262851b2fed314e39b927524821a9c62959458e6e4f94c9e559d9366514439983db16b926ce3998ad28bff17fc4d9959d32871ccc5f4559db27a1ccc953860111fd17fe2ff89b38e662f822ffc7330bfe2b4a436c5030a7117fec9e87330bfe237c300c7a530962e622ffc733135e26cc1f286b70e721484c9e83170e261c0c96c874d0bfe18041b78367022221b495cc12f06e2208c0d087b290db15bc95c886d179256745dd559f8e7219dc2fe959eab2f19dcbd295970ef165069ae9424b27f113ca9357f78e2621c444e84f72fee1d329dfc45d277d64f6399873117cd53864818901130a2274a70593b8cea180c362972d118e137444e958cb2732f3c3018bc8991317f42fc8c88971b2e349c68b72b26f01c403786330ec54b0639592c0b26b463cc6959338c421b82129c25308fd64c624c845927654b0635792c09117222c307431986325e5aa70c73729c164be4659579295564b60c48edaa7eb15bc38f85210e6e4fd2c95c44508494b0634486212c724c742ea86d925821d7297ac68d25e95cfeb49973eb253037c17c592780360472c92c08b02b9648e2428fcaac831144b2059219dba06147eb53bf8d4e4efac8fc68b3225298624c8a60a2e312642c585190ada45c48b391cd31d9647625186770b2a23bc3bc591b8e6e1e3ac8cc56527f9645e3ca91b311fd6456406984aa7ff1c6433b856927fe4892975c20525d5644e3948782b00f036c17c5407b00e501ac88c8ed24fa42b2c87c58522f564362649342b2175bc498993fcb2130b94143590791261652c82c45b1191640e91f95c10bdd64061e791d6b1ff0edc599522187b64882b9ac5b32e694a063ba9280b0571dbcc1557cb88725f2ac00c6893001634e39f9892a9571c8ca5545e78e7a179ac25c71f309553462bb94d0a5671c8c9594c2b8cee30aab75c30f2dd551fe340947eaa33114ca8c54078792055c1d7870331a623f29d7c717275d2c4e38d940695f701ac31c489f8d0251fc0e1889e95eb2bec589841115e963f633f98d8b1f315e4c7c986331f7198cabb58f98caa55dac7bc6550f3563d62bd879ab1e715a42b98c16b1e3198c2ab58efafd62e42c76c44f09715b1e34996c6b1d7112c29f58e98ae62e4ac73c3d5196163962fb98ceb1c71a2cb6858d180e26342c70c2af302d637e1e798a8a98f219c44e94c6b1bb15bc5d058c9b1924ff2c6dc68f2fc163661ff96888c27184c2ec58d789ba3cfac6ac5fb271e5576aae92d8b19317ecc6451cb88b2472ab44c4992d11634e32d8784ab07180cac69583319d634603484baab371a642fe959ab19f1a7425186c2b19b1a6436158cb88b24a42c64d3ab25b15f8e1ff849908b208ccbf158c787f217dc9be559bab364b6241fcb2d15760b4c53947d3907e1f4c08358c5842a203ac61c57b25116306119838ea50719e4941589bb1364902c5fc68b0f1151f6414926328f9571634686b12b8962f625186c8b177129c33c86c8b1731a6c36158b78cf22a8ac5ac6a72d91) (q (ReplayFast.packedGroup 6 0x1fbc3fc8303107203bc2a7857493ef0efc19e873116c924fea70979691b31c042e648b38cfa1cdc2fd92a71206240447f8985113a1e9441ad7db27f90efe19e8701077e22cc46c82530bce19f439b87130bf64a9c41a890312020f544c2889d2fb6511246cc5cd16bd22ce1df82530e6e4f942f3867d0e2622cca228793120624044c2889d2fb617ec5e548b3877e094c39b93e507aa2f2c41ad2a713ee24023f9c6ad194a17b40f28a50877f094c39b93e50bce19f419e8713077e0f54a228573172a1c045a985cd82ae60cc9d043bf84a61cdc19e85e70e060efc47989011c161e3c1d986a70d522b2c9cd8b54877f1c0c129873727ca179c33e833d0e262274b7f83bf23461e3c1d988ff0f4a612c5ca8b5302ae0eaa1dfc6a70d522b2a19ec2530e6e179c1df85cd04a61cc441a878d07120cf41f387f31112179ca8785f711651fce3988253106a22242f387f3271e2e82418c7012ac91fce3988bee867b1cc412983ad05a20efc41a888907b61cdc2f3873311b224fc41887f313ee31b42bb910518660cf41ff92b321d2447c3a3840b089644aa418c2530e6e1cc44fb883118f127de44e923d04a6179c381943b2ec64e9249fc253106a227449f87310bce0efc1ed85af15b608cc5d0867f29c62eca49fc2530e6e1c4c38196fe91b3094c41a889d0d4e1a8412987370e621c4c381988b2dfe315a41ac3db1202528a292c12f03464a5c1b8449188b262b21dfc2530e6e179c38983bf092219f41dc83db288a15cc53f449187b61c4c18b87310bce094c1df84910e6e2a441188525106a2264459d2b3174120d68c7989a8a4b1cdc2fb85fb17de3294a8781e515b651e4904890304aa2614a558ba089231cdc4e689d117ea0f6c56095552ac25524292852709211fcebfb8252877f22cc12582530e6e1da42f385af0e620c5c1ed83bf106a1fcc5d0867f17661a9c22c92411206261446494ab11b24aca459c3b304a61cdc2f387130cfa22cc1ed94450f2615cc481898504a61cdc9f285e70cfa0e241d682d10f1a16bc3818701172a2e4449f83e7159262ac05784571a5a157496581e523a124feb7b85e691670f6c12987370bce19f438994450f2615cca708b9c8b9b382c476918f07b61e4a248c213019e17321d6c4910786296412985210e6e179c18b87130e061c044fb867d228a4f94a2293eb11e60f541ee8867113a0eb49cd936725b21d3449f88b293ef12441e18a5904a6148439b85e70e621c4c38189f70cfe4e34a2a88911202165c3c99473033a0f54c3b939b160527de3988491078627dc3c6858b14b2643a560c7372f2e52f4ac64a5989221cc42b0856d0ade0f0c5e889f78e06055c4fc89f723120eba528c40d2d7107beae481ee89232b0448287a711fe1e9448085e7228a124412985e7113a1cdc96c86070bf618142fb87130a421d344338731062e294452c936713a2652252cc56d2a1e2baa528c2530a421cc418b8a5514a265242b68c3289231cc41298ac11202179c47f87a5228a1cdc44e85212b1a4b642fb85fb158e0f6c389874d0c0e181448287e70f4e498c481885510161aa411995972fd602bca1582a90082079424885ef186512461b7858b0f1a1cc43818663092231e41b481112f3659fa248c36f0e620c5c38186ad0be6296420683693292124408885910331565e3988ac10bce23fc3d2914517652b1e39b8b5f171e1ab42f785ed2a1e07942068ac72d722df2560c2530e6e1cc4953878f0f2651cca2f863b07b62d9456088f32a8d2b065af889d25b217dca878ac0a96f0f6c6235301901a1e528a2c67d2a8d2b9642798d893671464a5b425393661cb45fd825311ea1cb4acf914484a71cb45cf914515ca179c3968253130a52ac0df83ff0ae6213433e87670b5e2ec454786a708b21a34bdb847f260208b404b990915b14c0635485af2b2e5d72129c5e7228a19f42b983ff130a52ac2d7876704a64c02acbc3c131562d8a129c84d08b2094cc5a54c58ca2094a623c7950f26192ca6249b38e5a311c5ed91450ade26cc98095970bce19f43b385af2d62612456c97e3173d5ac6396994b260126ce4d996b0a3970ffc8e555978e5a2ec4ca3872d13662f3cacb872d3297311c5ed85e7178264c45cf59478e5a2d8a4d9d3010e5a451462385e70cfa1c4c4d98bdaaf6708ccbd94c478e261cb42f38ae5228a1abcabb8bcf3186651462393631809651633e980eb28742b42b49384aeb35d642a759418c6a1b82c34c4c530d164f64819472b19b131c1ff856709d51f5e07381210fad61a628c84e4a9c71da4353845929c5222e22d8567098e19fc1ff87690b5e64bc465938d110221fc4c2884d1192219c959847f08f21a842758211087a0324096888aaf0b0ffcbc294aa90e704440f2887309f15dd6317917ead631cb45e74b6f8cea15cc1ff8b6f3095567ec258b9e945f19d42b083ff08b6232c2538a2ea73f1cfc9f253018e5a2ec28cfc69b0f2946562fc918a91df128caa388ef23754516396873117f122b63a088ac95cb1cc43968ae517f131062fc9144981b65044654c0181c612ea572c5e70e5a1c4c572867d173e2ec42b983ff26d22dbe927978c95cb1cb45f94a9d829a512a504c57325664c4c3bf49e98bf263324d9c4c70ac2568a2f3c72d0e66179c5f24601a4fa471c8cf45e7b27a310439b860105a2) (ReplayFast.packedGroup 6 0x179c12989f701de5e9415484bd0545179602092ea8b8b2b3456498c313ee2b5a256c3fd04a600041688ba504a6179c25689f7172112b607798c3175d0ff6077825300020b442f387311786630c5fa8bb311362e8219ec76d15c90a8e5af823315a9079e077825300020b4465885e70e661cb4474879f258e15ec2bc862f03ce30fc57b8c67015e17ec76f913527260f5ca468b7e83cf179c15180ef04a60004168879f0af64b1c4748cb10e2665145768c4503ce310a151c0ef04a60004168879f0af62a8a074c3fd0c0a1702000c2a30bce094c07485e501de00045d3833d0d662eb219ed80517490a8e2f3825301d2451447b87a711ea21342f2856f0cfa03bc000852131b216542518b9505464e6c94442a3977e2fac359980481d3000419e825301de179c39883170e2623645e18521300a1abc4e889cd17ea180c418400181de094c2f38731062e1c4c07482a30cfa43a4c07800111e50a8e1f283e11766158426397eb10fe219cbcc89d115b606c45b240e984a61484074936f2fd649f4446935b019a220440584c70e2615845be886709d204a42f3994509ca0fec1fe85c50e725e6444e88890a8a162c18b84ad0d5617fc0578043082e211442088250f5a181c3a8820f23ee58342e18643054512b6077873117de2b6c3cf870325361602074cb7d04a6179c18b8713067a00062b08521098e219c27283fd09d24e3487495af236623b4094888f24fa4d6ca2b80cd01d2041c3e7883b095a180c0004b7d8ac2179c398887f11e65faca2b914502960534a198b7c8b8b1584263854504a6148407785e70e620c5c389870310ce2274272979925b21d341fe85f70bf6181c1b783670b8a6514bf5927d111a162c89597e72a5a142c2c045c58e06094c3898521113a1d341b783670bce4b642fd85f70ed616bc26388d30ac2219c27480eb2b1a03bc39883170b8a312462b811902365f9cb34952c8b8b1484263856109d204ac9c691b3111e5f542e2512b94aa652261ac14d28b61be42a4454f899205342a74c11a56e382a5bad3ed2ee92b960a6845d2f6620b44408ae528cd2a962d7867f31964c3a0d8c3d7029a11743f181b1105a22045524ae58df2153a0d8c19f015e1aac22e83d704661db42d7880b10aa5ecc0d882a50552509433a8207093e4b423f1c14d08ba47643f1926310522a962a786f9250d261e39d84110d46294249fc3b9152517fe05785ff268906c62d781b0919b19fc959856d15c9225e3469460906b1db4c1648318cea633c25188c7119a222444e87a70b82170c3a8859b07fa083c95c45cd8a4e5ee43a840ef930e179c895893f0bce44ac33e898701de094c3898597186a1ce42f282d10b9a226446e88ed1069179639c856f3191173644b825301de165c61a87392776179c895867d130e1c4c38093e7182217349fe88f3113a1d2428b8831081a178c3518c088b9b15dc44b89fd13f61d9c2e696ef25962dd460484570d46313c2f2823103ca5b9c55253e7a31630229ddd12b130e03bc2f397d327fa23d4476898524fa4acc60e90ad18114ed639984412fca20c2974d77307cd24fe49f92b2930f094c2f3860301de4ba48958c3b130e3172974c5e704a617ec07792e918b244ac2f382530bf603bc974898718694d8636c86db01c612e2974c7330d5a17dc2f684410b2e179c895923187fe15cc8a752098e764eea895c0ef0e622ff24f1c10d02f9261e2b985e70cfa4ff447a884d2f7a179c1ff8733229e1104204840b22b6007c0368485016a3b6a2cbc0ef174612f63598253097a0b442cb95771729165e90492e8897b1c4c974856f04a614842f3914511e6219c9b388f70f4e23b493e86b322560c5cc3085970b2a06840cf9231000218143018607130e12f48568b94930f278ca3d8986800315bc290914511e6219c9b388f70f4e227447a89850cfa4b642e096f10ea21bc41fe820f09d265240009538a463179c97491450ade19f43b3912b273654b45c883d511ea094c2f385af062e1c4c380937516a62b2411986ab119248c49b0539b8afa2e4a974c731174144ae398912b174117362e697d2a47b180c34f82d3249944ae0778ba3225648262f3867d0e26603c5c8512b87c2604c5ca511f8cfe625243bc5fb10ed44165d28b910a3634b2874c56927f934b61ff984b10d6503a563cb9313ee2efa551c73117852966c55890294a317ec9da49f7aeee24fe989984a91b31cc45e8483984c6031c13047f98c0e1fbe10796f08b8b18143a385950b2e033425644d7a2da168c83043bfa4fa4f9a1d6d66f16bd0c0e29082d083631a0491b40ef81de0c0c0d888ff24c64d141df833d8e622eca0d8c1b113ed0c0e1df873106062f420d8c3bf04a61cdc0d8430391b227da077c3bf0bce094c49f873117ea0efc129873713ee03bc0d8d2a70f1e1a9c398988b25d2315a077c9f7077e0cf41d682530e6e179c39883170e261c04481890111fe2614455926307861734b3980ef0362159c9598b0318f217dc3f98c4c83630efc4fb87010b9a1cc45e883bf120623fc93189f7078659cc39881b10606179c34084c7077e1da42d787310a9e052c9d0822d311623220d8c4c7077e23fc93189f70e6206c4398830388ba301a0d8c54f02965b9455140ef913a1cdc3b485af0bf650ec9c787492fb6135c26e86410d02234c2e281b12976))))) (q (q (q (ReplayFast.packedGroup 6 0x1d72ad5ccf1031632daacbc0350b7216dc04580f3004d56361189872a86350c45fb55879a2a343c2f08d1e9a8f351c6dd5565a5420ae26a3cd470bc2362aab0cdbb1afa16fc69b4a098e462822a6fc6690e1a537a47dc8fb07a52026a3f88092ad1557e11485a6aaab2ff4a77d8ff16cd359e6508d6708e235b2504c67d1411539e10f82009a4f083c1098d26a9c31bfc3af42e18426032c17052e58b6616e401b822125ca0772a6fd68d075d344e38685b50b720d9c47094e69a1b344c68654dd88a654f2a1dc5b90b6e50ea292c0cb0a49316634c869d18b133ce64a8cf708e233caa3dc6570dfe1e0aa3ccbf108222ed2a30c6570dfe05bc3c24d599a6e356412b8caea8ab16cc2da944f80da01ac319543b948e4a82a19c44b2bb550c656e82d3152550b63608d58a81f16cc2dc8271280708840ee53eb8b6616dc20453e78ebe114c9a34cdd81f233729f0c5b30b6a1bfc317821f0ebe4f362298632a0fb0c8c192907ca77758849dac44f097d4e6e1f092e2a6df08bca6f53218a5a5282987c65d0cca1b6a975c001305e513a971c57b0f3d4b363589320a573116c22e8b90a537037c8765297889e4bbc2a1524d889e4b8a473c4bd0c06239c479524785a22f6a91ec5492452536291ccacf05a62a1290dd05f22e6164c8b551dfa1a2423c12b8e1a83fb00940fe8422a3b31d5c90551d38d221854b5351a18b22466e2c79164a2571cdc2b0871906060efcad5510586061d32850d77b0e21413e34187150bfa56549b450238c5618b403a4ea58e022b92747d83909753a2e8b38ed9090a4562706d16d22ba121476e4e03a4c61e949aa86e9103d37e6353991a98e31accbd64c67830a413c24290529887185c2f64b7d9bf238341ab8e0295db1ce4c6a4ae5808e012c28a4ac7ac5e4e02551c30f0e2129461ed947923564a1a0cbc3dd032d261e2798fd691cb012cb2e48d982ae4682448c56d31f9171e18681ff294e527494d8365065704e4a4d42619202206c4818803130a1a0411882fd076a1c940e1947f04c20cac41c832d0b8e10e410a923a8f8f5de48ef40558b5e466a001c0550cc2211c3e380030829223e1dc823107b2210e354852690671cfcc5048318d4208c434396ca903f15ac9b4480784a6240a3fcd6eb0b9e17ba3f2c45d321a4d7424947e181664eb4a18473383023aea398c4c9314251f41cb88ff0c964902212c44308491cb639f92408df71bac3bd42a78e820a9a329c0010ee6199c23297ce8c0f131439f86fa8c0b0ecc1da96828bff154c3cd45e78d6607f42fa45cd8b5e31c22e2c6533125170e37a86e70dde1bdc8e945a78b6a16cc31a4597a52e068a293ce8b0a4e1baca6e4527a4821b9474544bd8cee1dea256c5af0cfe11643db43f18bea17bc1f88a5e894308940ee44818d5a16d4344969530010ff6189824507610fee77381851c5d0dc67d381851d5d0b5e75281851f310b5693982f0854f1a8c91c42a38e7a468a129c9852955079ea01854a83331dccbc040ef87b64902075d6bb27b25b0c3bd40e9800200dc01a834c80030c5c38985e704a6000439d84c50a3603bc3b581990cfa15a4874942d11ea23cc476898510ce21c444e927d01d21394274874d0e920fec075812b0bf642b426284f5108610520ccc0ef04a6000428d84c50bce1cc49e68c0705460a9a077c19903ce094c000851b09de1cec2f387310e2603bc8828c57180e17ecac3938e81df094c000851b0e7603bc2f387310d6612f4c378d2d18b65674168856d27c1079e5d381998bce094c000851b03ce1c4c69689870331079e16a82d70002094c16887130bce146c4c3873103ce3eac4488a61054d0b5e07782d50e6256745e842d58e26179c12980010a36261c3988bf511360a9e398859718650a8e351966c83cf2fbc4c38bb28333165c5cd41938c0617ec5f540539d523e840c29030800312b41fe80ef03ce0f94129800105a2179c38999450b8a014c5db959d158d014e07783e504a60b4402980ef318615ec2f38701179a02bc9da8b9d2b4a0ffc2b980b91d89014e12985e70c061aac33e83d500a65254169924680a7094c16883d501de0f841f286ab015e17342f386030af619f43b383170e26014c0c9819909020a8c36288c7111222742e18751041e17fa151c0410c061aac33e87670b5e0b5416b82910bfe5bc444c8889130a49ac46388e508ae1b0c3a892cb094247dc4d0921a833302bc12985e70c0603bc2bd86ab0e02145c26e850f2abe044444c88890fc2231c3618495259a169a0c9c25305a20f5407783e107ca17342bd85e70e660c5c38082a3105a239447a8e0b0326145c26e850f0a1a5cb41b1835908820b5416b8e8f2142149405b80d32045064e2f3825313ee180c389958d0ea21bcc0c987f905aa226440382a683270c5c3808371103e20cc1de9287029615645ca405384a61aac05785cd0bce180c07783170e261c04029804d0a4e066415187e511ca56343a887390a4a04940c9814b0ab24fb45e541998a4e013402980af0c0619f43b384810bfe5bc444c89850fc223943a88525024a06622ffc1ad29de52ea240c6030d5616bc39c958d14a264ec4728291116a232424086c28b9b094c2f386030cfa0c5c38993fd247a493447a88f305ae2614433889d01d2557c2e180310546179429385cd0de25632151c8ab1016) (q (ReplayFast.packedGroup 6 0x92c3bb87692f0e1d2c3a4836f09b2137446982fb2dfe03a4493496d999a254c476918f254e254c476918f12da25d4beb89b892eb271c666895311da463c6fc8a0692a70c7c4968685138e1c543bd83b32ce6325c4a9496d999a271cbcb89be92d31a242ec492d922635fc4df8237199a0c7c4e38715006600dc01c869b0cee24b414394db059e0ecc25e88f5116a1b142fb86030bb226c2496c31f138e1a444d889f71325170634d867723450c7e4c989cf193e25a464e892d134626c4465887f10ce22044c284c70e32333439b87690b5e0ffc33f992f271e1704c6688d30bee0c7ca87896c925b327c5228975145a64bc0e18c95125925a664f80630072019c64a8c9d12d2491c2a1856d13fe0c0c8a483ff136127fe01b8039148a24b44ba83ff038642224b4cc9d00ca018c0338c9f001a00444b48577023a14fcb6c8635070e375c4ff86b10d161b6c3c187031c230d9c157836893ff018403384bb13fd375e03380630a7e40724ffc035006638444ff847709ba375a4ffc0670022108403080350072019479d8f371dd613cc4ff4e11806600e427184df1c2211d489f4969993e018c0328387204200d401b803921263d348a690fd07fe0c944b450218072408482ec4e322a1408601a803300723cf423b8dd8a03b00d401c982092a746bc3bd83b912a5294e01f937e924f294c493896d0386642a7bad1a5236237e26d1cda3234d3646378928c9aa716bc97c4d1da562194461a4d1983163dfa689d01d064e40b2687c15d2f91340e7f094b11ee933c6999854891df19dc4774cdd8e56505a66cd02120b9333647489d4914f19dc4534cc9882248ba50ecc9f1361249633e868512492866342958c8fff16bc93587ff26312006a3f83b5100127fe50e8a1913fe00e425d86331442310624d8c4099674eac912439185fa1c9c2b98683072132b600083050331329e2b9938299470ffc8d34391876e61c41c84c9f8e5e636a64ec3cf192d32561e88c9499370f6c17e83b727b1325e0008305305d325611b869329b5303e02480450cde198c1664a3f800249b4a0c82f90d12188cc2b4845acc21214bd547fd95ba1f7e1ed8abe8ddb4fb4213452584261492212c56f323901468a18485227100160418d7d000a0144678816b19f2138c66b4051800a0144041816b1a41014600280831afa01440b0841799b2138c68d4051800a020c385870d0206013c028870b0e1a040c02680050cce51842ae84250186105c2d182b90316341a212c04f196635f402784e3199901366be804d19d2138c6d0441783163412026cd7d009a13746754051996a340a027c0330b7216dca1f404d89c235f2002ccaf018e28fc0028d531afa13746aa40059a261bb465780bd010602ec00296c323c232da002cd13181e32ec51f8c95084a1bb4041804d00a2013c05d8d7d192e478468c8d0f2b0e34541f484f3082e1f7c42280050ff9325e68986ed010602ec8f08cf0992b1c2c64b8510981f28fc3768caf0192020c05d8d7d1a2e36440d4813d09c2339a51fcc0f195e03240418d17028a1bb451f4c0f8dda02ecc7646ed995e020c3768c0f0b46167468e4c0f81923672376ccaf01921c2c60785110dda3672607ccaf018e02f40418c95193632746be85b51a3233246a985a119765b0c67d8da11a8211dc6074c9d9afa13746d74c9b995e03246c88d7d09ba365264bc4432bc532562da85b70851324e227853a947f02ec0d44083818a02fc04195f1192628fc64a96a302fe325a51fc0c50106327caf88cbb195a02fc64996c3193a1bb465385e1147e011466e8ca2947f35f42d985b5006e326c51f4ca38106031464f80bf19265b0c64e95f1197632b43768ca70bc219a438685b5192e61bc65083af16be0e2cbbb8ca2993716fc64d586f8106031464f80bf19265b0c64e95f1197632b43768ca70bc235f42d985b5281e326c2df8be0aeef0ad49af4083817e334c04192a3193d36de15a80b299771144bbb4c9f993e53a465d4cff9b6e33fcb0d8d0ab067032c0d1582d885e1ecac09c4330f655a5606a9694accf599c3d758019a7a0d6c67a57f78d720be2bbac22b24d94f4e32f86690b6a16e410e820123f20d5c07193d2abf716cc2da86030bfa2902929c04724a52076392881c85bb068c40982dc993f032c0628c9e9a7b010c0208d3ca83f5dd46c2526f829a507a6d2c20324de34926c4cda52bf63622bf1c5b32fc656ac5cc57e38b6616d46178c310c063092bedc083011605eabeac22b24095f3e1a195deaf7304f40d4555f8cbe16cc32b85b50c5e557c36f579b9b3612146c4578181b25fc2bbcc13703515dde2d985b50dae4d1abbacda109e633e2bb9c3b90efd4fae26284ea9afb4fac6be542d9b7650b46ce4d879b3212146c35763826e526abaec70b2e5b011c0258510a87f0114a1f56f1889e1502929c0f124a55b2e0789608ab2f0114acb44258b6a16dc21256c384360ac493756bb80f6031c04c48df91be1d22b5cc59d0aad228633f88a0ad6301e404c5695856a4eb20f5c1eb0bc2001c20b56838b3a14eab37c0bb01691bb62da85b70dd959b615a9244acbb051445c560d8e1a1bfca07834b19bd576e13b82f0a9770974a5d55c99792070c5424cbb817e032c65d55af8dfe4f843ae55ab8bf617e45f94cb5ab5605fc0c08cb4a7cf16cc2da86ff27ce) (ReplayFast.packedGroup 6 0x1e44007c49b0cf20184033800d0976255c01a803700721d9c390800f0ef61de41488477210e0c9c79c4291806a00cc01b8dd5064e37d2031c03300723b0423b8dc4801f126c33c86ab08b20184033800d097624cc00582a30166255c007806511ea23b442a88b50d921b0c2fb8063091a330c206985f2fce0a441008e9280c7126c33c8035006e0a6c14a829930be34fc6bc8ce51a620d5c1928d6080af19dcc2a400d92ae09244ea806500c6015c1c382a3001a003c01b80390f221c8449a89c7124217dc4b489b10d12184c2ee820113721c0c39c890f06d20d944c0811d07aa630ca3a8303104d25a64b48765130124864e789211301273e3578063001a273c4dc85ed07c256d4186966906cd273e151800f00ca177c100890e924324844d889698cfa0a8c49a96cd12870a8c1eb8934924300dc01c8968921f0f8448747918052273a02bc029139e00e445b89b1132600a402b868d14591306ab481c3238e4772236cd8d0c2e32c41ab875c805300a464b89570052018c01b8065062e11b43c884c121020c941c390e4898311b418b806300ca13023c8c46d062e00a4031803500ca3cc4260c38713b111b618b892100c2019c23680291e6e1ca43c284c10546019434982f3193e00dc49a89b1137e244c4c981c305a61e42490c06100523cdc15180650e521e1434982f308da250c51b8ccd1241276680e8f26921b42ec700825d20e100a601489d913c100a649986b3079211b464f82a3130227b4c02890d12860a8c014893493db24cc4ec8c9f0022019c4f68421279127b649986b307920a8c4f69805126a24364c0846d193e26ac014c9b113462664014890d036127b6345806108da24cc35982a30022019c21085f509721b7c1e8981693c311b464f89c7136226e44d58aed1325277612b907693b30f24499872908da1dbc0318061001a002c03381a913b216d435992c732265f2432d815d0bfe59d4b16853b0ebd27664ec89330e5211b464f806300ca019cc2098390a764e5a4ecc06300c211b40d4800d0016343a4bdc729129f1e7432a8782927b1c94a2c493983864242499c24913a91ffe448922b2fd511b6670991f08d901460288ec688db09241518939129e297434f8a1d19c227ec33f8da90e520184019803900ca1e0c3c38693076624cc179822f05a6431c6fd8d4d08da1ffcc6f897a927328746708729193e0a8c032806731f227b4319875b0a2e27644ee8939271a24f24ecc9d9271a280a4eec065193e019c670872931f227b431980610976287401c86ab13ba27845158a2907fe31024f6c00d0022019c35993ed258e15ec26a842123d60d742fa49dd898e338450e8729193e019403386330eb64c8428b938d13e227748fa89ec9be71a2c35786da9b5309241ff89fa99c30a8c49a8c9f1362637c4ab82a32d8e338464f82490e4a275448998f90386268c6d48d7f132536a64e3803700ca019c4df863905a6180c8374d7f8ace55fa66ec45d24665faa666c2d3193e00dc01c89b112ae070c4c983ff20d11e46253906a8493281c1248da9193e26c44df82a300c2019417b803913260ffc86482d3199a244a1cbc7290f0d0c7e45a803700725f842ed86732df50a8623a90c484930c7c4e78d7f072e018c01a8033006e019412483b304aa096466e8f371b9e255c1c383231be509261cb8c9f13621a04345876f1afe0b3c503822f04961aa415180330016003c01b8d590542255c66e83c5049226041ec879129ca237422b8d3b060a19c44e380e90d5a0dbc9d289b88543327c4d88397006e070c84082a107922602150c68b140e0e5c11786a907b255a46f8882d0e6e1cf440589c7054226e26bfc3971afe0ecc6d48c9f19ba3cdc79d824b0546018c01a803700ca33844d883870386419c1918f0aa03b00d401b832106463c4a793c035006e41dc1938f269e7735fc1d98da919ba255a6bfc31f1afe273a6f8c2fd117d35fe6bf8a07072e08bc3548769193e092c1518033006e00e4670895713621a040e187ff1be241a423589929aff638c6d44c9587923cda1cbc31f1afe273c3458397192a244a1cbca0704660f646bf831f1e76273c66e80350066255c4e382fd0e6e52cc47f8829072e052c0bd4f3b9afe0c7c4e78f378d16375e39487849aff0c7c6bf89ce9b530c7c4e74d7f87a2244a66ec68b28dd33361e8974c90870f644214c9d8ae2129c8b54c95a9b608ec4c04c438d5a310a421c2331085149e1dc8526948b1c7cca146138d12184a18fc2a3063e23b48c79473126928b64598912941b0f64a3a4613806e00e43094a07854624d24ffc3c72e9927de0008da892eb4ffc465496d8ad21c7c3419385119522ce1ff85731165254ea6c892d91da249e8e3918f296d234e48188b531710c7ec25899285470c7c69d82a28d8b1a6c36242a3863e333401b803912ae1c9c4698913124e26c464f88b70e56176c2ee8615139e26fc33989b907761a6c15149279226070c01b803913260ffc84548d3863e249c4d888d31325249e01b803919b9234e6bf89bf11a632544e748d396de2662459d4352626469a445c72311151ddea87918503fe1d64a7c836889b3185c3ad431f92da333418f89c70e2a254c45988ed231e37e426c85f72a1e283226ccccd063e271c39b895311da463c3c983d511e6227447a898512da1c5445985af125a))) (q (ReplayFast.packedGroup 6 0x5cf2848c00b2f1d42260059722a10f002cbd4507780165f42837c00b2f453c960058f249f4b002c7d2506b80165bba834c00b25dd419e00596a48617002c185505380164b7a823c00b2829291e0058a46a05f002c8ea50218016573a80ec00b2b4d404600595909f9b002ca824fb78016510a79dc00b293d3ce6005932e9e4f002c9984f1980164632785c00b24b13b0600593089d3b002c97e4e9580164bb2749c00b25b5236e00588da9d13002c8f14dff801646226fdc00b244537d6005925e9bdb002c8c34ddd801647e26eac00b23dd009e005802680eb002c03a4dbf82be36fa150cdd50542433423890c6854311dc1504dd59bfe37f42378dfa9b9722b454c4ae795ce2b7c4568ae09b7f058c9c04a319462289c50988ad14ad36de7048257210136a604984669aff002ca6f8a369ac31c7494f42a7854e495cc694d51851e4d7c4ff4d4f89a2132c21444bda60212f26a6c6b70d66080269fc00b089e4afa69dd34f032206247c041d580e6585c0ea840a9a63162c8954d0f8e4635fa4dfc043137d22a60a188a8801b0bf40064ce5860e4baa398c73f0e611f8e1eb87e28bcb00bc2f24ce18cfe5ef2666c7233289330e32194c4993f13bc8b84c978ed65eca620c71f301d2076340881c8493126c12447df87ba1f7a400c231100130de342977287e3198c1f84aa38b722a8a077c6a701dd30d639198cc915b1a8c4564c118cfe5e1240cc3b510312df633f972896f300048f341078242041a576c0d51b6d07a610281e8899f0c442674a5d80025fa252dc001283528de0009408945b0004aab4a2b800255b21a4c00106910d3e000834e869700041a5473580021cd2514c00129f51bf637e86ff0e020d02510c001275d19361eb864c943b1ce4acd48bd8e7a22f247cc71f11f1281e00091e494071d9cbdb489f8e4a227a4ffc3dd310927ee38b981490331c9440c48e38e42238a4fbc65b307d27c634496be93db0f2c81746bb8ed61aea335c6670cd5278661b8d7c93b315bc9fb49d58cf25e324e7c00b08a608a496d410781ce041a4e3c0012c1526fe066982c9373418489981891db926c63d2882905fa5534321838e93570db41b280fd2e01056e005815b0cc6498247ec15711f9268e8088ed503163f323c5c7290f1526667e98edb030a417a4c9cfd303163b6a4c6c1811ca126060bf8fd292d3016400983d1015124d62b683ff228124ce4ca89ad126612642b6893492af1c042884935808a011c49a4933926626b400c805f13b6101c2b6805b00b225a40d4895692d30ffc5054957808a011c8238ec5030a3eea4a1cded20a611c482349359f8a3b3c02d8059009624d2499c933132a26b42b8805b00b2012c0228047133612647e28ecf126b06a4633492f8096011c4974933a772274a497c4cb0a211276098812f0e9902b622c849d015a123a495cddd08ea3eda492c189030e394a490c05b00b206a2489c8cb2af24aca473c7d3101a49421a6c001069922a6af581a8904f034c8f047b584b25aea3d6c00b2c811e4601596668c27381c71287471c39178e01580c90f6913b601580bd0f59139e225840507de0d02246c1450b3e150c29d965b09f60d02194c06d00d618da18fc73b0d3a10442fe82f38bc622a424542a386d651a41b3409f84ba027a14ac435087a44ea149c6750e76147cac142918d3a22d442a849b2e19092622c869d091503a614d8299215102ce74f8e95052e3ae2033c4a709362de2032c4ed0dd2139a031c00b00ea4b7c114875c80c3002c07191d525be1d72028c6890c425a9a01cc36711c20da201bc00b008e4c4201ac71f0ad24e62019d42526ba5cca014c6190db1004632a86650515002e0058011060a03a2008c011130200a43798943006d00a61b780330016325c1d989c70f2200a438e803511ce26fa01ac24913aa002c64b83b300222604151893504661e44014871d0cfa00d43bf88f311da227493e91c70072567461a89a2807300cc1b789c70f2200a438e9104806b1e4401a856f135500d612489d5006a1e4201bc00b192e0ecc0088981054624d41198791005230441c74035ab3a268c2b58992805300444c0800b007200a4a0c89b08053002c01b8039005254bc4d84029922600a401987910772281c3c8800b000226c44e386890e2a26fc3bd869f05a60c7c47a40339a76002a014c791001600dc01c86732a5e2492008c9f70015003e0c28dbe8017002c4c9400d8e420edcc3d400b9332281c007800d0016126c4df400b80c20034151806500220bcc03384bb001602cc4ab803300520a5412b80511b8900a6343822f00c20034151806500220bcc355845900ce12ec4ab8029006a00dc6a88f1920d6353c194832723325b2446288f50d921dec52d400f80220034014892b001e24ba028c035006600dc6ea8df51bfa0c9414d829916f900464998957001a00a41488a5b0e42018c24c8a3705260f5405780110af615e45109363145500460308067001a12ec499800b054602cc0198011007254b4211805108e2372a149c291001a00a452d868312ae5b344c680610546003403282f713fd018e00680290522296c34189570e421d9c355806100ce12ec499800b054602cc03280af1986018c9b488f511da5edc41a82f7131a3a741f082931d690a56006806100ce12ec00582a3016600dc0578e888523) (q (ReplayFast.packedGroup 6 0x477c87b916b064a11dc53a42a1a7721ca43c186930ebe05140d4806b0f0e0f3c0f180d301c202ec0b6876f0eba195c559816f117224346db82a104ae3bf478942a19e3a277477e8257064a0a8458f4efda116138c84a49dd93ba42e26dbca891dfa36dc87f84e321e136de6db9071841e084c8384db7868a04ac6db93ab1d92062c80353ab886a0ffc6774db79fa6138c7de490d9c42376c2718e148f4724343d18db69dfb38f477e818b1de14cce2b09332a733158ca2346e98c8a5102117c685045e1d9c22e86ab2732232444088f526861ba4a1e53998dea1b9cad146fb8d4655ba313c7030eba189c3148074871f0ee411886850df60e3a9cbc679116a213423c98c70d854e5600085b52ad54e162d485a50f5b050c07087aca4ab13242a45187846e223e2d986910ce121e643c8569098e46cca3888ff11da1e5493e949690f315a41ed83dd28e223b493e9255268a052c56594a716a9149e1188526908f1a1444743c1878259ca294c12709e614a2420c045230d1fee0da81da8833085c016812b2a2910562798127008600ac064953710f212bc42085fd083107ae3fd884103d5027621683e9090a027420a88470f854e0e07186d708a212ea159c1b3056611342e892032c3a09929bfd53f2b51470e0a2853a9a33060468c50e78b661774be18021036e533a7edc80b2929396672c8fdb030a3d5a841c51923864942799d08321ce0c94799486f88222344437922e902f0bf440b9394a6d304447f4817f030a39a2821d04308ee37aa553c4a7154d4d6e06a8074a69f1a6cc4b5333829a5ffca2d421f8092087c03a533189fe0da2583d1c3233d130617e83b50981213e44883ff109d2bc6057879692df0ed44b74597960e126c57843778b2e0dda553c49b154d4cbe12e85bf1511019e0338b6d09462da280dcff7201e1b0480d47e588221f926d1c615320525be17e88092ad217dc416882b0ec6261440d836f1b45104e4b7841312f94c4e039806f0a7518462df84390c214c4615e93270ce14c262508348a603055c6ff83b0a5fb052c1c851e9899647a297cc00106fa1d72977c1630f0d303624d8c0ca5db084c3f5465388c6194a8e0c30506fa0d322a6c14b0a99441638c910498c30c0cbfa48af815e3182307d1c126b5153633d876b045e1a7c16986c9118a498c2a691988c0f1c9c17e860683db1ad412083df03fe529cb8d808b0599001e2f0860f115e21043fd8415000e07b2975c07128394b7e112822b06994b6e45b8be8a5830f54a498a909aa70bf46a94b4b8e461c9c5a552bf8ad215cc5ca425584aa0c84539529f847259f294bc55d01ee043a935c22704460a0a930c68b0d5e1b6292fc02b018e1eca4d8c3b71361226e565889b1591496624d8aca9a8b03343a68749093a5012322c6490c8a3512534ca69015e2a5292bc231314e20b41c95253973a0b4c564524f809206cc835415b8482529c1ef8c0f02b549362d9872b0e2148ce9ee863aa447608c31d51e78c761e4c3ca88832931479648993e327191fbe10b87eea3c70c141a451dd8282592262fc56128ad23c611083488c7724143c989050f2a15848ee86a70c961bcc482919f18be18ec2c5878d105e15142c288f1225e0f7c5bd51dd920a467c62f863b0d4e1aa45794c5f920a23dc2b294908c77477431d91e3120a317a8eed1e3120a49d45f74c5fa3ba1e5231dd1e3120a528c31d87950d4e317a31dc905294623dc2b2863aa3c72414a51991f24f62ec23bcc7290c2e1eacad897ad26921d6c227814700c118ee93d87930f2a1b9431d877918bd13d628b84f4a3bb22ecc45512b879e2cb2832c56908ba00d4baa86432d7940ce09996069d9713a43a6810506de0d2a70bc30506fa0f3c1b483491aff0864bd349c5811202a20fbc1f70c3632924d7c2d3206526763b59904932f188436c48698d1e644a1e2c3c510d21c7c8f3886524fa42b44cb49918a5a4c724bfd097211a178483249558c42252a498c0dd0975248e6f18e1d09e6385a488c4b5278d21a64e283c5136e24c4434490b878635fa434c90b13421c7c4348955122225fc82389970766248c4c849118e3e0edc8f2881b11e651c2434c90b20de25fc434899d099615dc96596e90ca521a638f87670b6200bc018802d0e8213149f5886910ca219c4c2881711e60bec61b891106fa4e2cc5789ae937b10448ae49318ae62642491c68323ba247e927877e9233104476543c5936e27344e283c5005600bcc8986930d1e24644918c112956247c44c98f9231e4a9c498484b8baa4fba1e2d91f0e5200ac017890b137a264433d83c513424ee43c389af076652ac45188052256098c118897e878b19ec015802f00621dac2b38c1108b652944d7884b1092475c433968723c608c4393897f078a25528fcc4b505da1b828fad18b24ae4cea8f7c0f52e3d47ae3909438a3cf15a48f151e5805e00b41db946a909f213c8d351e3898e5e628eec02b00625ce28eacb53076e2c7a8d8d5f3064e1fd48d7c7cf020d46363a084110d46117426492710915002e00593d2a313002c9295187801649328b8c00b2d19452600594dea283002ca1d513f80164a5a811c00b2045194e005865291cb002c47250a18016428289dc00b258144ae0059406a1f3002c87c50cd80165e520acc00b02b1431e005977aa18b002cb0250a98016) (ReplayFast.packedGroup 6 0x11a613c8468a84f04eca134e3f845238fa7b5c183030e3daa074c0e9016548660979218a92b195c334828aa92309a413d8670a8af195c3348288a84f1dc4b1b5409945657aa9e3c65b284d237e32a980c91a31c6c46888de9dcb180c2fe8c249dc73b94771427f888a109a135c26b04fd1d4611b93fa813b35f4ac38cb71a2e345404e8c988e9f1d3c3728750811f023c05c5079965241e458f535b846257b294ac2292e2506d60da81e09137226c5694ef39de62a3a62cc69b18b1477eb1391dea31b0eec53f51378d6e0b1a86fc3e1295d41e65988b2328122c92839cb5f0bf22d72790cacb05a62a02782cbe117762eac8c68bc89e0710e421991369dff3f8c5d94d139a263bfc78183211e093c467888f211e560c9483c4ff182ea09dc0bb4f119e420c8c1908f10991b19dc33d98b6991332246468c849f6b62945ea4f9f9742129c5ee4f21a0e63c8419390de9d23010c020803d1d213e3666f822104e24f543884f87803a3e1a6f5c4532529374e01680310056374a282c50529fa515a6f3cde71bd53e2e02193c69eaf10bc21a8fb49dc74d6c77181251e053d567aa818302fe3e327aacff1030e3d5a69acf551a6a2f927afcf8b1ebd0b7616e8b53163e5b345d04f8b824604bc7c586c11f3d51be04582bf0171379e0658de69bd7379c06780c71bd5510e7cd84669b9f00b4017802b1b9d3e6e00f97409c2b0e943884295885e0a52681ce151a053e1e010815c9ebf048c0978f9a9eab180caf348b182d205944584e619cc206147af4e5780620334a214db7807e3e1a681cd031b6e395c0c88f54a8d7017486348b19a2622c2a34c17f030e3ff216ec0cb05b93b960948ee4a8c3029c03a5459ad26009aa2bc5b90e21511e59384a7163d510e21a87ea86d70f941b5543f89da1f14a5c4f87808601047c3400f82fe003a7ccc049043601d27c1d43f1f060c9c7cc4d139a260c8c192901e916322c478183211dfd0b36110827103b60bc41e995c1047e1adc1ce82cca87f0c8c1928f84a87b09dc178980707a61adc10d824107c60b32a1dc0d32ef150e67518ff703163e5a780d02b1d4606147cb4ef5a05605fc7cb4e2d9e023bd40c08e2c9c5334ec75e903f030a3eca713ce271c51301606480bd1da518fe35c8c050c7e2f6a774c0cd1dd14d6e095812902423dc271fc04526b538d6b1280a89c573b247578edf265e3a323e4c6b72e7d1efe3e487cf0f8a1efc71a94b89c4f38ac0c0817f1c4d38ae771818b1c5538566db8e150312061c71f4dfd819237f2a0ad41522de10cc8aa5415887a10bc8af44bf81c21ae425f50278442089c1a34e35893659826fec0bd1c69379e6f380c5019a37f26f3cde70192409a6e2d4151cde02f46f34dc19b8a50e406480c31b8150e66f580bd1cf1371606280cd017e37120f5c43303d550967f68e8103163e02750c1851d41507676981851f953b9609781231dc9506e86b8591219d505e02280d100e93ba605f8ed28c7f17f431f4c05980a180cc524e319dd238c4713519b8442089c1a6509da13a45ec8cd9054a82b031405f8dc2a8131c74a1c5407834a069c03a54058b22434264ecbb317de22b45e84c21984232742b28b94a7ff2a145418a8b115a2a029fbcacf159a2b544568acaa7d716242d453e3a4a629fa779c2d315b13b86807905502fe3f2a2e4c5c90d2938a67148ef3030a3b82571c4a709362ea22cbc6b92b76165c5715259a4b229fc24d8a80a4b31ae4169925924a54f7631b8c7100e94f6634a89c49ec7096453f4e659cca06147b153d3841a33ba25fc44f0b4612fa9e3c03d1c994ebe06080c71b814eae00d80a8a5df039c08b4fd59faa3b7a8efd62502b946e654482d315a543de7ec81851dbd3f560c28fd49dd306140c48ee8a1e3010cc0950b7950e0b4c5684e31830e38c285ac691214b1cac8dc50a3828a5922697c4351a5d42768ba858d22f5346690f80011a31426600083370e21401e13997369fc33f8485a820d20e93f86107821320d93f7e7ef8fe1042a081c8514fe19fbe426410590b69fbf082410b821321393dce852820721713d7633885552e7d000e01e8485085e000a789c2172f8139ce1868f269a63131c6984e5f898e48ca602cbf3094e128c6024e53a30a5b649e88e49804a5c3a720ce731fbe062c7b94e159eba3f840c28e5e9b6f36dc0c78183031a39026dbcd03030205fc7244d1989fe58d2573ca991a3205fc72942bd857a4fea54ccfeb1a3239fa53dc6d30d260be23f1d0f114f638842378e1485431ca415087830caa1e6c2cf875f0eb608ac2fb81430cae1dbc2bd937f0b421e743498787277260e4c7c819d034e05bc0b183c905f23754474962d06ae17d405b8821200e1f8a53dc47108ea453a3f1cb910fc63c4c86847e39726494c5738a7b0fc62a62150c7290ede36dc150814330721e0c9dc87870caa195c32d865d0d2605bc3ce882703520254c6f806d00d601641a981e30e220d5c0de8f3923861d6cae1953ca00f401c878d1471c3611dc8b55007a00e11c42378e20a00f3b24803818b1f79422e1fb830a9e273a8c24290ca854336dc15087290ebe3bf69dc97e49b6f1ca497742a18e520a844a749dd9c7a12147a1490d9da6449c0c7900e85431ca43af81450f064ee43c38693117206a40b783cf02da01ac07081e30542451c70d908f1e8e)))) (q (q (ReplayFast.packedGroup 6 0x2e545cd8ac925725b82715c7e30f4629a471553ab87de13529b4c7572cb60d048f784d50706006474a5339ac5e340a94ac6c1228d426e29c81412e3e14ec00084530eb93fd65ee8ff3975229145e34fef81964eba7d0c123025e3e827c9cfd91f2e1b047e54e658d8244d2007c6b9001e39946ef8539296e15e42cf817702f20504b178f8f1f253fa613997a09f2714fca74844b1c962634553846f1f213e3ec6f96c72756043a7c0c3b916bd3996732859f001e05dcb178f6f02f139968e68e6526261ae447482f69eaf1d7407a83409ccb003c1cb86b9239a4ed4bf88e65028258bc29d845304cd399600786b9239a4ed4bf893131eae53a47c087531cca39627c0d1cd2fe2003c7ab94e90d724ed428b8f810e5653e47f44f81a39a5fc435c93b5262639941334f5fa3860a842298e769d373a6c7f9818b1f1d3d5654383bb164d3d4e06d92351e1f01740314e9f80c6017417b4db78f3219c2684ced3201e062c7e5464d8992193265ace9f1f26062c7fa49939326405a2cbc0db00c5099e8f6901b02fe3b8477a86c11fb1003e35c8597001e52bc7aa81410a7e52dc29c85790b3e4f2c229844b2a261adcb17877105f209c413c82672f420f2cb8f801b265634d49518671196a3422495cf6b1fda3e040c6903e8b2f3d540a0800f2c9a3d547f7962f0b3e050435c800f1bbe406c8f68d051ea653a470d8de7005601eca5794b70ba614fc78780b70856112c2cb817f1ebe0afca598fdf1b6e1ef43c896231255386e7008e250d82386a7f7c00f0a713dae7b59001030e3db27b5c1832789307e60f8f1c9eab1ae40078f550a7252bc2cf81751fe2601a7aac6b9001e377c29c859f296e52bc35c817529d23d4c22993dd027639627a9d1ed1fd24da436093388b2f165c8f64e798b3e54726efc44f0b3a4bac2a04c1f9ea61b047a34c0b83023af22cbd01b1eaa3dac0c186c1224d003e3b885971cc2165c35c87711816377c0b885351cde58bc2ce859f0af239e41e58c1f252a2634725800f1f2139e62cb87710282302c6ef962f0b3e15e4087801b26564a8c73c879911d21ae4b0a82f104ce342c3384e798282043c00d92a31a05377e2cb8c0b02821ae429d88e92a25003e2378e7908de11dc0078dde9f832c7c5cc8b53101229fa605c6b91816167425b4c0b8b2e302c2bc859f1f813f9695f8ba10ace2f427e0c5350ee23f04730d47b1cc13f063b8962f02e239bc3f189811f234afc5d04e6f82825d5c20593ef0046493419a810e9817165cb1781410ee2477498991cd0a7639bc47293cb08a6398480d8d0502da05c415c91ed1816307c94b9323154d307e000833b0eb9302e68287e30b222ffc6058c1f02fe10447c886c11f8139de15c8d059a0a45aa730c729079e47ba682d0d90d8245f22cbc5970b3e341439499130cae509c7f24e4b9cee39840c0817f1c9525a639480db12d2018a716d0d91e3a138c8644d058b2e14dc29a859f0d7234147f8817529a6036cb9b801300c60004a1e4d058b2e14dc2ce859f0ee205d4a748fe52c12580401180fb249a58c47168fe92a86331468b81811a093fa68f6901b03023b4a716c59d0b3e162c3b88fe90f320d8c748909b1c5a1b0499c8fef2a86081c6be8ced0252395a716d09b1d221ae4716812926d2550ca6e8d7d0406395a9b4d01b03023a8a84dd1ed1a42550a7f4c7710f3a197caa191ed203606040c18ebc9fcb05d47b7d4e91cb3509472c8e6d030a3db2737c6b90b6a16cc9e6942c9ccb582409d94272c4e114ca164aa79cf2396473245978d72473498994970b2e3fc417c45978b02525c95086b9096e165c3949913284e19543ce83d51dc2644c349867327721ca47da8175079e0f24a74944700ce263426094250b222a9c54d45978b02525c95085970ea6509c0ba94e929ca26322cbd4970d7212dc8e691ed203605d42cb8d65a9ca45aa2cbd4e90b024a843b8818303023af43cc8e59284e23a42cb869f25420ecc35c870100021cac2ae944718564f647da8457078e16bc033876d1ac939660c0817f1ca9390e72c8e6f030205fc7214e6f9cde062c7b74f7981aa018a4c0c98120bd3d9e33180db138939e67bc8e7903163f9277acef51fed3cce74e90c70eba087c1b449819302405a4c6cf6726d226347f44d0b996a342a610cc211f3d2b8e5718b9109462e5a074c61f00e902ce2cb944701d202cc84d8f32a3db47b48154fffa02a05fc7e8433386664f527bec70f06d139f67be81911cf93ec62b7856117a13dae7b58fff02fe3ec2ab7c02d0fd555b6aa691c1060a0744a675557810a02a2aa6d1c1060a5b4a845d1410aaa422aa9fc1570b0154be07a833703ba1c4401284d4a9f33ed47cf94f90e3a2e5c2128b90aa5b58246814fbf807e3efa84dc29f21355456185834aaa0b2c7c598944b164953ee5909711164553e67cf84a7177234b45ea54e5a9ca63745cb54e58ada15cc5ee54df80be016c29d54db855e0bda845c1550aa6422c3884f57afe205f275fc42f1eae597c0c28ebea887173c13581cf148e19aa7c5c03f1f15024e0499442a99f4dd4ae554c5889642faa57c073295d52e602f805b0a7d52de03680690a7d52ce7ef8db70cc152c62298637295f01bc29f4f67a6d23d9aa4fd513295214faa4cc44b27dd45a6b748f9a9e073c0c8b44d4d83663532a4bd1cd2fe1) (q (ReplayFast.packedGroup 6 0x1c3419b838305ba54cc3ac95d9286616042ce8346866f0004984875c85ab09b4007809d01e61dc435c8a970af2167419b834126d250dc16a96b4866f0274007815f0ee2223c54b859d0af209b43cc80f30282043c0008167074a586c35c875d066e0d24387830704f23e6c2e496310af2162c31348c188ea11bc6f44337800203cc19b82250e2254bc1fa94370b964c6a136c09d001e059c35c826d292a515cae393e684db003c447809d01e6057c3b883a52c362a5c2bc859d04da0d0427388c1184b1f8c7f28b911db6319c7e9426d8ee22a5c2bc879901e60504087800102ce1d741f0973f286e1a44388826d23c52a5e079909b2a7e50dc1a0488f813a003c0af8a96882f1e8c53f43a582ce0e5a1b8c37120690d1e3f195611a8e309213cc711074a5cfa136c337044a53f204ec27929d2105cb27800f04f21ae404e94b1258e14e42bc816908a652bc2d39481296e555c13693b91cf2586c0a5834700a63f94a82907d1e9d09b634886b30ee209b42e783e11eb91afe185834e882f003c13c8085013a105c335d4b70151105e13c800f2c3633d42bc859f0b3a0274b6388b10ee219ac3cc86bf0e6a09ec007814b0ee21ae4a4f9273082d1afe134888f298a3fa2335c66b19e90b764748200859b43dc8314279813a003c35c827919ea15e47cd9631059a4ee435f8cf305b91afe229969c85bb003cb0d809d0d72377c67a859f059a05f41e894af296e3602166ccf50b3e003c13c85791f3658c42c586b9013a377cb0d877119fe0f543cc94b9295e52dcbab9379059a114caaf863729024f74b2785f5023e536c16e80012a0250dc51542dd82fa3e6c1e9824b28863e2c6e087e31b4a014ca0e8f0120e21afc16e4da5a06237bc820907119dd0b360078cf5013a1ae46ef94b726f252bc2cf817d2c360b341e58d8185f222c2166ccf5001e09e42bc8f9b2c36027435c8ddf19fe52dc9bc859f0f3205f46d4814b0ee20f4c45882cd08d133fe67a800f013a33fa67ac09d0a7109e667a827899ff19ac679d4b726f133667cb8187218519ae2cf8a97001d09e6a9f800e813b003cb0d91ff0af2167c2ce809d0cd63e6cb1882788bb7505477487ea84f31dc429a8537010a057413c80150eb21d5c91a42799f361dc4042815d01fe0404926972502d20e5c00a85370a6a1d0c28b86b904f21d4caa094551e6509e6042815d02d228b477194e90b161ae4bf385db078a036cb5991df040609e2335c66b0eae1d6493991ff013a53a400785370a6a16742cf961b0d723d4c458d1ed21ee3c04360941c8f930b4c9ff466b801e586c86f427984f219ac3e480cd017e3b3a3e4cf8b03461fac3f68ebf1e0519ae4588cd91651176e68282799f224afc5e8938d17cd02768ff800f1b02167c13c87572c361dc46e9809d28f65404a1b962c813b47fc29b800f2c36167c2ce853504f21d643ab8d810af205f47cd96312eae374c2c5866b0e865f9c1e287990bb623a404e44178f920b366698cff030a348204ec17d07aa0ecc0a587710d724e4c6e08f8b06fa0d5c1bf83d323be092c07282cd08d2369404e90790c3e105c0918cf28bb7176c85a833907a5374e3ce86b71b974e4c7144d81a3fe33d62cf817d0b3e003c93993932c362a7e1ce8e28952f586c7144279801e586c8ff859f04f21adc9c986958f3238a213cd1ff0b3e05f400791ff0af21e741ce8f9b0b3a09e439597251b52374cb1887530e52000437f859f2c363b8c3b883d3049611a43f18de71c3602843de941529660124a378f8b01ca33bc1018e94882f3e445a98b9517420bf4a114279a3fe167c0be875d23fe1e742cf800f2c363b8c29b85350b3a15e42c587710d720e747cd963127b2373c13c85b31afa33d400295af29ba080c20b861f9afa1fac72b842d1b0109e68ff800f0af21e741ce8f9b0b3a1dc4a8097570eba50dcaa099252e7e1ae4b18859f0b16586c13c861f05e20abc11494dd2772189e3f18dc1283a189c7de8f91086a38848ad88451db5189e7c8905e8c3f47fc00785791f3614d42ce815d2eae167c3ce9925002619742fb83d50a6e586c35c80e51d2a087c313861f226e1a5470b8fc0952b2a7c54a8dcb152d09e63b8875d001e47fc3ce839d2a0250dcaa082fb0af23e6c2ce97572c626494b9f86730cba0ecc0a5827906ba44dc2fa87e3275e2d4a9ecc66b044a477ca2a973f04d6172c90194dca76b02fc0628dcca3ff1ae48ff91cd27693ef676481851f7947fe9ec91cd001e555c9ec800f23fe1d4c22991c32c3605a4a749487287950de2a9974ea7b347fc22991c302fa003c8ff87710d72114c29d94370b02154caa0961b0eb21d4c8e691c327b20e942fb94f92ae65474abc957f879e0f547e0c7e31f8155e6aa683d2aa3b504c9bc943ca9f3003c8ff84532c3647348e19379277250f6a728998a7b34de47144dc38192033c0618dc2a7973b6c0c28fd2a46b54042cb942ca3ff003c9e580850d7205a4a6f9313239a555c1cb92350f3216042aa914102a24f1417b82ab04f647fa91ac00f02d20e5c98986b90f3a1adc91a93c4a7974f649e58799001e1dc41ce85810aa61554a1e86ff00021ca41e984692796003c2c08553287a1ca49e2543da9be1dc48a09425ac5a1d72a0ed41d20a94f66a4b817ca7971ae43ce86550d6e644c98991cd05ee4f16a728d04a75f) (ReplayFast.packedGroup 6 0x18a623a84772285189e46090428bbb00b491d45d38cea19ec54445c99ffe416a136c26d20c10cde06b93ac84db40640bf8fd681fb34e4614400f84da003c07e86b9132503f61368539001e03f40a0827504da03f40a086b9001e4fb4a5896af02be05b416a8c2526a6156a16ad8f70f1109b600786b901fa0504b1782d504da4dd437695130a7509b635c800f01fa0b5413693750c6509b6b17879b0cbe198c332865526ea05043b880df111e22e42ad936904d90b5607e800f05aa05aca74962f02ca0b7216ac0fd05aa03cc0a0800f27da58bc19b810f00021e6c332865502ce0a249ba93930d72172422784bb00b2174c2fb944f0c4e17740e8906b27ee1f243144627aeae5d1c48591688ba703cc0a092f9021d172607e962f0282003c2d5853b08a622c216ac337001e1e6c32f80fd0ee205e432a93ed0d7217240a084530ea639bc29d91ef0b560d0c16a84ba8b930cdc007879b01fa198c2ad8655322658bc9ba85c90b564d7c3cc8a98866f03f40af800f0f3603f4b17865f0cc605043b8855b2afa3d7c29a81a726d20cdc3a9821f23de3df451543a58f4634aa19bc75d0e565f941d240fd95be1ae42e9833715be189c09d800f27da1dc428b86b926ea1e6ca74811d2bb609fc573865501fa03ec3c4924d1c1a2a545c84adf866e1ae456f844f12612b7e633800f19e2189c00796330f360cdc9f680230036319c35c80d902de02a4b4d8deb2eae2b7a633c62702760cdc00787710d721e6c08e96130caa198c32f80fd01f6644c2ad9543249a5f942e4853512622b7e60f8d0515be45b2376c53726ea036c17b822704d9189e00793750c4e1bb435c86328c4f33cc227800f066e319c37686272d3d33ce007833718ce1bb49f686b90b5654aca7488b099e316ac29c4c67866e319c2278cb58d7224c2633c00f066e53a43768e59116205a43ac85ab1e464e04a0e911b288e0c8c7a846ed866e036400786b90dda319c113937505ed319e19b80d9001e4fb435c86ed2a325fc42d18c2ba2da546c86d46ed8d72003c0a2833701b25fc4376826d13274dd4a4f426da6ea14d41368f990e060da2376c33701b20514bf885a30dda003c9f686b92962003c60f8d0522da138c29f844b22a61b0486446ed866e0364bf885a3028a058400793ed26ea1e6c15085350dda52d4331855b184a17dc7e6821f06d21c3c188830f132530967f28d0493270fdc6848e0d1326009c05292592871264e4ed8a310ae6264a5b4c0c3019e3a8a313c2cb01ba16aa2e9c8e9293d0cde31385d3066e003c35c85390b562b9e2278c0095734c4481246278d720cdc313844f296e12ea313c5d3066e003c2d582cb0c4e4de40ba4627801e4fb42e983370d7216aca9588b12c2605d22e9c337001e1ae40a296290a7e174c2258627293e4dcc15a8ab88c4f0cdcb1486b9001e4fb4a5881450a7e112c6828c1f0c4e2b7e71684e30d82454a55cc7e31c1a2e4254bc0c701924342536ced11f92062c8064337866e29b49c04a9597662eac6968ba494db003c3cd865f066e0004a138a6c94ef131c6784a6d866e0df419b800f00021d7422983cb00021e6c32f865527da28acaa6956d27de56f2314c62920510d1e7f78dc4866f003c19b83470f36199432a93750d7218cc447c0df05ee0bc40b195168c67544ca548c010b5614ea314cea11f290d1e19b800f0f3e0d1c0be839d0f3618a433196130caa644c1e98665050e4fb422986b9044a18cc0e78759299e1c3c2ab93752726535444787999fca4f2a314c00f0f361954c898347001e1e7c19b961327da09fc3a186b902fa0e74314858b0a6a0f142d584bb0176035c8b497571f163c044478fd50f3208543f5812902463bc2447d04920be138c7844799887210cc89e46298d7212dc9e24347868e114c8e18337001e1e6c3a985f72afa0514b0986630cca19549f686b902c6069c1448fcd0c5218ccaba805d111e1f8c3cc488f82aa155c2688f328f331e8c54a46298c525f0c00b9406868f003c19b967b2afa0a843cf879b0cbe199432a93750ee2058c1448d05292e14d41a38c531fc90d1e70d875d068e4294ad98e2a866f0cdc0ba45c98d7212dc73b4337801e1e6c33193ed04fe0cdc380872b2fca1ca4615855f0ea61e7c1ea93750d7255f4a5a83a501be0bc417b822100220f1c2e446279e8e45ac27191468b931f8c7068c0715be2da4b668b34874b003c9ba94b52afa4fb413f8f5f1c36406c2c5807b1a0a0e948b6433782ea003c3cd865f27da09fc9ba879f0ee21ae4abe94b5292e162c29a81a7284e09b419b87591a0a386c80d807b068e34241d2ce1b1b8611d404d87c310c60a5470684aa868f4fbcb1643378d72003c9ba9497034e09b43cd86630ab6197ca138535296a55f40a286650caa4fb413f875d1f9a17dc35c87e3066e494c54a8e0d050e276c1129406866f3c6c65a84e31d350b76573901885ab1774a27426d8a6e14d474f409d96be29dc53696cd1571003e007809d02ca003cb0d809d028209b42e98539296e4de435c8ddf02be03cc087853f0896059c2bc98a9184909e63b8879904f109b6007809d02ca003c04e826d2b2e03cc3b89393152e49cc2bc992484db027400780f30282043c0008771111e1e6416a94332bb209b4abb94df211509b616a85b90b6a027400780f30282043c0b3826d0b66))) (q (ReplayFast.packedGroup 6 0x18c4447863b18fe2f1a641c3b328e25304c014c7f87662f44a6c88ed231e51cc9538acf03da2f2a31dc2c90c62223c1d9863b1cc53146350873d271118ee43c8e652fd6220c482863b07ba2b6c0f692a717dd223e1d983c917a6145c4478c8318a215a438f84c72686291443f867d10ce31fc27283f9116d223e447851717fa2ed438f8a451c5a19f4735c3f925b518c61648631323e254c5e383b31cc721e45ee49538766398c5ac895317a1398e1d98e631ccb21e45d94e63afd6220c47b863b29b239861ed8b648c630b24c8f8bb507662d9c5fe8bd30c620f2c0a68b3305fa419272fcff5150e1a145ee463197fa2f4c3188a92911f15bc4474e4d870601d2716c4c726165faa715d265236e1df2164c0670a2e0b241e48e18917b2d845468b2d173a2ebc1ed8b8c8593019c28b8e190ede1ca445e84cb0f064ee425b865b2fca24cc96282c90ab9385e1ed9222917b019c1e783d117ee1ca403383b316c22f3495c8a8d165a2ebc5ce84c723ca1a1c11882fd0e4e2e345f188bd1c2e5a145f54e1997ea2f645d78b9d0e3e4f3a70bcb6107b22b5a6efc67d1489374e9ac94d89ac349dc6b04da5920649ea6a3c67d1511130634084c0971b1a9c34382312ad2538c95e86ef267d18fe5c68b868667014439588b706664fc2130c26124e918c63428a4480cf019c318940f1ba616cc2da86b91b3a351c31f97349a8f36746be83f90b6616d435c8531268e55847da4c239a8e290215bc2b707cd25a6c7b87829163035499182ac8e6716140ba8f672cfd1a5634a81891bbd1a563998ffc8c631ae4033869507a222c439485310c6225a45b6c0451ef125a635c80670d2a0f4445885310e5236944b484fb0a0614049dc8c091c5125a635c80670d2a0f4445885310e523694318896905e20f246e983b326ea1e0c6f38efd0cb61f8c9628c23182648845b64da58c62037c787992898131ca41e882f10ede385c9a394248d2b1a543b980672cba374c60485030afa36949bd81570aaa38a41f382b7195a11a41e94c099ba62b8c8b6469580ce0a0428185850572597434a86b70f3a0ad44cc46958b0a1dc435c82f1248a0f1c4c68f9b1b521a5423448b18c625884957854285370a6c45884a31811385e15b82af0be937a60c191329bcf45ec8b6859120c1377e0c18e6a9ba71ae4c9f806685570aac15b86709b8b416c7e881851db10a6e25388b0852f42ac14b829b1d31370e6e18dc5031a063c72a4dc59cda06447b64dc39d7a3ecc0c590009b4b2b8c7704d81844a09f41994d4d9a9a398c0c28f609a9b06040bf8e4c94ef053453b4d39a8f61f2669c8dae84cf4de40ddd92120c1019e03381bb0a0604ec6a696b7185506ee033942104ce35340dd42679a9a019c35c93b92ede099c0b38c1f27725f9468284e30f9135968988fd303223b6a6a6c0670d724eea69cd141057112f634d84bc93571c3c4d544e7a866139a422c42f10891b1618286c499ff086ca6d4cf58ac2397a679c76b2fb129ee1148a7a8a5310c429447798d161de2678c0df2b1126be33d89ae993719dcc6744ed807a13b263dc7412e2d171e1ef85c698cf04849774c258eb258aa610c52d2efd2a5610c8d4c94d30f0c8444061889e0182179c6a305e51e460628790947f08a451f4845819221124a1c7211935246e34c904e91831dcc84848b198a2126c61140b39db6417c0c0901680cf019cb2b80b30eb24f123bbce65224d133e15c8dae8167019c3ab86b90ede51ecc8993b90cb646d405984cb0aae157425b8933059314041fb8155214102ce03387592cae644c32a947b0ede1d5c059879b18ce1e72059c5851855019e35c806702ce05b40598773099648549508503153212dc13340b380ce05c4b2b806701660b246ce8c211b5d0b26033965702da059c164826d016613ec15c8c251ced0b26033891b01671dbc730406780ce05a4267921501660a0615c917a8167133c90a806702de595c3b7872928f6644c9a493b918521954140879b1cb213fc63d9485156655d4a7b82c90ffa44948608a950165133e033816900ce140c0b78f6e80cf019cb2b81bb95c63592033c06709961dccb2b85330a621ae439484cf308251ecc8993491dfa4ee446089332a0222c432a865b0aae140428183f70376058c3bb41bba6f2022c0358027037654f23bbd9130cba1954072821f058e33c2267c0670996157432d991280cf595c4a193493226197432a87292cae51ec3b785330a6233cc3cd80672a020f240b1815d0116039410f82c706bb0f9c4dc4067b22619543cd85f70d264ee477e85330d720f3c1e48175035258fca27835d05921ff489287e31d7a511c0338fb5101229a21aec65d0caa0f9c16384cf06ba1dda679d3490bee644c349865527721ca4b2b8efd28f61dbc2c2920b0f3a0e64abf4cf187ce38a23fec7fd0fbe0f5c5b34c7b89fe60aa633c4fb2c5930a61e894d2984b36c454c4adf80863efa54cc7531531246e90f84ff00020d0c1e583350e2236c448d8ab09533550419a91ee952b42dc2b0923893274fbcb25851492870ae4485cae322d523063b793493226195caa048b18eea5122447c56118f51f268a9929521911e66991855a8ddb3f5c80c818b1db918a631491671c3e11c48a646c5a8d64f5207ecee501f918ce92192490d89189e31389428c5318a4709846f1c31) (q (ReplayFast.packedGroup 6 0x317486b4f7d860a0d2a76aced522513de61ed8b529eeb0aac1f34f69aa16007cb284e97808200f474b4ebb9d7651a47b44f6f9fda3a040c7903e9d77060c0bf8fae9c8f06040bf8e469cfb3aec7d78185207928863018a20935b26b473e903a9edb1d8c3af872b2ae53d9e205840900e6580a7b0c4e31e953d7e7dc81851d853d667f5818d1efd3176869858f2051234e469919e95f701b457d429b853631727a9c07f00fa2322799c0012ad509ee13d8dfa9dab3b540c490569e470374aab4f1b8e6e1484c584d478d0a351a787c715290522f611f88bc9e0719741634ee98e6e553c3a547178e2e1d2a732cdaf1b4e163c690495592aa39947748bb9178e2f7c39f92471e6e2f645cb869b24b93ba68238e6512aa475c774924717722d6c5ef8bd5172e2a1c262873f0e460ffc77e8ac7164d3bf62d7876d05fa5cac8d34ee9a90e3b9639492469aa71db46a94ee38a3214845e04ee1894e15b48414ea18ada14847ba4e659cca160c72848d5964a235458f4ac7958e39e6182837d2da6518a732ce6512aa1e1c38080010b1a5b1c73c92eb02aa0544087969702f939be0878f189ccb62fc4aace6f12aa3992640c29b190139965dc8bdf17ba2f6492888ff0f4a612c5cb458d8b1a486a728ce5122f52556732904712a90e3e41487a5071d255673794e51d422f745ad8e2d07722a1c923871f12aa2f5433e8bdf17721cfc5ee8b5b07b65112768d465164d39361c28e4c9d7f1c043ad4ea18b0e445a74fd62f13193a6e811875a8c2308443084e6f9cde161c8bd4e798b0e156273bc2150f6539be2c38e509cd744b42c7903e8b1b468482c858d20a9399615c857e9cc711043f14e5f81ba271243ec45d10fa624a72dcb2507762a12728d0610b1e45d22bfc57f22f538b65ee8b5b076e2c9a70cce7f03223dfa62ecc3b0932317253ac6ad1971095e192825714e932e64939940995335f423b846f1951320e2b0856d183131fe1ed8c7e8dd315843744c7faad246aca5146e9898e1ba2604c6af2e0d2a660a3929c94ef3f44bda9014947b3f0c7ec85e11f1128ee8ae917f0bc242ca519cf871f3603e4a2c49e79eb2396c0c28fdc935b26b40c381851d7126b67d681891ca1254e0a0844b0a850a5614a8f02928b113cb47492788a6113c37048bd83e20b1a1e8c3d711c50cce51983ff13cd0b265f183ff173909e6164947b04f10b2629882790592450402c84b912650ba65b688410dbd0b26267827984f2647c174427987a20ba4c1d88bd078e0b241e882e93076132c45e8a370a6209e43b9833317ba23365438b27172e22cc5ea433380a2088419948bd8a6214cc13c82c905d222f41d982e504e20e644a280511476260c51e92bb146522f61e88cad07a51cce95e968087a30ba4c8f827905d20b242988533076626b41cc8e5e85d3019c5ec82c985d20f2416442e985920f4426582e90eea09e429883c702ae597445e857d2cfe196c331873315324d8245ec2c902ae48521e8c2e9059209e4b2e83d119624a241ce966d0a06396231dc4c719710f462c28fb122f50ba616483c900ce145c70c42c985d2647c16482e9196209e429992891172140c357966d300a14c431d82eb05da0f4231dc2c905d24a2427d88cc87a3477c72c42e985920ba413c853107a20bc435b93750f3a13ec28093b918110ba61649841124d0b26164991f05d109861ed826085d30b2413c85330a620ecc174863b05ca22f231dc2e907a632b44a942e98c760b22173c2e705d201d2496c80d23cd22f6138839900a2274c4c18937257626d231fc3d307330bac176807485930b24394806717ee0ecca0983cf11790b261d9806717ea0b24a6c892d16c10b260338bf684f30b243b882790c7e1abc6589289300a49cc1cc839d09f6140c90595410e52320a13cc2c90a6618fc3578cb12512601427d850318fe1ca4150868b1be609e436f862d14ed31fe164863f2512140c27d8cb10d5e60142998c7f0db61b7c3a9862d2ab609e453bc8411cb118fe31f806717b118fe31f83c90c7e0b243b88a770d5e32c49449273300a0e641ce84fb0a065504641c6e12ab64d7c15c898c94ef18fc164983d0c7e019c5fa8bcd175e42b49148c828c7f0b24c20863f323e0b2431f87710e52019c6e9920b05f62d845e683b30ac229dc1ea83d70f3a1adc56b4dd38e5225a231fc63f30820b2231fc2c90ee20ecc28b89270d5e32c494483d509f631fc36f863f092a15bc6e94c7fa51213ec34688cd94560f4a31fc63f2c721b6c2fb954105f631fc6268c75119a306a63fc56114ed18feb1c85170c7d249e03383b316c23ec45fa8bcd029a131c91e48f987aa23e21d0d7eb175d0b26164991f074118c68d5927487430e8431884cb0ee60b241d98bdf17ba1c7ca728b970d062ea43bf845911ea23b4426918f124e2d6c186924d2a822f5488f86e0924f0f6c2e198ab24ea2b4445d8bd6874331fc31884cb05920ecc28b94e5124e0e84a6c8dd311da12548c7888f28e64a9c0ab92c50a02310ca538ad4874328dc5988ba117661dcc1e38a91109e2f9c45b924d298a0e82493ce2d29b223d447688f710aa463c49387a716aa502c5a94e2d96ca2ecc5d084990b2a249c4464c7f8c760b22447c65b0cc61b7a31dc3b317fa15bc38f8ba3176a1a0c24c877f11ea21346708e6b2d1118c631883c90592) (ReplayFast.packedGroup 6 0x19a468a8667012a462495086573226330201ec04f04f23444027861f0cbe199c38586570dfe14dc29a8d1502ea00f431386d90eba038c2ce822724ca5894b13855702b918fe094812319ad189e01e804f0c3e34540ba85370a6a195cc8985b50b6e09e4c9587591976503c386834d1afa16d431381031b5e32a44ed89ef09c610446714627a2e218fa01ec04f0c3e345429b86ff0a6a2db42c58657322616d42db8279325600f4a0787431afa16cc9a38ae70b56189c6e095f7228216240078cf90c2335f40188d3319d618446d64d158a6a14dc37f82770b2e004cb9b461f809e09e430f8d11a9be342e32b99130f91020e6be85b50b6e64ac6c2842d0086020c3a180310eb2358c097934c8dbb059cab2461f809e187c2ce86573226342c0b392a11fca36aa30fc6570cbe187c36e8d0b02ce4a84c89942d1b5e05c467ccca9193363cc61c461f9932013c68581672542162c2da85b704f264ac32f86570eb25f3cc8986df19f24f8469e8fe51afa00c468d8d63025e187a685cd7d1b5e33b62718cec93e735f42d989f307fe290a13cc52d04f133a66be85b3059132de32f85b30cae16d4b0682250dbe4f324efc6690cae0a1c6be83f90b663562027c04f29c100f601e96c31a791c165ad8a8707722f72027ccb7027e277c02786572542644c26745059afa0fe438587050b661bfc11183390a0932de0278e650cae644c6be85b30666450465b4cbd89ba138c6744cb78572368264cc0831a2e033c688404fa9c20134027813f13bf0df4bad41039afa16cc4ef83ff1435013e37f875f0b5a013c09f85b30b6a1bfc3ad92fb04564e9c834810302f20cecc3241038dfe1d6c1158cbb2b8e04fc334865702e20a14081404f8dfe013c3af410381ba4bec71a404f82ea16b406e870b0e1a1bfc3ad92fb045600dc081804f1a15189e6be83f91a2e32643138d15108a32da650cd7d07f2359c6b68ca1197a21146b44d279306256c1db89d299f3352c693820d1a5133067f28cf8807b010c01e8cc0a4cb1c348b8839d25c1497611293cc9a0f08941a44cf99a36341c0bf8cf8a4a71d6c9c2875e9a97349c6a54e4386720a1a6a6c879174d333e6c38cce93cf09ccac441339a9a390c4f38e4b042604cc01882de8a83249c2a052498d161e12921c9b5139617ec4dd523d8bc2287a6acd5611ab22a222d3c05f00ba169a91dcf330a0e48428f9c6af246d413677191729fbb449c2c9912c97171b345c54f738d12540caeb86e09a9b392c21b842d1a9a4132099c12f02653dc63b991f29edf3f747b94ef19ede06240c18e6c9b6f1dd41d38db69ce33bc40c28e3c811f023c3384133824a04cc7bd4e45a7f6340a4f3c9e71c8a39c40c58f709c8b06040bf8e44a06340c41b3502d8e8e45f2553c98d1c9611bc55342d785ae40b27add7bf0f0539767ad81851cb948de37095310dbd095e238825680cf019c00751eda3da459291ac20b21e148a6b8e80731801486e01680311e7d17ae0fe85eaa3ff4ed47ec8deea3db1b048bb51e7852e430c84f829f1d45474ea928510a397588484e4d6b8cba35aa8dbc88f306262328d5c431086e44f22f5c5eb29cd0e8e3ba83a29de73bcc5f951a18e02143a6d0cceb09c23682852c0e714a5320636084b08a6714cc29880748c3b185485240e98c3a03a2349d4110d250a6e14d8c80961317f43018b089fab3f545718bd88d2708ec34988df278e19c2131c1c30d02098a848d091268933263a08cc8989f08c43b68c4e8ef31ab43bc5187842e581a894c3d90e666302892c4993165238e4718ace96272c4c480511fa4722f324cbc689132d43de5ce9797173d43be5d3849b1729439e43184b0a1c72f345e49549179d39263958e48a1af1a1491b50c199c21254ad850b78d0629fa855c0c92179226e44d8ad6a1370b4c566489b91362b62848c883120a37e2844c3ff16b941768bd905d1ea1420eaea98d2a0f31a3c3978e52a0cb16bc8e5505b99fe08a4baf50578002415a644c3050699321e6448c8693f71cec4fd47498e2a1d2282bce4d0ebd415674a875a8fef1cfc3a08bf08bc70ffc358868d05ca571436f85f7092a228228ec76d05fa1c9ca64447f8e3e1a0c3bf88f310ce23d44268985098a11641ff8a0919c252ac272847f092e08440e2851d0fee178a827d93511d941262fb92f8a0871cac3ad48d185fa2342820c41110e540ee0ec91d290e71d04a8888732aa140c6877836ca053180ca3f4c0f88ca118c6078026852319e414842f388220bca398c2fd0e61407670592dd0ef5403608884f89fff0904c3f4a7594ea1b7a7fec6b105ca5c1a7fad0b717b118460948610848b091418981bc9fdf00f4a1f4fed8cb6198c36c4fe98d82457a7acc7010eb912be24284ae8eef1ddc8614ebb9eb23aec81e480f80f20a644074c7398e61a2c9454fdd8412084c84f4fd9a76a02f474040078416001a7eacae3175e12645ce4fcda03a15727e4c101286d064e69a8be303262fca7e0c02d005637427dfc213042a438a7dec22303b53ed65e18b57076e2c8a7d9c33f070d392672490e69f63461c11b95d0901f084c40746238c4a188c03a4de99bd241827d7c449217d3eb603d80811b993e560238e9c9f234c9c36a86cf2d151ed612c87bb0f693e2e07091e09eb33aec7ac4f89a02a3f440c6912e9eff15bc2b689f898bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149054977800a47ea338c0050ce11c46002871092e31044c414967a68a2eca406c80d233d25965e48d611795258e32e86650db1251672283b09263007c01284631bd922c607c959302391f2664e8bc28f6b00143b88e148f5b0f7456c478591d22bba34ac7390d291c365f58ad72d0a2f8a385cbc517a64d5c5d146ff857e0da236ed245000a22c234ac6992f6119a6c258b9c8ccf198c23290670bdd197e10a939c8caf0d8cc4783e68c8f3964b36892a8c8b426c541463fa4965db230fc61f0d2a3fac0c78e7e8c3f1a5481e4611800a58d22edc7030ebd111e22392ce84af10d412b45b987aa3bc22dbc43d190116d6035905a8b671aa489445a79f9a4a12293c7251df9141604b8fd8807b049401e44cf8b3a251220ac77321150dce0008a68869b10bc20a410382065102001c0c300050cce0168d2e8207191c32240958b163182041c44f1d1d01363428526807b08241b940078866001a002c005012a017c02d803d0a86013201ec005012a169c0258045007a197c333870b0b66195c2da804d0b3e168c6d78557020651ec36c8cd3190e020c6c3856b140909ee06387b484af11c4064964725ee12c201ec0051afa0fe42d985b50b7200f412b805d0092012c2d3827b1a36561c68f8a35148234340ee941114ae15c44f7427b84ae00142d985b5248609ea174c5bf148109ee00282570b4e011c0228cfd030a334212bcd39007b0014385809504ae00f42ce8ae52971040e00285a71b6500f66be85b30dfe09ec01e81030ae60ffcc1c8a4a84f75d7400285a70096012402385b51b5a350c6c2941f2479095e00280950b4e197c32b86d904ad040e02580050b4e5d7408180490b6a27d44f7851b1a81095e04a8d7d008e01146d78257010611bc68b8cf7030a331212bc045009635f400285a71b363344237979b13b50256a3d86dc81070014bf1403d808e012c00285a72eba040c6c485b3007a57ec4f08a48807b5d7400285a70096011c2d985b51446290c52695ab1b11002e071844f20a50016005808300b2017c01e80050b4612e2041c0831afa002c022803d009600142cf8dab1b32333c23789da809f0ee450c403d81060014005975d0096011c01e85a1009d00f6002858b0016012c022803d02d609ea01ec00b008e012cbae8103007a507a041c00b12420012027ccfb0205002e0059149012a001402781450106038422780750cae375c334870d0dfe01843ae822504ad0256002804f028a020c070844f00ea002c32b8dd70cd2393446d8094809f020c00286ff009e1d6a04ac22322920252041cd0b0016195c6eb9149000a01340a286690e1a1bfc29a81a700c6020c30f8257869202561428094810700140268535034e3a72026cd7d1b5e13746d3400b800a002c0a28279009a168c649404d8dfe01343ae804d000a195c37f8505322605bc8a089df01be089c82a84ce809b002c0028d7d0e1a1d644e7861f02da05bc1a68ced0099013e3d6875e809b19a432b82871afa35546b18d331b2a32ac12b8cea807b32f46be400b800a05b40264005807a195c37f8785001600146be85b306663dfc6d74005807a020c2d985b9000a1c34027834912ee1bfc3ae8cbb0016012c022858b04f735f41fc8d9d1b1632bc3f1884519a5013e005804f002a5c7c0418cdf000a002c01e8cdb12c609ec4b3896101061bfc002875d197612646ce427b8016013c4b185b512e2012c29692ad12c9002e01e800b0cae1bfc3c287c88017020c37f80050eba08a465d804f08a64f9c01e86570f0a197c38685b50b6e162c296853732560ba497283990b2e0d24650914923e10016041804f0dfe051c3ac8227000a571c13d844f01c6002c03088e51afa0fe42d985b52ac2308a13dc04f0eb2184431f804f0eb20014ae3803d0dfe051c04185db009e00f432b86ff0f0a1d6432f86d90c220014ae38083044e199c03682f9292a059413d84ce8c7f348432f86570db236ec6ce8daf0b2228e22edc5970bb518461be804f0a6a00140a38083007a1bfcb8f986501e6165c0bc45dba92a2b9a002c03d01061c342d985b9000a0d3c01bc97702f90016041803d1f4a020c66f803d0cae1bfc0278785044e1d640a387431afa16cca4a80db11ca60042ed844f00c2210401b8d21000a18fca9383330d723dfc308463f8b3a06ea2edc083007a337ca4a86570106036c01e86ff0f0a24c402787590106089c0a388e53002337c37f8d7d0062162c29a8b6d006e3e646928d210c7e176a573cd7d0b6635cc6dd8caf265e34da313c0db1c69187e32f85b30cae16d437f86df24ba1d7204ad1f11ae5020e027865f0cae1bfc04a80830db61d74ae3861f0c4e113ca9189de8c3f1bfc32b804f007a1e14333870b0c4e16742ab861e8c4f020c31349f388de3262041c083007a195c37f8785126353946d74083809e00f432b86ff0f0a199c385852d126216742ab8fe51a36020c6aa49318cbe195c36f95d30dbb450430fcfe51b5d025602780950cae197c36d861f089e00f4498817c812b00f40278d7d0e1a16cc3ac834b2bbe025230fc03d0c3e197c32b86df285a27cc8a08d7d0dfe1e146d78c9908de138c6734627a85a197c32b86df19d1187e01e804f1afa1c342d98759069632dc04accdb2bc900f604a8657322600f436e8dae812b00f4027816702821bfc30f853516da) (q (ReplayFast.packedGroup 6 0x5cb44038763032e000438189913186192c49785770b421b8406f822711b610744a28fff0ea20d64b56851102c2398a4a2c57312ea0f62497c52d073f0e7c2d24811957a2bf46868ac48c9714b4137898f0e021d0c4c893210ec6065c403972d00021c0c35c8811073e1b8446d841d125e0f14325492f9fda4b2c5e8481184de26449908be68c972cc45f7992f16221cf40e18b652582192a1cfc52d04de263c380972d073e1d8a403c52d1022201c25a85ac902314b425985ac900f14b4137898f0e025cb474e87628e27159c6704197b1862e8c296826f131e1c04b968763032e1b841cfc4b3073d0e6ea7496a302e9065e0cb852d04de263c380972d0ec6089c1cd813920d216b21cdc26f131e1c0429681972e5a1d8c1cd841d100e0e7e25a8e9c873709bc4c787010a5a1444a688763044e065c0008713264226440d5839f100e5b3c1cd48078a5a16b21cdc4b51021065e296826f131e1c04b968763264226441cd80df0002050c113819d0e261c0cc61906900ea3fb420e92cb073e3ffc3a883d52d5a0f7c0a5816302c243b40cb868d12ee0a2c34b81bf322e201a3a8c3b102c656021cfc39f262a306c6198b3d16e6131c39e86a127610e7e8ea8b950ad234543be439b8a5a09bc3b186e1096612d42d08d691d39065e61e8c33180e2bac39e819682333a7408c91d284df647c316892f0c56501c6d098c30a5a367448885ad00ea09bc08c86cb0da218b431580750c2e06ac1cd89c51e3205e490281092d462bbc8e9815d1fca4c9466b83a713590e6e36586d10dae18b4315807503560e6c11d897718fa4c0c4a2439b8c56185c1cd823d04721d4411b8f3907ce0e7a1cdc6d10dae185c0d58cd7050a5b3c9958d7d2a66474a137c6cb0da218ac82b862d00ea185c0d5839b04de335cb6781192606369c4a2c08908cd09be1e9823d04721d4413782371e720f9c1cf83a3a43e28cc0ba439f8a22108c7cd8d0287371b2c368862b20ae18b403a861703560f1c4e28dab19ae2db41d1839f073605d490f89449b575b3c08c8da7a3a64c0cbea8da902e93686315861718424c949654d9d925e18ac316852d280e16a2497c9910bee14b449789b5134e244c4ca4d9b808e39624f3c0db13cd36667a08dd91e8a211471d4d9584f21d826c5ca690eae051c29f4d89997a0c149984d878a5a003a6c2c5791f3615ec2104d7db0b215540bb4d73a60e32ea6b6c76721ad35a602393169acf0c349d14d63891e2154c9e4d61a5f24e04a32862b2a9535660a08d7f2381075e0eb805099c34d149158ce09aab19e4bb64d4ba3ae521c5444d43829a131ca3e46079726350c34596d1317e2c7c1d983c916a63de43034d43973a205c5c98b9f0a361cfc87b8ac112022e6444e872f0d1e62048eb9901251e48945a983b3163e17f46f88b9b1ca62b2240bcb931a7a205cc8f8b9c902f2d4c39f8769098a205a6a0ccc91735205e39483972772504c1d983cf1732174c53f8b1f0b5e1c8c40b4d3d87920e5a69cc8b7249a526498e4d1d8aca3472047d3fb011d345e11882fd076a4cca628c737294652f496c4b1187b63142586d0592026060476b4b0b8612345a14bc297218508961cc868d04760f1cb718289044a51823bdc6850ef52c2658495ab161e180c5884b09961a2c245854d3796b20ee45424d338d0a42da49fc93f16cd34be6f490189a5301e412b4c1d800232ec73c4b7d8e060d925a4c001197655424b2c96517a52c165d18b7d17d125964b68ba2900f2f2c5e48b95100e49d21ecc8b31ffa0f6460e8b4917122c1434187fd00190f665ac8d2507b22592692c3b71649348615586de9a2b34544764c858d1a25da52ac6890c461b62325d3890c961a846428a55111532a63448ca8982b1a0c33e8c149a3f3ff468dcae7264e4b5a459cb95150a2c944598bc89a332d8c5b08b5f16a633a448d4d17839a0d225c6c3b51719212e425924c87b30f645674d15a4fa42b45c84d1187ba2b3a67eccfd119534360a6871f05fa0edc3bf803511da1944c2d4d0b87ba2b2267ec883120a467a67dcf39146d33e634d991699ef1dbc3478e4899db19fc3438a8899d719e43438a8c99d32d5424d8b608f6f1cbc4f846a58b621a943db4ce7ace62b5a461d81f1185338e3a082f2995308b43384af187ba2bc2408cfff14710dd6109881106e90b06b5181ba843f4d7c1608ca882930da40a4821e800b00147b84cdf800a48ea66dc0051b6d335e0029534971700145c5408f800a023a1d1c005074513f600284fc98e700146394cd3800a3dd2668c0051f21333e0029098998b0014a484cc1800a397a65ec0051e6528ce0028a32855700141554cbb800a58da55cc005157111a60028468996f00147ab4caf800a5022135c00504d532b60028d18995700147ae4ca9800a4c42650c00526fd327600291e88567001415949c5800a2712649c00523dd09960028264891b00142464c87800a32b2640c00523b1318600290a0833300140cc4c23800a5cfa5b6c005250118f6002863c95df0014b494ae7800a5b6a51bc005146d02260028088855b00141564ae5800a587a559c0052a0129a6002962c868300141a04a4d800a596a521c0052cd528e600295b88a1300142844a35800a5212515c0051455288e0028ab294330014aa049f5800a409207ac00501e92786002921693bf) (ReplayFast.packedGroup 6 0x3b342798ed709de52e427f803d062e011c1b7804900321d0c1b498650e0638f43ae832504e63a342f1d4f31d9100f627f80471caa012c76684f31dae13bc76994b900963b34023804906de395476e84f31dae3a6410481250e8600f41b48823060a24242f142739da6011c0248e5500963b3476e84f31dae3a641048125006209cc01e88230bc726fc740859f124109ce018804b1d9a3b4c21780471caa0dbc0248369060a3a641048125002600641a285e306423a3490e86c5180a2da41398dcc8bc7012c76683e9006210bc387870300923a6410480471caa049402e8cd5068a3abc2f18e8d29fa3e346c085bb16d237343d784711079178e1928593b0ca38f227fc04b1d9a011c72a84f31dae017c02d84ef2d063b72094c7d718cd026e1048a5280ef138c76d4041825201dc020902b09fe026ca1c852981a65ee227fcf1d008240ac04d81292872034c03b97f10df904a609490da86c3583caac4129a1b20104815807702be3c740948ea32c7e0d82094d0d9008240ac04d8f9702be3c740b08e0109fe434427190c902c642ec09480771aba0644b3290c309be1ef486a87cd28422294afa90b90eae29a227fc0412056057c78e90d92afa0d8626f90d482530104094902a86bf32b4b094335ac5e487c14fc4ff1979068e19a87108253026c7cb80ed01ce1c2c7fb409b81363c74016813700ee3574a1d83451d46068cbbc9559017603641ac90d11c0242e409590d906c659947b787bd02523c4c86a90dd144658820d1c07728763a8c8618137008e01dc6ae81a32ec606a4aac816102c6434486c90bb053e0d7cc208c8706c247c43fe83eb8506237c9e38fb086c362fc7ea435fa1b201dc15c93b9072e62fcc6f8afb284222a4923933719050a7e8de90470571068e861818f1fed026e03b815f1fee026ca1d8ea302da42ec1af90c307160d84186909f05860a7c55f4129817a00ac6a49664813735740788137021e000452190da80ff15c48ea407780fe0fac04d8f970c963c7428b80772c5d026e03f81290b263c7404d8a970f09026e2c581290bc643640d190d50b263c7426e90c921a210ec09e8ff70f22432c3ec816b1c0200ac03d884501363a8c3de87c3008a034c8e296ab10c614a410184b10c1649b486e47d988ea1e123c8d0d9034643542c98f1d09ba432403b93d08f0b05ac700470b82be3c722f1c15f1e3a164e86c84df07d743540d1c59f21b504a62d090da80ef43546ae80771f2e487c65e850721b501de020902b02be3fdc86c84ef0222049c076943921b604a4b1d94e921a201dc7008a9708ea026c3ec87bc8253168403fd02b008306740208ef51e021c2c7cb90db2d4643441f5808b2cde00fc66c81291ab6355c2c990d9280a1fac2f181a30f0a38043f487ed08ea4bcc41d945d013612ac258867b00fe01f4bc8869d2e151e161058357213d178e020819d29d23c022c9c19d00823bd43858593033a010477a8f012d46178a385c02d00563c740b28e008b2701047cb90db033a3c0477a808b2cde04a4b5190d107d600fc66c87eb28de3dba1f5c43b085e10d486a90cb21920d5628093d08083436c1aa80410a0e0fac37e8f1c87d735741cdccbd243d01060ce962f008243441cd835521aa010486883eb2c5e1c2c08e81391e3a0d1475180bf0312430c1b18f6f0b26163c86c43eb886e10c486490cb07d653aa2c9c02d02521faa020c70b023a01a402090c3030606247fb93791d4501061aa90d50876164c385811d027258bc0948363213e3dbc02080cd2ade3c72385c0f11e3a0d5437ed0d50c97137c86c435582520d5432590db2186586cb0485031fee008c00d83630302427c7b78ea3008253a405a96311c02035c86590d1085e1e4423a90d88c970d541ac90c286ab060c7fb961b21b504a66ae8131025e048c09490d521723e5c78e80f12c5e0d5437e84ff0e21178ea0290d88a2357bc9938ae729a5107623a8844883743d47028ea7108a43ca1ecc5851ca1053e18a814f27450eb65938b3328e6240c42a942b163d0e7e1cf8b271c0621449348b3312b650ac55d83ad165e44ec9398b2924de2c721d6c39f164e380c428942b157649a4599942911da49f49cc927316390e7e9348b3312b6630c591936326ca1c74597913b16510c76596871f0ad2619c476927d268a2c82137c5730f01013e25a95dc801b013c0068975163d013e006804f12ea09bc18e8b911bbe2e6218ec76523a909be94486af263a16744cb404f97460034027896d05f606ac18e992f1a722fa2027c00d08b6131c2b4871f0ece065c4b683b329de0eec5e2870b1526220443f868d04762614426976526822fc4b608be8801b1c7c0cb8bd319620f543b292bf04de2e4c50b8b45187e2dfc341845922760bf40068c65009e2bdc2f18aac84df0f545ac8b251a4a23a4137878111ea23cc476884d10aa471c1cf898b16ee2b0c89d84590d5602bc5c184931412103420885f707590e7e34184c50e3e1d9c17e800d2ad25d944a0878514d62bfc89d868d21822042137c9e516d62b8489d8c150019065e296899104de4c844c787630e021c0c0008197100e192c1cf972d318615dc2d086e111b6107420d8bfd29de15cc4b683d888375cb446d822701be3ffc3a883592d5a0d5c288814b029e054c20d8027037a06fc5828bd28c9714b4137898f0e02))) (q (ReplayFast.packedGroup 6 0xecc8f882e316aa349c3b98ae7112e0b9435881332a1a53a4c47906b03ca0d442bb97d71f6a0a9c5af42e387aa1f7c17192d68b2715c49b588f511da23dc42a918f0f4e502a1d6d1f1075a08dc1d989d317fa39842c98fb509964b2c2bb95a50cc6554c835459385c64b5c5fa8bb309de634c481885517421416124840d230a3bfa1d6c0ab16ca4bfc1d9955505fa274c56d8bb308f615dc7da98d30e7e240c528814b075a53a4282447ba0d6007423d42e38ee653a41f582e325464dec99197db02f204f494b4481a3e20ecc240823705ca225ca7492d489030ecc24094e927261416a5a817889031ff405595550aee12047da98d30e7e0eb44814481876e4f6c55f43ad96ca2e8456d8459015e0eb223dc0b913fd04ce11c88970d6253a40994473a67205da1d6ceb90f2e32fc23998aa82671a34172988f03660a12055c505063a2c940558b33026656747164133963e14145908b3123e20ecc3418459093215c40998b2f285223d4426885508fa025c44b942b157504ce590849908b202ac5998505063a2c944ad913b30762ca49d98b2281572c84282831d164a1dcc59891f107661e3435380ab1c5a0eb455d8ae7112e475422b80970d0612642b8847d109221348c788f50f1e1b949b540ab9642141418e8b2516621d9c58e91f107660f6c8ea86830b26369424a84590d4e1ae43b9895912b6213442a8481015a122c2478abb081a02ac57382e5112e1ac468d84632a1a025cc47847b0366493c1ab836307f2291c2d0859d0265164e5908b3123e214148ea84590d062c741ed8593165e15cc78744819016116458e83db0f1a0a3c11980af315a62ac1f39783054a2ca465f8b2b059e12022c9c3db0d1a56c47fe8b2b157616c452c92748a0b2c74598850531fe2c841ed927b11fe1e94c258b1e8a1329a43af45058a122c8c2828e2d165a2cc418e8b250afa47542538571096e459a284c5051c5a2cb459888ef1641141618e8b250af25ba4c2093ed16422c8c21489bd16550e7e6299252863b2c84598839f063a2cc21cfc39f163d13fe13f951f0eb511c64488b28883f22044818d910a8d0fbe23890aa877b04bc1c4c0cb25d90cfe7bc8ba2864300049d08e732dca0f0c52e8775183a0df41e193810eea32f407b946314ba000418693a1219a19741238cbb0bae0da41f7861d1afd0ad6b968c6084bb3f7481f4243a07e302c80042059de601020fdc1772c7a05ea0efc2b518e507665e38b5b30a22f7a0d6cf370d16188498e85d5269209e41c0853a822f00043b88cb125120df418292f928ca18ac51189df06d2356429d409fa56a07fc8c286b503f6090c20f90f9218e046ca4e40778a120db201ec5ad0b56277cb274037807a01dc01b8eaf008e3964714839d130500f601e8ea900b2478401b8eaf02da38f476d8edd0b3e027a03bc389006e3abc01e8ea9008e016c02c805d00be335403b816702c638f476d81bb1c52477c2a98a69197a0e1c3ab809f89be3b5a03bc04b1d9a39b40238e551b363b740a68921134e167cac58ed709e6267a01bc0491d32011c72a801900be00dc740807702d638f404f8117035a0ee48d88e8d122e07644da8407246226520d6c0371d0201dc0b58e3d008e395404f8317020e1f4441b805b00b2017402f81ad077904a699a8040822f027cc6f89d2813f00dc740807702d638f40248e99008e395400b805d013e46c474681db2d8e274c4ca85731db5027e01b8e8100ee05ac71e803d1d52005c1258fbd1d1a0c9c4ad407780ee61946e680371d0201dc76d81171d9211dc0af8e6d1f5a00f475480491d320c5c19f809f1d1901de6e6804b1d9a012474c80471caa005c71e81291d1a01dc10281df1dbe17842f989ba840b006402f84071c7a011c72a8317020e1f3c43080491d3204a4746803d1d520cbc09080371d020ecc0258ecd00ba0d142dd94530ba23b7c10585e10866497c3068041038f1ae4c94412984ba46c201bc0370b2601dc08bc01900be101201bc0491d32011c72a805b00b2017402f81171c7a00dc9da80cb008204a474691b1035b092c71a41298026401a01bc317008e395408b8e3d020e1f3c3e5802d024606741d9804b1d9a012474c8017068a48d476f81291d1a06b43d78207008200dc03bc0771d9100de2e88036835b012c7668019085a178a094c317008e395408b8e3d020e1f3c3fa802d0246012c76680491d32016c02e8345040a06b4a5d81c7137e1ecc6e685bb1da610b4b4c8ec8822f0c5c0238e55024600f4754804b1d9a012474c801900be0cfc7468129022e373412e864b0bc9045e023819d022d04a60ce8047276a045e0b28e58807b011c72a803d0642045c0948e3c822f011c72a811702d60594740817f1cd9045e6e6802b00963b3400c805f022e141427f864b885a101476444ff864201240238e990412395409283452c0d045e6e68321007a01240238e9904123954092805b068a057c73680ed1dba045c3ee87d5104a47dc02088b90b42167c7698ed7087654da190c01700ba0c5c1908e8d03b613fc13e8eaf0646164a27fc05d062e005c1908e8d03b600f402480471d32082472a812500963b341a28dcd005613fc71e8c6706461f6c75782710082031c92f90f1085a3b7c0ef8ec889ff0c5cc324321808e0c941908e3d1d5e05b4139c1671cb100f60238e550096) (q (ReplayFast.packedGroup 6 0x31c48f9805b0092630c45c899b03df011402593c3006e011ca0e8185090a3f0a024c05d00be31c48f987710ece011401b804b0092004c00c804708ce07bc5128a011726285c50f871508b21a0c2b5881f11ea23b4bc1927d045a152c5c5818b147907be022803703de276c05788e9127507be009801908ce011401b81ef140a02bc474894083df1abc638877126ca4d8c9ab8a11149e1b9c38e88810d46280c6548a48802f09a400b899b00771a2cb6893b900be0064203801500b6043c0228037009600ec24289dd227a138c8ad403b863e006402f84071eee451c847804b22aa011401b804900ba017c31a916f0bc20ba200bc269008a00dc1ea805d00be266c93d890311fe22ac13b85d1056a005c525831f0c6a178c52b40178f4a26141ea805d00be005c01d831f0c6900ee3d286a70ed2011401b804b009250542f889b7148216bc705867d0fde0ecc01d91552162121c8cc829d12925bdc1ef84f08077011401b804b009200ec02380c3090a120c7e190af2332049414e81ee802f1c544558769008a00dc025804900ba017c2ef86350bc6175c2f091550906094400b901c84a3011401b8ffd015e251a00bc04b0092005c02e8d4703ba2a24bc1825112fd178624285e12161175e2eb94be8bc717ec43b85d7890a45ba2eac4071c6a1f8a2e8c3d524f6240444e86a71396012c02487370ba21c5477485f70be2490a2e8c04b0092292c38b93a50bee17c452b427793a653c44dd826904ee272a15ac269139509de34483d524f6240444e871504ee0ad43538ee90bee174215ac36f07aa1cf43448045006e17442fb91f5297e1d2424285171b3e0ad20f4d5ff29da07a22e8c0590096012402e86e11ade3fb415582ee84ef3ff449b8045015e00da134c3d5009601240228c4304d238348ae90b30ba2283c2f08903147626143108a0b2566276a134c93304ee647c509819704ee012c621991f144e27e452b83d50ba2240c45581ab0f1a006402f918b0bee1b842ea8fed04d210143f145d58f1a162213bc78d1266065c2c481970096310c1ea85d111fe1e9400c805f080a22dc13b93fd22b6286c9788a4084ef006402f84050096310c1ea85d1120221c448188ab03561e3402485d50bee1b847f682690fc62e4c4f789db1d061374664426980b2004c0548277198a09a447e82b68bab15cc5c989ef2316276a2e8d2a724f6283a282c30d25c113c67c0892889030bf42d943ad890e5c2a15ac04b0092004c00c8047133e255c1b4870f05690e7e1ed927a863f012c02486ad0be90c2e34e98bc855305e4c44817c854f0bc4a188040854b5d44a0c413380020c2c38840ab8d3e62ea053c7272f99023e2bc98fb0ab501fe0559841011e01fc59882fd174204cc5fa80a71c5a349c0558f250af25ba43b68fb5001e2ecc152839f17f10a9622c849b001e008438d873b063e2fbc2f3840d08420924038844310a604746cb916309e23f1a099c0a71c5a5674055c07f1a4e029c71691f107660eb4aaa83d507ce08dc0558bf50d62225c17294e9176604cc163906b03ca07fc2bb8bef054e3ed2055c07f2aaa1a6c0538e2d075a0f9c1ea8d2723e22ecc5d0849b01563ed4396890310aa1412055cb3107aa1dcc265857720d62a8cb7a81cf17ce55245fc8c2129a214b48c9921f06b23c7c1ff83231e79029e03f858b014e2fd47cf84b701560a942be800f1f6a539428c9160854b162c05384b700fe2fd47cf8ba104f715b48b3419f8d521cb2053c0a700fe12045d040a78ba247c4346858b0766067c358889705ca029cc1886da833f17442c5807f13a6023cb07955917422ecc59882fd13a2273435c876d15b64d7c11983d705c61aac057942b154a216442a8be70f52240c15282a9040e09ec2ea913b17f260dc2c5960f23e2092c7da96f10a3e39ec6e3819f25a210acae645d595b61aacaaa83e70e5a49d46a88d031f6a2fbc28598788903023c03f8b3105fa47c41d984811765174603f91f1011e2e845d980ab1ffa2b6c119942b07ae21643d4942f181112064e98773029605441718adb15ce04cc4fb42e3a8560f5c4288829250d02ae055807f2aaa2ecc24085171cc249ec48287a70ada4692055c07f17660b8c055916485c7126424040ab80fe55547308bb30d4e47c412580ab05c6449493d91270b3227344e88ba117ea240c1f381a1033e19e446988b5051e1b2421f865e85c702ac03f9555176647c42408e6109320b8c891448180fe2e82171cffd07cd02ae2c594e4811f2d9403fd1d50d060b8ca7780ab076e01fc5b086af23e21a343b38b552b3a38b424c857109021abc8f8868d0766023c44b82e529d20a1489b984506a1023e5aa8773157e023c0578ecf1db2583c2be800503f6556474f448196aa116469391f1045a19bc11b82391bf62afc79293930d5638b4a1580af10a2332c8cc407fa3aa02ac1db8b550cee02ac39083b723e20ecc2408e2d00fe4dac47a884d116a46fc4ea976d2506025c1fc82cf11be0a442fb86b920e642d468c448185c653bc05583b71a4e3c942bc801d090101fe03f8e2c891f1a7422c849b091d12069ba8abf01724a4a171d1d5322a02ac1db872116aa47542c98e2d05c62d842408249081a49446fc8fb518422d8a240d1d510a21e94c25447b8d4e02bc6b142e396aa1e3469382e3157e0f9c240847a85c7) (ReplayFast.packedGroup 6 0x19c2c645bd9bc637340c28dee89d7134c01344e587b62e3219ec3d708ba053419e86f50dce1bbc37b975888c319d4510404d87b6013222fc2e5046e5c820e0c76b19b906be8148889118e26ba096c5691a1901f63f881af098e2e8c22d85672d8e01f411d83c7038204b47ce814b1acd04b61ff8881025a2134b9789d50d1a32420e0c7f100fa5b1c5d18567098e06bc18693a302963e740968c6280fb01f45b3412d87fe1c94440887f1106261443388f7295613ac19387808013117c230800880fb1fc433f81af0e4a15144aa85bd12a223b403e96c7187a5f4c1db877e80fb25444768865109219fc4aa85bf035e07042de802f05fa1fc4125872508b6255c2638567294a30d409684e508f20324193843f12b21ebc9798d2b013201f4bb54959ad8e298a4aac9510fe206bc44c94ab12a9255e2b583b70f0125564aa96c71879255617e83b7239d25465d1894da4fa5fe23f8cba3035e2a4c35dc1c3325d19fe4898ba2835f06bc59f412d898e159c1ff8c35025a13920d7c67f0ace0ffc22d897912fa16bc4658913271a64bc440887f110617dc108843f109a219c47b8479294a30d424a80c9025a1ebc3f881af133a1aec34b8b4d038a43a45a841c58d161b620d7c1af198607124a4c1f30379251eb7a81f926960b1a4a2cbb5174e63e45d449418d36116c2b38825083d24ee1ea92328e6746441ed8732926f129c307493381be5c742d64931b0b22acc0bb47ed8fda01c43ee41df8d16077c41b86de925f25d45ac492d8ad25512494c4a7143924861ed8b62923b2d3c5b38bb517e22ccc5fd8bc50eda0bf428d886f898a16c43a0886e922f0f9c3fe903e92130d5c8f148fdae9605e246dd5a1172123061ed919e90ef60a45ce4863861a28d41b481b3053921860008cba90b30de40e991e290a7181c5d1485181ea043a41ed8d10b5920ee2bd8dd2906f035c55c46ad925a6462014c6ad096600a226ccc430c2e000426c875d0a024c4c8e6838511c920962b1845b094e4e5a411c6650cba035c4fa4811a31e5e5a405c0f52fbd04ce1e494ac8027004c099432180260c8204fc013013d046600981188747004c1d14807802633ea3fac01314a9089600982248fdf004c498400b8026002a3f6c01320ad03a600980e88a67004c29947e980264152311c0130c45169e00985a68fbb004c74d47d9802639323ebc01312a91f560098a3285cf004c173439980260e623e8c0132a29165e00985968d7f004c35f4415802610523e6c013280d1f2e00993008f53004cbba4797802634fa3c8c013139d018e009806280c3004c030478580265f523a4c013147d1c9e009913e8e3b004c811471780263c92329c0130ca51c2e0098c608dfb004c89d46e5802661f20acc01302b11b1600990c68d3f004c862467d802642a2325c013118118360098e7286e7004c1b945f18026421a2f3c01320ed1796009906e8bc7004c83545e1802641a22ebc01320a50a36009828c8bab004c82345d18026291a2a5c013205d144e00990208a0b004c67244f180264042243c01324d9120e0098fb6863f004c79d42e980263ce215ac0131e4d0a760098f0a84ef004c760426980263a72128c0131d2907be0098e928107004c46d407580263a2202fc0131bfd016e0098df4804f004c0134059802601d2025cf5f208901267289246808f56546de40458d5e19c201dcf592d71006633a89e8802f1c7c2b78f1a8027005c0228047002600ec00c899f03de011400b803b0026012c02385130b460b7200cc03b0026005c022804703de011c009804505ba00ec00b85a30096011c8ba898722b9004e009803a802b055c2c440138026274c02485731329004e0a58013002e00642d098df2d8e4ee400a895b122e26d44c183b50b5e1a044cd82fd0d4e4d6c22c89948033005c00c805900be16a40b198bf0975005602d8059002a0f24c6f96c71cdd01268bd801700b60164b2c8045008e266200cc05900920064041409b82ca31f2009c03b13ae026cace8251002a004c3b2815c84a3005c0228047251207be2d08e588137005c02c805f0975006602d805f0b3a0062024c05900be647c25d403b802e016402f84b8806f049404d4017802e01244e189d7126600dc4e989950096011412889a71336383401d849b0aee45544cf81ef09e6167c8b24251a4d2266a01bc045006e012cc6f96c72772256c7bb8917136a070c846908f090a266a02ecfdb120501264cd805d009209da02ec04b008a3832024c3e10a09005e00b899a8077011401b804b008e012200bc01700960114023803700760644024d9231f8500ee893848522410066752853e802f266c00b804904d2011401b804b1c1a006401d80af04ee49cc4a64019809601147068017009209a4357805b0032302434686d90bee09446388197323e15e45184019802e012413486af132e0f5400c89f913d6247434596d1192a1ca44b084c11311006602d805900be017471a8019080e1f8a134ca65142a647c01d4049802e011401b805b00b2006402e805f009209a450a80af12a21ac47fe89970baa27f2134c269133509de022803700b60164025804700ba017c0f781a90af2477c68484851f86062c8044269808a00dc05788e9126d012600b89d70092017402f8c7123e6266c02d804b008a38342bc8251917207ba024c05d00be)))) (q (q (ReplayFast.packedGroup 6 0x3abc0f58ff901f6062c7d3402b819607ac7fc8495005e031488d859f02d6477470491090fc601ec06484352c8e2e4c97980c50b3e05ac704802b027a03ec7d3803f02261ebc10188b9104e016402084531f7d032e066911508763824064911908ea07ac7fc964301f63e9c01f802b024e1ef43308ff9018a03ec7d3818b1d5e03ec7d38ff9296a032c0c69106819759b415f8131008100be0c19109005e445426e9118805f00bc295806d2f720312017c0c502be3fe40c19109006213bc07d8fa7007e35dc88c816b1c1211dc88d859f091a032c10690e5005e590c09290810f7a198442482130081060e06281830412083e2cf911a841335dc06281832232057c4a98397223605ac27d975700460fb4b8f855d0002333c65b879105061e8c55841838306446a0f5c15f0189060e062815f1ff20334704802b01f63e9c88a8127007e062c0c68eaf220e07ac10485a103064444a5a966d0f7a032415f804102621982104c529018907ae215843b0fe244420c1c07b0b424444b229118819b05ac06240cb886e10b488a85012219031607d8fa7206a0824065911501f63e9c81a8123007e03cc88c858f02ca382401580c5030e0dc488396a32d2a4444020843b08ea0ef4872953321021e8c9e940cba06a03ec7d38209019a442488d80cb0b3a44440b288a50552060c22581410a7e000407d8fa71aee32dc667922d2102443421789568307446c07980fb0aee28dcc928370819b40d407d8fa70532446c065859d222244642378435006240d405f858b01f63e9c091803f1aee38240bc82a901e600040c38371220e5a5402083bd21ca0cc401e9533223a1e8c10a8cee819707ac9238141223603ec7d39035024600fc6bb911901964444066820f0e0213ec29d91dd085611142299109221a44743ae803107d211bc0c1908104224ef4be5420f83d6491c6bb820f05624392107c0cb222244640f59247028203ec7d39035024600fc6bb820f0a76477422284532212443488e8cb7006211bc10b800112aa0aa2107d0350196444406681eb248e050488d80fb1f4e048c01f8d770a0214c40bf910d1ff210bc0b28e09055200ac00092ed196e256485d40cb83d6491c1688141223603ec7d39035024635dc227853b09f60ac4872820f02820c5c0008ccf00c2010483880cb06ed07ae0a0911b206a35dc88c85912222113c29d854309f607ac158ca4d068107ae0a0903522321644888844f0a860ac4704817905525a8c000806103d50ac607d8fa7206a0a660b28208841f5c7c079820982fe3fe20c1ca4d2a6504dea32921e81f703ec88d4131840e429a07dc0fb026243940c18ff9026e167c28196cb2c123cc40959655221a010cb0c911104120a64bc08e08841343941048213042e083c01b90a72176447484082b122110a6619990a32211096ebed963a826f445407d81372c0235dc1cd80ec82630d6488381311d5e060c0c78ff8830703ecb0d815f056503b60768f30826303ecb3d8d77026e5804a74963b02f6006c1a040fba06a03ec098825b222904c61d2961b02ed03ee07d910d053204c49e8962f303904c607d910d088a0a64a7f960881f740d46bb8043026204ecb0d8ff9074a3cc401682df21ca06040c196092c023abc8838021003603ec3888aed00820ef42928433235228a488e42df8262586c7fc82df20690e9614c962e82630a64b179115086240d40218299017e04c41958ff905bf060c1ac910682633cc40169035222a04c4c0e87eb006f4394107803721010a6614c850305673cc488a80ed89be446205fc0c5017e03b470442998a0e35dc1cd425b8b1e44620f5ceaf068a40d487280411aea35dc6b8809703020dc488d8ff901f2582488a82b3214e203c12587a303d64434b34850b00de096c038842084b700941f98cbd03b507ae407825b049e0a640158213025e032c218895109da0b7c7f7921d0a3e07acc67848907590ace81a818906c6441a157c2af11c235fc01089092e3d03b6a748eae806f43946bb82090426085c85390bb05664472017c125007e083c01781bf0b3e057c0b58ff91c1203b410680370f5e429c979821b0749083606480bd22225a3c75740f18896133c078820c899f133c2ce9111087a10bc88e910d0a02593a267c1470a76150c2808759221a10cc88e420d9f4e255c27781471e6200bc22584e70b9640d4267895b0406083402c90bb01b605f24adcfa7024242922e5d119024200fc0a381bf0b3e020c2a1804102c20e5c1068e0905061e8c0638cef0ae615b455a44e7a23213ec0a3844b02ee167c2a18397080a0fb42ae82b881e306fc2258d772c36140c2e5817701e2487c27391e292af00bc22585cb206a133c6bb803f12ae050429f874302fe3fe407984e7021e439418b820f2431256671f837092af112c2e59035099e35dc4ab9499030e362c88349579e6206fc87291a92a1246ba267c0cd017e44442678eae8b97167c8e142ad8d620ab436d44a18b961282158c957138e08846bb80f101e603dcb2982b1055e370a4abc79107f260724aac0cd085e42f4a7484851d5d254602184310779212611081ee9027113c2d191c28fe31684b47421b843607ba373ce311e0d19fe5ef83dd07b62b44a538b5a8ceb1a6c34e8bb485c30b84409983286230c44388463f8cf218fcc2542f38bf20bca2dfc2a1072e) (q (ReplayFast.packedGroup 6 0x6f2084c5370a6a0b9c922819708e6168c08440c38aba4a5c38080c28213167c3c88fed0ab5030e2cb81748183001c29b853505ce491400385370a6a0e640cb80c12c5e526cb19801b2e6e05d42cf812a8183001c29b85350182647c1cc83d30186002c084839d025607be0c697e50a6e06ac0cb859f0b12392c2718e2719264a5c3a98fec83730e7472c4109832e04ac2cf858902ae340a061c2212511030600385370a6a0b9c0d5819700020304ace86af068232ec62192f9060a32f41be80390da60da40dc93290ce103061e1853707ce2d22006c4e30dcd001ec8f80c106fe0e042f085ad28ca06343a1858b0d72244438e8ebf0dc23fb4108835906ae530c1e2800d077a1574b36816102c6055c03f80c3303a592c7b381091e5e3cac7178f291e2a1214003400d81820e04488871d0422530c1bf85e11fda1b84c8f85ad28ca06340d581ef02c65ab41e9800d0d1a334a0f7c1ef032e0a543b28588852b647c060837f07021784488871d0422530c3708fed28ca06340d5800d19a600ac34691f0801b065c3c688e9001a0e92108c1ef032e32c42c480c106fe0e042f089110e3a258c3ee87030b5a647c0f787511fda3afca32818d032e162c35c83bd2cee157403f836d2cf605840b183511f826074b2580c302123cbc7958ee71c5e3ca47868dd11e5a1214108834c8213137c7d18eab20f6442c889910f0242084425740c38186137c6fe8dd081873aac061910e818307bca32991f0356065c3a1858b0d721d8c2ed8f6d0c5a080c2d693830bc2047c0848cb106ce58bc2c48f1f0f9601fcc0e83d30496346c9af87fd1e2e0b841ba80c11ce90426c8f8fe50ec618b410185ad0bc24e0c36886cb096a18aca9285db28ca647c0d5959d043e0a541cd810906d20ab415dc3e70563055c72c42ad83f20aec66b846508c6009a14ac149052a330447d8f18852b17c432b427d89be635a0f7c5a50b5212d4259826903dd09967d48eb1030a40da110d91f0af23f920f7c1ef0ec5080e3b1862b03df18b43e6418d831a4c720eac051044622dc0d59639132e038c2598faf14721f6413287fa831b075402886210a6e14d42ce99330732088497c818c83ab22dc028862103d6100c0f782030b5601d40eb81d500160aa2101c0510b462124c9941ef8b521d8c11187cc83d75d5c20284490b4904ae00585350a6e065c2c585ab02de07ac17383990f22037c0f798170bae08840b682031b1a01446e794b5084e5f9474b86291b32106c095827d09c6387c8b38e8b052a0fba13ece13228644e44228ec683d716ac29b86e1034e1c72005c5350a6e065c25a85e10b3a1c7400581eb0a6e1c74987988d0a6a155c3878f59044637740de85e283d7065c2ce881303d6584c16041eb832e14d42ce84b5102606ac15681750a2207ac7ca82dc83d716740cb85370a6a178425a871d0016204c0f58495323e145c0d5851105ba58cc1588d3900363f9478297e52d2e09f48bc442d8fb21d5c64942ad83560cd4c8f859d0a6e12d438e81970a6a1784005988d1026125428b82dd1ed24d7c05a8c430d620ab400f801b2c723dcc08783431fca45e4782400b9026647c0d5839900161b543678cd1198207ac2168175066a0b72216c1672c26466c54f83d2809f1ac4ae2804f0e3910ae29b8535073230242ce9288882b4ac4964945a87db08c41dc814d23b634741ca88830dd623dc61b43e98e2a240447f889d0f4a50a46a243bd8b5a3fb40af855c875b0e1c94e82230509029e17e80a682530bc409443a5a63e0e9460d8c6b189a2c0c5c38c7918ea116405784110d5608cc24992c309590e9698a86af17ce0e942fb86d90ce62e84465888111062d9422d8adb0466325c3528c56874b244c5c98c33115a301a1bbd62f293605ca1b8c6af24c21b64346948f06ab0f4c8f8802a8683065c23684fe866717d452f85ee866330242c442df803e58ea168d5732ff61b82159c00114d23df2158c61703ee01d43704299a356452c2169156847b15b4c6c420fa40208f43628368841b13441fb420988b21db4119942b0d564a42103c84d112107ae381875c831b076c9a58025080a22da0c1c0010fd904c63228bbe824f0f6c6a141258eea1a4a083c66d104503ee38c8b4a81e315cc23f40ed8eda2342073c0010829034e3b586e881a33d3c19190fe819f176c38187910eb903363c8854b0b49032e875912d0e8e44d2062d0ff205a45ca05fc14131d502ee13c875e805f081cafc402b805e445401580ec805f00dc05d9035017e162c07d8fa700563cc4090802d007e0dc40bf81871ff2441c88d802f2d2a44440209119018a032c97686610f66439442f87cf09c6051c0839109062e112c0788c252102447411185b7282e11d470440cb817640d407d8fa702fe3fe40179111223610bc21a910d06aa4422062c2070426429c1ab90e48177083c01bc0fb005600dc1b880bb01a205f205dc0fb1f4e40d41b8817f26f23fe201bd11b006e02ecbf8403780563cc488c84e32212112c8e184ef028a150c062911101f63e9c0738121005a5954886842f18ce294c3ed803701f63e9c0158f31024200b401f80830eb2010488e80cf087a39da062c0c5005655f40bb40c5aafa00beb5180fb06e100ae062802b2222038409e9659223500ae06280fb1f4e07ac7fc802b01a6062c757402b8056) (ReplayFast.packedGroup 6 0xcf215ac2fd205208c41da887484c7200c4c285af04620ed48d3947f2632098c35e846b314d0abe6438860853b33cc48192a684330ed46b898a6836706cc10c8d7f306a0772123d1b70abd08963b883e5230a07fca87970906d62df4bb889e12cd104ae56e927b15950426343919c807b00f4084812a827301cc03592df00c701643c28d06807b018c4938109060e018437080010eea04e41a58147007a5ada09cc1412d6e050429f89df0b5504d65ea8b97325e2f1a084c06328ca01846b59213060e0ebc370862b32661dd43ac8a5b021a08941af8e7880c70c1c1de813500c6042409c810d02ca0ddc123862b0c42089473c4247a5f2042209cc50500020c1c3ba946509fa310c157837d1b1104260958061060e00043ba81090272277c6f392468273042429c812a821304e40a9830702561dd400080610b56277c031813901e60a74012810909e21352084c12b060e1dd400080610b56277c09c83bd048e484c3da8108853b0c1c1de824724261dd400089df01e6009c15a8463053a1ed42c442b5860e0ef43ba800113be02fc0a094b711ca0834c058588848f0c1c3ba800113be52dc7ff4139860e0ef409ac3af1ffe036c0bc412b80c203de2d680f680c70c1c1a78063075e09044f3817281ef16349234063860e0d3c0a9900702f9018609a80f700c601843ba812b048e06944308138848f0384aac91e1070504e603180f700c204d409585d52b5a0c1c25987cd08360eac1d78fe5057a29da09ac06301ee04262ea8588820f4c9c06b8b6d016d03de3ba8001060e1c4407b84f1251103de07b865d2d2103de03180010eea03dc08381391975041e07b800124921dd418387110d5e018c08382b91f1604243cf88371b89042603180010eea0c1c3888581020f1abc9448cb12652168466d8045190a091c1f540f78eea000418387112fda1abc924806314b603dcb1784d507ea007c0228c85020e5a5c7f28109026a4a242d0898c826b583caac817882130e9c0af89ac80c70c1c0008063056a5a42031c307026a0ebc084806300c200043ba8cbd0c7a109c1ec81c905d10f662f0955907b2491a213c775197a0c1c1d79213121206f4174c15305d1106e0af8b7904460d2a084c109026b0004306410980d201c418380010eea484c1d79673026a04241bd890914b6218c6bf8165147231f4c1a920282130c1c0388069021204d69098359026a296a031c063070b0e141c1c10d14b5018e031862d00c20e0c3b1406380c20c1c000877500c60ad424181990e2213343ba81530eb6119c66b406380c64a242f080612ab21f5a031c5e1060e00043ba858109e21c42030c0612702018a19ac9df0b01018e18380610696051c1a782230e4d01860a080610e4e0c1c0a08063066a4c3c1f7c22b1a0d0cd618383af0eea484c1af809b00d6113c084c37b06d1026e10e82190691018e1de879680c305040008061060e018c9d1823b0135018e3ba8307066a000407a871100c605041f793a102a6057c0ab8109099a1b9473c4109889e0fd429d8cd702121d721f7c3070002091c1d382b510260faeb4b817880c705042278001242656fc12388070a7612d4031871d261d0ef611388f086f70de41bd8058874b252c3d4941887371c7437042438b72090a1ccc85b0955085e2638561077e23744328719060634c496c80d309d2085c17e83012a710dd639e86e283ab1a24358862103aa58e400686d886e3131447584110a3249c21b3c8f312024fa21a6c00b0ec50d062d087630c261b8470d8bf2864f376c1928df686470c3cb7642dd815e2b62161c8af16310b0658d80af18c50ab63d68bfa85471ad495242958caa3c0a145c3dd17ed09f6a7482c284cb08dc144865907d5088683e9075064e438210dc4d722f627cc8a84125824a323cb638202824b0584bce8124842316ac42081ba824b0494101cfe522f507be7f28dc483073d3419190fc825716a43eb40e79fa6417c4cc81872d2a44c2067c305069d030e4e282a8808b1dc402240c184fa608203ac07d1859013e101800b809e050c0d3871d00ea060c1bf85e11fda1b84c8f81970b4a1624005815702c601fc0154075809e050c0d3871d2512060c2d08370809f16b425a84b304d100ee346828a801b12cc9c182e70a6e1d8a005c55d1d7e14d406780c2800f001c29a80c10016168c3e6862d0dc1002e0608007001a002c370862d0c2e1d4c2d58d6b111e0634bf2991f0356065c7f2951f00761574388816902ae039ca7e972107a500eec8f8fe52b3a001c060800d00161b843a98197035635cc31686172c9e16ac4478553009e0a8c1f385f1078600ea027d91f1fca001c006800b0b56154c38780c10dc21d4c0cb81ab1ae6593c4478537009e00ec5a486ff1cb100eeace85ab0a6e4a5cbb481ee801b03040c680072fca14dcc8f81ab032e003402781091fca00ec3a986170c5a547c6b98075111e16ac106812b0aa605dc73c8c928257157438881550d8900ee370988d007500360038537323e065c7f2959d0baa00341f3817906ee372a084c53503561d6437084b5085a3c62006d5ef031a001cbf281972b3a17541f387fd08e6584c0b2800d04c9030606080070a6e14d41738399031a647c0cb8fe52b3a17541f381092c260554b9b80cf1cf20aa2067c5350b3e168c42487910436020c06785e312c6))) (q (ReplayFast.packedGroup 6 0xac23987e32c96102cab98f670bda01ccaf481933252440484b8255008111ce0fb81a706ba5b1c19393b902d602a400f840904c610ee2cf80c083ef02241ae96c7064e01d49dc85ad0b565f943f194d308e6195421d81f7296e2bec2818501059a17b40c9443b86ba5b1c19393b90b5a5f943f194d30876012a239c35d2d8e0c9c9dc85ad2fca1f8ca69804b0f1210ee0b48567016502261ae96c7064e01d49dc868b317e12bc3f1816929a605bc2d685ab011252bc2818aa686bb0d04025835d0d1662fcc0483b324422d4a1aed6c7068201d4c6f93b9173e2c7c53f8b99056a2e72131d17b22da11bc8a841f7ad8e07dc78c40898ede1a2c131973701b6022435882ee8683637c02593b900f90c9e1a083272d8e0f24bf998bf054d0d060258545064e125403a93b907926044c5f83d506821cdc2398cfd2a922e621a0cbf319fa2e7a193d6c731be012c9dc807d092a012c9dc832716ba2d4c3898b54864f0d0419398df00964ee45d58b910d762c821a0ca81064f012c9dc8327151212543898a7e864f0c9c1a098df27722ca21a0c07531be0c9c597873704621a9c025845d0ed616bc34088c9120603ba193c04b00ea4ee41ed83b50d4e55a419392bd0d02241c920873717c90c9e353843a81830304c108f61229501d69dc804b31be0c9c03a8b1f17325b1c69e881714fe2d4c29683db12dd0c9e9dc804b31be0c9c59496c7072e34f454483b316ba08c417e814d2ed50c9e025872923c901f603e8be884eb0534bff933c84c71a2c53a40d18d623482025c04b04c62f3cb6380d1277209d41ea98df164a2f4c5e48a85056a2f34345980916b20f9c40486b1253109d6c0882632d8e034402593b917a62f3c5ac83db31be2a145e48b2512d620249548bcd0bee4d2c370426380964ee469e991f31be5b1c1084219a322098c41641f782823e3a068c1f72d8e0344c6f804b277208465e98bc9164a2d645428bcd232220b41318b9483ef034424a804b277234f41e491bd07aa438c5e941718d36230c36140d1b17e637c02596c707922e545e98b25174e2d642728a8480974ee4c6f96c700961a2cc1c80d126ee5ba4c31866306ee0334b5181710b5206f4b0981ba837b119433787030a5e17840fb96cf3032046c4a48026819b16ac2d2888f1fda051406640d18aee012cc5f868b0432135cb6398df2772181c06897fb096a16742d081bd0422059c9bc8275064e11dc79f84df22950c9e2de832b0912381c03781e3064d09d60b398208423168434598bf037a637c7ad8175264e487c72c41bd82d253d47ad40d18aee181c345991f2d8e4ee43b780d10b5a5f94a578a75296e0bbc35889c50fc50346c5f868b02c605bc2748f5a8097086402581710aee16840684171a6ee058c8c040d18c0e4ee4b6384d731be05c40b1815f02c20e5c8c0859f0fc600ac20595731ece01ccaf48f113252034423a834082e3181c9dc84cf02de05c43c1865b0aba20843f141718e0213a42ae404b84324ee4b63876f02e2012cac5937702ea181ca7481bd0b5a5f94553963315ca006c394866a837b05c40ba94e92b165b1cb4b98d10036047472c404ba7720864b638171037a15dc303821127720864b638171037a15dc303827529365fecb518f230b3a26642de84770096137c79f433780e601ac25d42118b5a5f9410881f1072d0846bf294b7042109d6038806931a2102c108cf1903e305a43f141bd8b5663442d485e31ff64ee4b6398df0ede09d439499130a5a32ec32d865d0aae1c3c26881bd0b5616a40dd821103e20cda13ac5ab04ea4b2c3378663264e251c1ae417182e24ddc0b3918082e3637c90f93b90aee181c273975b099e4a5c0b884e9264e3962274d7270fc50b261648e4a89cf050441e44d7ad8e637c9dc8b1f14e62ca434385af1ff62c741ed823109ce2cb4c5f83b309ad139ec6f8ffb163a08c42d7868725ce181426bd4e316411346ad995751eb10866c6f93b90b165b1c7fd8ba30432562c5998b6715262fa44a28bc519461db411886810b5e0ffc262889930be149c56e96f30fed133e3c3986b0f1108665d196c731be3fec9dc814b099e0e5cc5f8b6704322fda267c14b17465b1cc6f8ffb0766133c5998b6715260bf4651823110e9133e9dc8be8899b1cdc1da82fd117e2b3a257d82508165aa416844ad85e2447c0204427ab1615dc0ccc427033101de1829395230a07fc03b89aa89570f245b14493aa1e2f2a246cbfb244a2f12244d49b08ff58bc0ba421997f62ccc10c8a9288e721dc5e6446b96c607b45f6446780f6095a022c88f1ad61a2c022443b846211743b495692dfa4af447f85c4886f0f6c0a6873080bb0f7402e819e886b56642d6443387ae10440578eb288631c6c17e864c885b4ee435c842d11d2226a216c60331f25b1c9dc85d326de2a04542833d14f1109e387830f01fe1a7a20dd25b0e590fd60f28c7a80231adca26801087d704c402043d991d22afa1dfcd852791011e33b8046875f2caca7d8b2c8513199432a8e4305110e9e1e582ee834700040d143838606158438c873701a6131c69882fb077e0dbc1a588652f11040e38d87370ed2131cc8d8b130dea1bdc0814377aaea4d2c36d42b5a052204444c421984620bf41da82b5072a315441684590d3a08621b5c0e130610d7e0578b7a85d315ec4b442bd8d02) (q (ReplayFast.packedGroup 6 0x1d0c9ba80892472568479040898d725b1c9ba82f1033a317435c80232776506a03ac031009600cc049807520c21ae43a180232cc65b1cc949421012a12dc7ea9167219e6124044409580464dd4181923921a501d601980750061024e019803100ea00c4019804b2d8e15f43a1831700522e9c2518023150a19ec181859b143a224c5e588b50d666394c814075ab4202540a5814d02662d52025d3b9006601d402540898d7215b49f140758ada2e645c982931721012e0198031001e1d0c826403380621c6c3a183170046012c03a8bcd2d8e3fec1818a8d16c20ed43b682fd01122efc39d84c501262b5c5df8baf10de2fac83c803281270f5c28e85af313102262be921530922e745d7814b05c62b5a03ac0310e8601d404480292d8e475c54283c9172a2d6434388e90f6e2b3c5e585b104122e9a044c0310e86008cc1d8539006260ec357868b062e1dbcb638ffb196262fc9dc83d503be0ecc1bb808914f224e45ae40898d161abcb63831706ee02245d58bbb11d21cec2628ad30a3a02bc66340898b5e24e454188e90e76131428e8a6680eb008c181404b80460c0c025856100621abc3b7879d0f36077c3a1802322e65084436899880975b1c0188743062e008c54685611a2e2d841e4804b121e437cb8c95c1243e21b41108f4880970f2401195eb11524ea4bf983e10fc23b52019c22526e900c60198ffb00620c5c5e9988100f900ceb63803115262d9c1da82fd04624ccc5e9803300622a4c5b383b505fa08c40a5815502a20e54416804b00462d9c17e8a9304620ed41ca882b113a206c4168985060601d49dc8be91012206449e91a70e8a136c6a940758e860f543fe950f03fe1ad42fb874f091a0dbc19190f880972fc42d88bb50d465eec5d14033804600c41818b671526012c1ea87fd00ea15740198ba308ae19bc3318465111a1a1cb8d8bb503fe313c5f840758ffa0f543a18317099626ac0ff891c8097008c1818a932ad220bc3d38033974615b48d28bb4806300c4b6393b90e6e00cc63f83db15122a0462885fb063217dc5458a8d2a1e1fcc53340338e6e29e45ae8b55006617ec18c85f716be2d84a8787f3157d00c63a180311ff60f248eb80288063008c39b871b1a620c0c06985610636040c324863a805300a45e48bcf00962f4c39b8023178e0c0c5608bcd006617dc2fd803117962b3c3f98ba68097012c5ac824b17922f3c3b288e9179a01d40d78ace8097008c014824b178e2f2402588e900ea200440498e7223d01d65e48bcf0bee64e42fd8bcd179637cc6589261194a038cc70404b979e2f4c2668737006200ceaae947e806317dc2fd849280535b1c54240238046012c04493b931be5b1cc7c8031008201d45f988e9095a20fc01498f5291e04c444d873b08622d82014c04b31f201d4b6388e9095a00a424a80230caa60240498a7d155200cc53740938caa602402596c700ea23a4c7c84ad004602249dc8be311362d8415e8bae80eb00c4014804b01124ee4c6f96c731f21dbc34598bf31861abc65884b505a2602403a89c5251216840ef83a304e60302018c0290096637cb6398f90ede038c04b868b0d5e60e465898090e0663844e292890b420e8c01890ed06d100c615580930c8d00a607e8031009602249dc96c70ede1a2cc5f98c30d5e32c40e2822903ee00a43e685ad296e0bbcc7083f11a4107de31a95e1089a16b40f8c16d018103f6018809780965b1c022c8e905e100c6011804b008a4ee4c6f96c731f200c407e8097151a2cb45f18bcd0386304207ec04b008a00c404493b90fc6110415a97e7032645bc8be84751c4900c65ce8023a772637cb638255006206942d082d502da05ac0878023004210240f087e3082e00c416a816d03ee09542d0804b0112637c0b593b9034a043c01184090fc62e4c0d381f1003602d40af96d50f125b1c15086b90b160be453d80730b6a108407e892314da457c4228ede85ab00c40d381f10d724ee4b6382d505f201cc20580c085ab07c4060804b011201049dc81f1006209542d086b908820ad46828c1f0593137c8f642b5889a5a72150c6b9243e23a41788041018204c477991b907f2146c4fd403183e21ae4b6385ad245207c40fb85ad05420374018804081bb01a406e8488854307c402585ad04aa022435c93b931be0a84036806901ba035c57d8e59059a5d6c0c9817d07920efa150c1f10b5a1ae4b63803124520102018c1f1009616b435c808931be634419b84bb070e07c402585ad01121ae49dc858b0892110c22897e7032645dc880915322be418c018895084ab012c9f680890d724ee469a8b7483ef012c0f893b931be15ec17491a10e02487c2868441018107c602580890d724ee4c6f96c7001e5be42bd82f105aa01041d983c923723bcc216883e811320ec0fb800f03ee012cc8986550f36167439493b9236a253c1ea8d3d072e647cc6f96c7011207c4c6f804b27721ca4c8f876f03ee324c8da883b1ae60e5c150817518520b220fbd9130caa012c394894f323e20ec15093b90ede16b4a3694a108a24e9c284835706660fcc2fa408996762dc461384c1154101d62ce804b2d5e4a24c684033829a00ca025c04b03ee1e22025c0892d8e0d0403a98df00964ee41d983c9244212ac58e8a7916ba0ad45b041f78caa07dc044835d2d8e0c9c03a98df2772) (ReplayFast.packedGroup 6 0x2260e284cb035e008c0449246838b0f540e281df07921ff20efd8f10f4107169ba83c900320f3c07e41b5a8f22f1207ec0fd032506be1ea876f0e521e7c1e487fd0332155c3fe83d509861c3c2659703035e2ed41ea8bc517e2064c20886a310e506be1ea83db008a2d545ab8b1d16be1a9c82041998cde198c23284632aa61b1460784d30e21064e0228b3283070bc441f8040826704ec65d4131ad8e0f3c563411782de2632081c2f1040903f61ed8b1c81a71d4c572407d8ee600046438d732aa1019e000846d022d012e714939312550116025801900ce01f402287292d8e008cc8f894f096e0f542df84c1151901f63948023323e03f4c4e4045a772019cb63804500fa2a2453f87ff15010116025801900ce040c02280d30081040e0118ffb323e2d8407ec4b70b7d034eb638b5924e6325488f4045ad8e647c022407d803201f40698b5280fb4ee400c807d01a70f24b6f407d8d762d72033c0232d8e2a1c02580190e52647c1cb93b9129e2f641e4806717aa0f544b78b5a8033012c011807d277203f40698545323e00640998bd9172e08645ea401980fa012c00c93b901a65ba47fd80fd081204c408187890cb6155c26588530ada445c8a683b5211104c6025801901a6647c90a818310a5040ec8f816302d2040c84e862904f2205a081c023096d034e07e93b90046040c0698b970d762f52069c07d0206034c34d80fd27721ccc0c9813116b9064e03e80d302061a6c07e867b2772006418b8193120623fc42688b524c6066422d8563094e4d54c5d847d0dea093c4ce4199862e006403e93b901fa034c081819311fe498cc77419387925b1c946919f0de21bbc1ea95bf03c2064cbf98d0a83271a6c33d876908b6158c2539207083e097c45a899d20fe0934c5d410381a61ae49dc807d2d8e0c5c5ca82110206240c8cf97f31a21040e9dc8bc92d8e572412940d381fa4ee403e804b0052034c4d289a1179a2f2464a877916b209845e540d381fa4ee40698be30d762e7207ed3b900965b1c0818a8501fa5b1c54480232d8e2a1c5178a7e8207008c03e96c7150e4ee4544801900963fecc8f8a79151a0f6c46081030ba6240c426819302964dc43288a7f094e15b49f94193ad8e2a240118a87308629fc25b8fd5126902ae95e8907073e2ea204bc68f012e592c30e407d80965b1c18b819317a601f4c8f80ab17ed064e01196c715263fec5b383b504620bf43b6804b323e2fdc5ef80190326052c1ca882d176a0a6c25b86751746365cb644193a42a2e8c5e28c9f1769060e0118fd5096e09ea099c023207104c60e1992f16a503f6c8f8a8c81a7647c02540c380462ee45db8bbf1282214a04bc6150be6570491f409580462ea47708ba48033008cb6380191526034c5f48bdf176a213c5d140198046025c04a869b2d8e034c2e980c3003229e45ae8725038604c4481919f254e0f543fe80fd013e543c46385f72af504c604a802301a600645ad8b5d2d8e29e42e98985116a51fc8398b5506160b4c55f86b505222d4a00cd6c70046040c8c88a87151223045408903094622d400c80fd0262299c35a829114fd04c62488a7e82074af448388c081fb1a6cb638b5f0e662a2a069c8690095030e01185868157008c5ef8ba317a6232c44088250d2e1a646d18bf0812b0254c4080952d8e0c5c025991f151a2fdc5b0948923224af4483927517d6368c34b8794812b5b1c025991f151a27045fb802917c602ac0618b6129120252061c3c90f161974ac040ab80465b1c025991f151a2f645fb802907aa02ac7fd8bcd24462e72055c3d513822fdc5b08095a3220254404404b80965b1c0148a8f00462f6c18b80ab16c612ac7fd98812fe61d94b488bcf17ca3bcc17881b50386158483640aba772008c014804b2d8e2a3c5ed8be50d0202ac2fb947f101222241ea88c719622fccc678bb081575b1c0148a8f17ca070c3408231076a0bf4011804b13922f6c055947f1012200440e889f114622241ea8213100a231c658883917e63bcc2ee950f095200645f640abad8e00a45478be50096272404a956907aa32c40c9950f07ae2b6204ac1c30d021c9411883b505fa20b441589851006206c8d39319107224f4196843904261772025c029012a4ee45f2802917da2fecb638a8f00960bf41da83db0b662024bd78ad88097008c014804b012e2d8a04ac02900462fec02596c7151e025404bcffb0b0902565b189210c62464203ac5b10d422672025c02900462f6c03a804a811314e472840758ada2e7a025d3b900522e7c02596e917ca10241ff914c80975b1c0148a8f062e2f3c025807501122d8c04a872f17ca070c88b909303c2078cad9953b00de5d6c0c140958052008c5e7804b00ea02245b18bdb2d8e2e7c4658881110622d4482809517f6488c953846b055902560118bdb24fe492456c8ef301562fca044c07500525b1c54783b5222d01d601496c7151e0ecc25582fd0462105422e8bb08097008c014856117b500ce28182ca80531d0c0118029248d00c60cc9632805300c4019804b00ea15f435c80231faa1d0c0448029174e2e5434e856d08b24e5c18199068127008c8eb806722c1022635c80231faa183c46d407580ea067402580330d7200c43a1831700461dbc04484b72d8e59d484e865b0cc6019cb1080c2811300c401996c700ea))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c2a0435d84824fea09fc167027e4a5a1aac453028e01621a1c75510150d061e18c8e8667178c18781cd2a1a0d3c4f6855a83df1dcc2758012803300640f7421b8032086a140c01905010b0600c82c0864f0064aaa407f803201fa18ec01906390c8e00c8e60864300644b3431f80321f2218dc01919310c6600c8704862b00648f842e9803238b204ec01901390b9e00c8efe85c700647f242d580323232165c0191f3d0af600c8af48573006415c42b580323f8a156c01917cd0aae00c89cc85430064548429b80322e82149c01913a10a4600c8ada84f70064624427380322d0a130c01917dd097e00c8b6484ab006462b425380322eca127c01918d9093600c8c6e847f006462d422980322c5a112c01917f9088600c8c3c843300645fa421780322e3a108c0191915081e00c83d2840b00645984203803230e20fdc01914e107de00c8aaa83c3006439a41df96ae14645ad40c7818e4c120ecc30f0bc5017e02f83fd0b4e0ec42318465004f0c5401341c582ee050c0fd41af860a3df4b1792e9242106b61be81ad07963df20d6c1ad068635820d6c37d0796478a0ccc01917b9064e00c8bd0830700645fc40bd8af60064c208202813301e405e87bb013104d66918d01030a3352098c305190e0de404d8f7d2c5e0da2094d35f296a16b207ed6a32cf616b2061c157011d02ee00c893f17f9025e00c8354812b00645e1409388b211ea044c6b105ce22f2022c01929c900a600c8128804723a40334019808a637c04a802331be00640228b24804700a4049872900460f844a740238052024c64a8089035e159c22d8023008a2f7c5998bf72fe60c84253854d15b9024e0448029035e008c07e924707925fcc02280931666638c0c14093808a008c3b283e1012e19f425b8fd5165a024c5974097978224dc5df4089805206bc0118089248e488c01192470f1a01141e497f307ba0ab41c18aba811300a40d78567098e03f464a8089008a1ca43c6830d00320f240cc8b23018604c2044c0fd0032008c5dc80890792518c0e281bf026900a60d780bb035a00a40c98743098e4d5444086872d8e011458e81df04622ca403a80971655064e0118045163a2cbc39b8216805306b4014819283831ce488241ad817600a40d796c7004606b45b39223079e0f541c18b6331c6518ca888b611282480a0d6c0bb005206bc343856708b64ac4440884d116a385c2b3845b31c62fdc2538a2f08f22fa41fc937d0bee35545da4183ad8e008c0818383054d02ee0148023035e159c00c81d8805303f401180291772008c92380892d8e1dbc65e837d2da20f3c0f04029835e03f4b63876f00521ca447481c1035a01140c18cbd06fa5b4405d81e1a44e1a3c73c4183ad8e060a0d6c02331c606b46878045165107064748023038206b40338d0f008a2d1a0e0c8e92d8e0bc41f54029835e1a1c0fb81c1125200a40f08881074107860d781f7038200a43438929130a4e3cc4c402980460c0c01481e0838308142d8868717e62d8c34c823103822ec20fbc1af0ace116c2638547110207dc1028bf317da1acc1488bb0840b638c0228b2e83ef008c0148303271a24dcc4c81e1b1c621ec59041df965e131c9aa887f10ce2204455884d0f1a159c3918a2f07fe64bcbcc8cc3111625cc3bc8412838b1a3c1b941af808a637c58f419989060c7c0a5893a81fb008c07e924701fa008c04483cf172e3b9400c8bc723ca3ada07ec019008a637c59285610a3213bc58f88d5271a220443f8b29109a1a3c39780fd298e2cba07ec0452d8e29cc58f868700322c9422d8561323e2cb4253847907f233da021c043007e13e204ad6c714e502260118045164d006601180fd00322e8c0d78bf70cf219d45da81931faa0664b638ffb32022a4c5b38be90eda08c42b69064803307140cc80890e520064b6383cf012a2a0453f81df1a95025607e81c5012a321c4294095838a64047fd8199003202545aa8b5d03bf49ec1038902812b0714b6886730caa64043b48023035e3f5400c823103be0254353927b12065b2414885af17c502560e281af175e321c04a41df83be2ebc5d68bab0bf2234a0efc2310ed21a9c93d8459120620c4b6485af17c1071601181af1faa0664022801916422c7c596934f08b2467c33c847b1206234c55d88550bee563c20693d72d8e3fec5958a7310622c720d7d91f0111066607e8089004600645ef802317521a9c5cb8459008a2c9cc8f83cd1faa2f64675919f08f6240c5688855116a122cc5c840d0bee64049eb8d5e81fb008c02280fd31be2c9a07ec089008a008cc8f98df096e16fc5964089808a008c044924701fa1a2cc1d96d127722c8c5908b1f32622ca207ec023248e02240228fd5096e637c5978b1f165a024e2b68023060601149b6809316510226022802331be2c9c5908b2f163e3a840c94019835e022407e801881130f544bd83d5196206641e796c70112008c2be81af008a2c8458e8b27164644ac59783d705262aec594868f0e5e394c1d741af87920666c6f819881fb02240118c870b0d006600c80fc833302248eb83d5004601145908b29164e3fec07e857d19620e5c5918b2d05262cba044c08907aa3fec0cc87fd0bc61e2400e81f9047e1954b8d419987aa1e7a044c3d50ede071438083c90112198c0cc87a10ff9022604481630ab5) (q (ReplayFast.packedGroup 6 0x8741e3816f0b460964035807304461b841d985130ce61a4407d988f0ffa0f9c89a8297161103ee13283d505be168c2cf84070fc61b8461580fb1876080c7438c2e84cb0b14a5a425980d601cc12c80828447040c041822300e601ac10e85ef04b31954332816f0a25088e0418145042b0f2c1c34103810600b42d184530f221d641158c25051a0d5419c82892bba18e434882870cda5d22063c0c7005a020c2cf8103044e088cb4d879a820700b405e80bf0106167c0d387cd04a2112caf480cf039a178c1d740c7818e0dfc0168073017a051429f40c7805a020c0d387cd07960944af44083805a020c1118215005a020c1118145085a1f3422582ce810700b42d180c70a5a14ac04181a70f9a0dec11586e104b2004404b979f061a1d44120810284b302f404b979f07be040e01482a7095a606c08140c784b202fc1328353028a0c9c1ef80c7295e0e1a063c0c700590c9e01681a7017e167c04b837b08964172063c34f140e069c063426584ca037c2eb844b005a02fc167c59f20b90996016859f0b460994035822b043a0de437080970eea0c343a8865d0cca09044fa91e718562b5a132c02d04ca249c3e64265805a096405f8145070e033c2cf85a3033a09940368453089605bc06396f50bc600da132c7cd00590966016821b86fe085629a87cc806f30ac10d402da92e051401681a906fa5882016c1452c7a22e401688a90eae09e410a8097006e237c3ce42158c1a560201bc037012e01fc19382650fbe1614899420b973a0a6c4738ba282430254770819880f322e4370402d805a01e401b8279239a478203cd7f100f257aa063c37b06f20e9c1e5844f0896249c0634003a1663b747eb8f5122fe28ec8b6915d04160484001402d80f200b206cc3b91519031e02087e327c501e61be9420805b00b4bf880df008100b61678c25104e0514bf8806d01b257ac3ab835306ae01e43ba949719022144016407987660c5403f88df311e0f9c3b883350f3500b60418827068a01047a8917f1dba06a410a802d01c203641ac916d1c463f5c21e807904b204840634431800e1c741a6859f222d10b61118fb2884319bcc36441f800e45ea0adc15b16d9105e1d985d480171d640054119a61a17ac08c44158c2a410a209c677123e27521fec3e100210fce2f494c511610fb63378021004a5bac2e7866683fb198c33785150a1e14ac99281fd0ff10fae7208e471cb90f4e26f912c879f0f0c01543cdb22253620a9c76502a50f265548ab712322aba17ac06105e90bb617692f486bf20343e942af8ee62974157431d8dc2128436f42f3863a2c92126c3591b8908fec9380b484530f74a538290842f1d0417940e981d21d72108c9b111fe0edc62392b72359079635c810280234aac65881e500224b1c9718211079231a45808c77082202bc3cf8217296a16841a383cc842f085c13f8434842f3b3482888cf27263daa108c1e500220f2462541e58022079497192c70022084410b8af316f60f5c2b49130842f004456b92e3258e004410886ab015e085c2b4835e842f0f5c0a68ebd27264002108c23f049a08a4108821708ba25c49ae854e879b2e145808c4b079a0f5c05793d11d723ad4758846f182d0d7e55f8b5f06be2dec3f28b80879b2e146348b01189610cc63b438b82ea05e40d1810e80234b8c00781290022090c71492e3107a526a008c79d25c60f249638347034e0e2cbb18f8702c60584818802b00220c1418a438b834a069c971800f068e1e7c2d0879d0cca195409487711b863284ad480010042025c1e6802b079e0a1454a8a2923ce1ddc80d838b157d0f3e0008703079d0f36971800f0252370c3b88ca100021c0c0d281a707920d1c3cf85a10f3a05bc1e683cfaa2654847cc929d06c90f36000809725c6199432a92c700820a1c4868a950d82479c9fb40118022237a1e4c5790f3d0bc6474815387c20c34a4983472dbe52340b1815302ae0bc405c8029095a01047fa8565076b417cc96913087573d540cc43478ee2162c93983b503ca02f400783e1061a5b7ca46879d258e524c1d583b302d2059c8e881630d2e35fc2d68dcf092a0d1c71483cd1ae50d1e178834702060d14714804709120cac2fb86090c16047c3f5939083cb4e6c06183cf07c20c34a4691d103ca0f245df43cf8d66523a1e6c48906561cacc9b43b5a4e60f8418683b485eb35ac17a896287932fac5d78c7b179900f61e1803c876b524c01443ab86ba4e4c1d843a3990e28ac2c3431b9da22f6a0f7c7730d622b9c11b82e51ffa118c2329327058e07e40f7413dadca0f0c6df803c82731cac31087608193065c9f540bf817e069c8e640bf82d65fc405f82510a6a04f40b680c90e021c1c38788510fb204e47ac40c9827a03243818709197a2142064d7f10b3e02fc0af85592c5e05b429a85a30746001c0648771001e49342058629063503262cf85a30b160eac8b68e231b72406423a80c91432590c8bf87c3087a439a1d5c0070b3e168c1da83ab07ce1dd46b38a1905e230aa1d5c3ab077f1ff489943b58a6a0ed42eb8e10876b30ac6dc8a1887475fc42cf917a817f05ac0af97f10746023c05f83af801e167c0ce928904350e8e05f97f10b46167c0af962f0fc62e4c5d1829b273e40647eb8b9503161e6476e43a1a3aa0a6a1cbc5d500fd0e0e2b283ec86e7) (ReplayFast.packedGroup 6 0x136406c445f88be0362287cc8501b1065e0cb80d88a173eac06c45078d726342282cd1f01b1034606880d88a031fd406c44fd8d7233a227dcffd01b113e68f980d889ef335c06c44f1a46e0362276cd6b01b113ae63e80d889d33fb406c44e78c46036226dc88f01b1135e96a80d889a361d406c44cf99720362266c92701b11306b8380d889771ae460044b78d7233fa25ac6b91bd512ce48880d8895f64cc06c44ada3f20362255d88d01b1014602880d886531ae419444a9a59a0362250c72701b1124e38e80d88923310c06c448daefa0362241c6b9241d11f6ae280d888f3225c06c44778dfa0362239d8c301b111bec5180d888db609406c446b96da0362224c9f101b11116c2280d8888760d406c4441a096036221ecae701b110e62f080d8886b1d9406c443394720362216d5b101b11066aee80d8882353c406c4407917603621fdd31d01b10f8e45b80d8879332c406c43c18f5603621dfcd8d01b106ae0d580d8875f4b5c06c43ada51203621d4d20d01b10e9e35c8636874b189406c43958c4203621c8c61b01b10e1e30c80d8870b185c06c437f8dae03621bcc6d501b10d9e36980d886ab1b4406c43538d9e03621a3c6cd01b10d1636580d886831ac406c433d8d5e036219cc68d01b10cd634480d8866718b406c43278c56036217bc6b905ed0b9617280d8864b1ae43174313896a0362175c2eb01b10be625980d885e71b7c06c42e18db2036216fc6e101b10b5e7f49154859f58ec3d842c587620ea40b18e50804f0c4c01342a782ae5232143c2532b42060a070c14d050d037607080dc809f013c2d6429780fe0bca044c073011101de0008076851b15546d4428b82ae0d02144c3c30709067e1ee819e845708ac1aa420d88c60832143d1db0726190c3e3410988b61aa43ca88ff24c6151c37a86f10211099649982f884b7259411242339166064a10cc8cd033104be09782e084172254a3940d98432082c12d8b6101b22efc10c823317ee52241088c87165908ce06c8bbf046615f42c58fd5096e45b212dcbaf04ca2b5c10c82330ade1c7c5ce936b12ea23d447688f7179a21548c787a702ae502c12d8bf684cb2ebc11982190e3e1aac0578b9d26a24daa06cc21901b2082e5e689751739036606c82330a3208642b7871f0efa23dc3d385950b163f5206cc233041608645fb85190ade1c7c5ce936b1a5a23cc5f1886730d20fe41788b6100fe506406c420b8466146426282190ade1c7c3c689d90e7e0d9c43884f7030e5114341820a84c70f6c108423384662fdc131873f04ca08649f28bcc84cb0a1c1328157294e2b5a143cb6104662fdc131873f04662fdc1ed82190f2623fc3d2866884cb08cc5fb826307ba067c47f87a50cd20862131c263177d08ce1318bd9043208cc1a38265050e2e1438b8579004a4fb42148b5f16f610448ac857316a50a1e132823317b2098c1438bcd0e2e15e401293ed26ea10a458789bd15e50a1e5ec82870296023c1198bcc850f08cc5e6828f04ca2f6400883d504c6086438b8579004a00749f6842901720a1c1c88ca707920a240578b412dce0f2c0e68908851308642b98ed8850f300c48c8c2e84cb098c10c98e904c62f641198c690af24dd457c8c45015e1c5c00e80b91db508ce1318bbf17b208642b4801107aa09940a692551102221447492bd15ae2ebc94382330d561bdc5018b9c835f0df40d7427da9d20faa096c14d025a0edc17e86430c820e5496497c484c7098c5ec821917ee09f45968287179a5e7cac58b6129124bf45ce428784fa2cb41318bf7043221e41d983b716c2339c14586a9322d09f61318bf717b208646438bcd0ad2131c43c83b328022fcc29694632a5206fc2fb93e52366642c39e88ff28e61c32132cbd9068e2d82131c0bd17b1096e1f1805e84b30c1465e837d098640341b442238e6e1cfc5e0421d9cd60ed210dd01f1d0a06147c242159a260b5c1fd83251f06061474242039ce23c220e1d4cd0305067626286fa828b4e1c8904125a2b656648b541038326094c12f833d052103ee000955128ca0a7c6b940e3840a0a840e182ac81bf094c9df8192818f38a4b0d8242810743ec7a59157083245da01bc0e3239500b68998edd03223f5a001c02d034e167c00185d70a56112c05f905c8007000c01680fb01be031c041859f028a00dc1df81030a6a57a201bc003005a037c063859f077e00b42d18083028a069c1d2800301f6167c0ce8ffd2a0e040c2258333006d040e0d387cd1bba09f49354003805a037c07d80c70106168c1f38ffd046e040c09295632a0e000a092c08301f600b406f80c707ce040c11b835906ae00ac2cf85a3028a0e84092852d0a56264c1d687e30caa611a092cdb904c6112c9f78d8a800703ec01680df018e0f9c147835906ae069c1bc837b0a56112c05f921b04b602fc0a281a711ca167c2d18002820700b406f80c707ce0a3c1ac8357034e167c2d187910bae59b4295844b088a02fc90d800281bf03ec041802d0b3e168c0a2812501be1e442eb822711ca14d4af493f907825b941ab96a12a2632947068a3b175903ee016821b0106051407d83cb253903ee0418145042a020c1e5821d00d6031c081802d0b461b840418259078e05bc07d865d0cda08dc4fa87fd07ce1ddc89391311c1e0a5c23a8ae881f7020c01680c70206))) (q (ReplayFast.packedGroup 6 0x3cc2398141021e019e7e48a2a80270cf4abb8012804f0b94c47401380260eb403c8163026d004e06e83ad00f215542a9814b0afa009c19e877102aa04fc1d9816902860f2423b83d50026081c1258339087a09ac23484d1000a0f042fb8333045a08e410085090e061d541b481110132019c5ab8b5f033a2d52033c76d072620ac41788710fce019c0cd80af16422eb40538ba48133077c1c9882b105e1f9c0cd819502e6163c7108fe1013201020b9c76d0e860c6c5dc80a717ad050e01383ad00f203dc2be81432c1e526a0a1c079004e03dcb51813f02ce266410184df1f9d04fe1d68079026f154c51580dd03d1004e00084d9002613fc8da83f681bb055c03cc435067a1e7403c8027067a1dc409f84770ebe1d8c00080dd028604dc323817301f2396209bc3ad0afa03740a18079004e04fc3b1875f00020c9c23b833d026e05dc0b9960f2b9a12220bbc1771fe2081a0b9c4c10431050e03c8027027e1d7c000807f1eda05ca06ec079004e04fc3b1875f000201fc7b6814301ba05ce0f8802a81bb01fc013833d0ee203741cc837282871dc41b080f901b904fe0229247075a15f4013904c80f3009c19e87710f3a10d4474835900f251940a1813f2cda4d7c26082df068605ca09fc435004e01e4a328771067a1e740a1807f08ee0d641df83eb027e2634b938e4b09ba05fc7bd8e4f03023d920bfc17f030a14720bfce7b02fe399a0a1cf8b29ae130416f82070686071203cc33d0f3a0d5c4748027248e01e413f935f01ed01e619e81431f16535c8f0966300f201b465784f9088e17d2287c50f0a3e137c7dd900503163b1228fcfb91d86062c801450f9c663bac0c58ef689c3268c2708eef1c72062c77d43bf81ba491c23b83bf1c9610b6b9388210ab90efe71384e3131903761d6857d004e09fc06e83c886e74cb41038469098103762c68e592c1e03741ac84930ec50c3e103802a84ff0eb42be802704fb3b8c586420f8fa207a2033cacd15aa33245654027867a601429c83c9239a63b403388e9004d05ce03f820704fa05ca033c385077e10b416f833931c1009e19e9805239a14e405b98ed08ee5f94bf883c90ee209fc106802706e6130416f813b0ea6083c50c850f00ce01fc18782070ba20faa287c7b51cb1083e2ff8e58804f0cf4c028539239a5fc41d693130ee20bbc19c82e101a6124c11587530282083c28784650aa2009c50c420f841e32ac7f8451d83163f9a28ac09504c2094c475829a8a2712d41038fa4896b11a4662817c88f7081c78c43998cb61b7417d4301834a124c1a642ff8276000414f8cba85f74c9c26d42db84a6126c14d41ff8b0607fc73e42d98a66584a018c36300624a7c0f040a1a3fe02842de40198b12006214ec339016e041c27d412b84760f1cb4885f10256060c18693a30296079e5cf944b179d04ae095829b02560a7439b85f1078e08ec186958127460f540a5819308b60b8c0f3412b853a0b64c2588ed231e04aa16cc5f1053a1cdc9f28b94853b089438f8ba30be22f4c40f856b11da49f418693a302964b4a13bc3c72ce504ae186949307aa0f1cb39878d28e604aa12cc397005507fe4928e1880cb5514479886700c9011e34c85fd008d07a603f802a830f081c0be41718572172209ad12f1db206447e8412785be134479140d987ce0d8c06c40f986aa087a024c0f90e0200c402440d583fa0782014d05f1fa6061c898401580525a8c0dd80d5086a005206ac0292d4638a44cc81bb026a025c17180758aaa15e417d40298b5a30940a382df044e4a74003827701ce03544c64009805223a4112869b0012025ca53814b03da055c13081930e7a1e3c47f92632e66094a004c02911d2089434d800904c207b40ff4009805223a4112800900ea51441914075805223a4112873d0bbe0c5c150867b05560a4c14792751af6240c48080fb115622d444e81830bfa5cc40b897a50d2a44d416c82db085e0c942dd81e9210a12d489690330e321d2a004c02911d208941ea9275120622ac00494bf0d2a17dc97c818280130a8401488e9044a0a4c15583d507be097c0048193190e177c17340098b621a6c93a8903314e22d411888ff0e7a19ec14e8075029a48840938cf508f60c0417f94bf0c6662e4004842f05b60e620ffc8e90d6a46140ff82590ee6144a12cc40d044a097c1ed8513190e0254396873f120221c4c3082590305144e12f822503260534a3b979304a511ee2fb85fd25f2070a185c677061623143d287d286d713ec1b5847c86df1c7c3e9886b136507061b781c085f710f41f341fb8df20bec3798eca83ef05c432086770cf607dc23d81fa872f0ecc1cb40d9b13e0362178c6b905e1056e0ad80d8886310c406c407980f20362033c06701b1107e20f80d88047008c06c400b8016036217ac2f501b1032606480d8827304e406c431d863a03621b9c37301b100f601e80d885db0bb406c418d831a036209ec13d01b107be0f780d880531ae40144089811203620d6c1ad01b10cde35c833686ef0ddc06c40cd819a03620dec1bd01b110ae21580d8800f001c06c406180c20362027c04f01b106ce0d980d8848f091c06c439b873603621a6c34d01b100ee01d80d8801b003406c4107820e03620eac1d501b10b4616880d88a23258c06c4331866203620ebc1d701b1099635c826489b3) (q (ReplayFast.packedGroup 6 0x45ac80b8e211db643fc84a87bf2c2101ee03d80839bb6137c70e407b980a0224695807b01061ef2044d0091cda1074807407b980a01ec69587b90f8a137c71e8f431e8e12140584031983e34141648040805b00842cf85a1009e00b401885d50256069c0d2816d018210b4023844d05be5aa42804047a7de42fc2ae4031805a00c401085a10aee15e40d381a509ce140416f84e90682491415b96791b8500ee1f38dc2806300c40b580210aee00b4216859f0b42013c2c587e3172600ec28d8b9e8077452c8098e1d08ce4592018c02d085a10ec010402d82ae00840af859f01820084016816302be1684018803b0f9a102c1d282df204e025a01dc02500e6100c0ee8097060a2de2018c0210aee5d8c0af967b0b3e16842bc877309f601d43fe8f3507a63592016c02102c216840168405089a102403680710a220b7c28085d102c65aa40e7803a805b00840af843a80431dcc01885e3034e0694b74801d0042035404e80c3005a321c265870b2596485403f810f008e078432d816307da139c1f985d903961f34295981c805b030c04e808f0062178c00e963b00420694ad480bf0b4a10e404483e7005902feb7480c3013a00c42f1801d2afa000c05f80cd0ab6058c10740c3813a00c42f196e9034a17c40ab828b0ab2156c38086630cb603340f584392b7a0ddc0f98244813b00c42f1801d2c760084061979f02ae0272061c03101aa023c2f1801d2c765ba40d380c3097e038c1f396f503f20374643970503920744b6c97f7064a30aa071c0310006178c00e963b004200b4ad481d906ca14ac0f987cc818700c42f1801d2c7600840d385a5018600b4ad484832b25030e018808f0bc60074b1d83e72dea07e406e97050392030c0e3815f01e9037603f8097005609c40b180f48187178c04783e72dea038c2d2408f8062178c00a80c3017a023c00780dd0b4a057c015807f06122de4071c1d12ff6030206ac0310bc600840d380d52b52065c2968c210906169206ac5e301aa175401880ed00fe0c2407f80e316160d240e88e7881ff03542ea803101da01fc2d1946481db00ac06ac0310bc60074b1d802102c6562c04ed5a90dd9011e21392cb0bc6132ca6880d4806303b421396e92596178c2d585a90a5a14bc0f08031037a072c250403181da16a496585e3084e14b464381e1099607f41f685ab089e4c9c24a84572b16052c01081d92f3e610465a84bb2d3e316419489b9055201041ea836300620ecc21082d503ca011c5af809d24ae0b4c3278b14808f17f40238edf03ee0b02076c5e3003a03b405a80d70b5503b607681ba81eb10842ad40ed8bc60084b1985a881c7000c2d240dd811e15e40b185a8814f0e7405940678072029c04080e300ce094c359979310fe618404a4067814e020406e80e3029a00e403380ed0a36093c2fe831e81db0bc400790131f3603f42148ed722ae02bc47482bc80cf053400782f104aa09ec26385b10bfa1d0428d80ed22ea404c033827281bb037407140f389461a7442a88b509164f7cc6740e38326020605380390e2a038c0798081001e23a40948bb70a363b5c0578ace81e72e9c071c14d0cee617449640a7817a029c06ed247050e053445340a783262e9c01c8719017a02061818425248d00e65e781830cee31045d8401587fa004c1718015034e11cc01c80bf0602057c0b581a508e602fcb17858b00260cf43b883ad11d21684094850103c203d44288a2b2756029c0408ec51d9e119c6e440818102062c7e28de104ae3eea053d0051bca39a4694900a807300540d381a508e60044009833d0ee200e41d6859f0b420c04b36850111d2078465d80dd014e0ce494d8cf105de32240398207062a102cc0e40a788da308c05340dd80220eb400a81a50ee211cc0d3859f06020cf42d08501002600e40f08cbb2cda038c19c846d18460372071c8e90b3e069c06082ef00e6102a01cc03900260b8a06ec50f09c6137471b8eed03163be201cc015034e069401c8301067a00442398771075a0ea42d0833506720b7c474812903c255cc65d80a702c63f24c0e82b30629029e270850e81330e441c380588073167c1d64015802a00e40ba94e900260b8c059409182ea3fc41b380db138900e600a84732c5e396401c801108e658bc00a87712cda03e42d68141099a14fc003898080730054008847300260cf43b8803929d259b40bc82df09a2081c0d1950b02165c5201cc4732c5e396400ac3ad002600540b280390b5a1dc47cd828d02ce23f4048843309d611cc0338096802b0eb40098f9b08e60054146833d0ee2019c289812709a2061a03cc3b7052d00561d6877100260cf401c85ad06aa308c00087030faa11cc25985ad1f360a3427b809102ba03cc17c8015029100e604c8079075a00e40be847300263e6c2ce8f87067a1dc46d480a706620c74103800115666494072822b1911029e234820706ce0004611409980f20eb4239859d067a1dc427482df00ce144a01cc09900f20eb42ce8013067a1dc40b49859126203fc0808001007213a428982de80730004009859d08e6584c7c38a29014e2a640f084110071029ea74801302d211cc19e833105e6555c19a8caf062a3ab410a821b01c62c7c2b58b24813301e41d68013067a1dc4215809902fa24c47d28753024d02662398fc9085628ac1034079875a) (ReplayFast.packedGroup 6 0x13bc14d81ad11ce2ffa053c29b16a61cfc3c988ff071e1e9454d8d332a8d02865cb829b16a60844c6989050f4e23fc3d2890110e2219c39f871f0ade451429e91bb239261a44d98113022a127c2078400811f04f40954089831a39e2041cb1f231a0a6a03ac31505e20cf43ce83e1062901be266853a80bf286416f405395c6004a027c491070a103427a875a808315dc010403f89ee0d32014c1a5034e04ac18082510926168c17582de801b00b40068053004215dc014804f00be0ecc01f94650106023c044403f804215dc006804f2c5e00a4259803f002a0104121847b00d302441f34041809e00842bb832b0aaa58bc01484b30b5a00340298773002a162c23d824b087a01d43ef8041122d017e01582af00fd013e01f8021001a38a472c877300ea025c2a98cbc805300fc0068053004215dc3b985450b16145c2ce8029296e031c02f822307aa39644cc941d0f262404438804f00ea555a027ce59029647fc2de847517262d4c917842f0962217497988870142235c2ba4041a1d604bc0208353096900fe01680210aee013c2ce8029296e00fc02f93790c8d013e01687730732003407e8129087a01bc04b403f805a0084a748577005252bca5b84cd26f2624402c400d804215dc018800d0b3a00a4a5794b7007e017c02785d480bf04ec29f967708a613a201fc0210b3a15dc3b9839900d24de405a834108d6017c00f83352cda0afcb1885f5099d0036018803b0042014c2bb85ad001a029cb51805b007e020a053c0210aee014c01d80310b5a1dcc15880a706a64e0c1bc834d02b604ac660973b0911029e24a84a9013b094c14d80930521003618982f907ba08a4041829104d203f400684a8809f06e4063403f80621dcc0038029226216b41a680f9014d00ee0108031013a001c014834d009e0d541a28107076a056405940298062001c82f80210aee1dcc2c5859d0a6e00ec1cc967700523f4cb368123095e0b7cbf2800b007d027602980210aee023c20b808881230d041728657075d023e11188f311da463c953945f175a2ec42858ba48113567c8cb8b911726146c99d89010a1621c46a04083812a094c0c1933b120221c428582b5241101a60108577296e02da029c021002a020c02985f108fa12b41f387fd016e44c475e8007058601a42cf80c680d300540108053010611f42f887fd07ce12b405b8577019600b4025832b0485014e0108069005a02242a9801501064be45fd80010aee1dcc02996130656184407e9391019606249e04053804201a401680890aa6005404192f917f600043b9808f01fa38a47e782cd0e8e29a4029408f810601a401680890296179497c8015152600842bb859d296e0b7c9bc955701ce34eca0e85bd08ea088446b8b52811301a4037c5e5002a01bc72c892b29a60f9c0bc8175057e0c1419d836880df179400080210aee1dcc00a962f02ea53a412183e705fe18441a083630b5a15443258379052901a60418021012e055c02f8069069a001c2cf859d016659b416f4069812e055c044803100de534c0ba929700d2561405b406f812e055c0188e59012e055c044855d09a61c04018801517f6017c04180210aee162c90f96012c120d64038806f00d2047c1b191fd27de5ab47488fdf091a078c6c1939105324edc0204089812e055c04180210aee1dcc23284ab09d20e64b9b85a108fe3962041c083006200843b9808906ce1b74047800701a62662047c0210ee60d9c36e80c7068e114c2ce8577002a14fc047814101a215540484089804215dc2fb8015013a022201fc04120be45ac87f8fd3229e084c01f8e56813b010401085770106593c2ce80310ee600542c58743000e0e1406983c520be45ac87f951f1f422b7c5da8ba3092e0e22047c53f296e04ec05b82bb1c51020e2fb8031004215dc00a85ad092a0dfc1aa8083011308945e28ba319662fea041c0210aee00541e08007036a049203dc0210aee00c43b985ad0a0e0cdc228969f196a122406b89991f9e396426f855302a2080c0879465272a0e9a023d84b11da463c9288b930c7e2e9201dc999293602ca018c03102ae00842bb85a10b3e00c40b0815f0aa65d8cb3d85790ee6058c015807f0566359401d833f008e3f2c0c88ed2808f11d4041403b87a63cd2018c0210b3e00c402380c100621f340b685d5005604c403f40318042167c018803b03e2096201dc06d00e201cc01d8dd5006200b4010859f0b4215dc2bc85e528ca022403d83e72de60c94a0c87490082023c06087e302da2e4c0158f631245023e0b580c080f7370ca7487e317260cfc0a2403b806201c4010859f0b4215dc2bc845500f600042f2808f013a353cb7994b50075027601085770ee615749ca9182811f1dccad49601062101ee01880210b3e15dc03d8089ac5e030203dc0210b3e00c403d807100da4c8c047407b804216842cf803108aa01ec038806d005a15dc2bc8dc31a120224047d2970181022633191830bde5bcc25b83e7008204ac92c407b80da00842cf85770ec63afc2ae932323060fc41ad83571b8500c6010859f085a11348218021085a100c226857727a201cc038802d0b3e16843b9858b00621754015807f10c25d141328d0500823e4c8f682d709e62e4c2b98008806301cc036816d02de00c417b97f7051e092c1e5869104e257a436e807b1e9e)))) (q (q (ReplayFast.packedGroup 6 0x23d445a8019001219dc8cf92a707aa2f2c04f8d108033006402296571215006600b80090082010c0179915003100be00b8009005e126c04980410e3e612c2b9804711da614c2fb918f159a4a9ca878bbc805f010c0208bb5005e0ecc1cb85d5017600245b7863f2ec22fa2017c009176a09bc47a8855091e0924057840d036a461456e4019976a49445d2400980320894004802f0242005a017c253003208940048095002e0b6c22c802f2ae20982017c02f03260b6c00c82250012025439f8253002e1164578829100620814010804d054213942e3825e809b00bc0c982db0032089400480950e7e094c00b845915e20a440188397040a17c4029825f05fa420c0a596f2806300bc0c982530032089400480950e7e00c42f2825f01de240c4c28855009a0a8400b82db08b20924578840d05ce0a449eb903b0bee4acc156404d805e064c00c82250012025439f82530bca097c077890300ba08c4148801710aa094c00c822500121a6c3b4803108b209242e682e72d0a0ab2017c019044a002404a873f0d3600c4017804d0eea0a2400b938907aa2d22026c009012a132400c82250e7e097c191814d10fa094a017c009012a0064112869b040a10dc12f802f002e116c18693a32926052c1ea841b2b6d00be10282a1003208940048095086e097c129805d05220254a5381ed061a0f7c8e883f504c100260048019044a00bc0c980410332005c165867900a60114026405387aa2364191404d80320894125869b00620aac149919f160e166446989030a2e10fc29181a10bee22d43ad86c90e06000432f984d040a01fc240825e805f0064112869b002e232c4418905110222d44558855109a19e42a282e3098e092c018825305b602b460689d50492123c389920705220fe420682ad2d62461485a87c104c217dc40a885724ea00bc3634031806200663c682f1003100c60c18031033208941298ea1002d00c60c182252f2e00c404a88ff24c601040c9803b85c60c82018c2250d36060c01d85fd04c2005c018890310aa094c16d84590916027420691848077060c91288dd231e00c699d82528033089401d819904be00ec03280530062005c02b965700320a3c04a825308b201344498a60803319e412980190521015e029800f002e19e41f282912cae094c10480571b1d019600b8031007619e42c093750205015e28c8094809b215400b86790522094c28a86b701e500ee00b86790022010c1f28102806302f4474829104be0664b2b82cb11d2005c33c8253020608242be8d9680330f5c6bc8208802f0a6c00c8b53002e2e8c018803b14fe015c0328b970fa60e0c47b8b950f4e014c643804c80cb00645a9803b14fe08c41dc80171746010c00888f9172900ee01d8057963e00c400b8ba300322d4c0968b9500862e5c02280532ce20f4447b8ac90f4e6124026d1bb1725010e2bc8020807700c400b8ba3000200ec5cc80430e1e01345cf860300ae32745c9800f1722146c477917700f62e5a02bc017174600c400c808116a5013600080310032010c38783cb002e2e8c5a9938128c604140e6804d172a05344538b971b0e5192026c0171746327438b8b93172e01141b74043802e28ac5d1403b802e2e8c1528a2a8063005c5d1801916a600540098b97172a0ae41c18a7f00622b24c278601074223b45159919054a2e62018c01711d22e8a00cc017003249cc5d14019802e00645d183fd172d006600c801717460a9c5ca40199592005c00c8ba314fe0f1cbf740198aca08bc5c84017853600640188017172e34cc564947311fe1e94aa34017802e0064b6281ed008623b48c792a7173500c6018829b0ad200c414d80191a66499c5c840318062005c14d803b1729006601880170f1a0f1c095823b0be20bb4026819700520a746b380c92c260062026c01704ee005c2f8829b1ace052c5ca82b904162b22021c29b0e3e0a6c041877b14fd00c614d801700620f546859451163e1c84b3981ed07662e6c39e85c080630a6c38f801719f212f41d985d51729005e0218ac90d521f7c14d8017322e2e5200bc03100862b243c683e7002e2d4c14d8773001a010433b805710862c7c1d98a5d169100c60218ac905362d4c4238a7f0d521e341f38017173e1cdc4a18b1f079601345ca82af0062012a026c29b00862b2435487df322d010e5a9829b00860534a3b97c680872d4c14d8263002e2d4c14d878d172a2c7c643800d060a2e4c34d867724a22e4439f804d120629fc45588b5079608dcab38b9908c246545cf81af1735005e5a983db00862e4c00b80a70142321c14d82b900ca0d7c67c8c1280cb0c141be938b0e560f8c1ca813907f2365428b9381020a34cc03240a780862e4c14d80a1190e2e5c5cc82b90d5a2e52050c29b16a6084458f401781420a6c5a98211002e2ce2050c0a100862e4c643924705720a6c38f8c87060a00048bd8db1197a277c2619173060630641ba8c308143010c5c99247002e0a6c2b7835f0002321c2248b9f0e6e3c3c9f28c14802f0a6c2b7871f16a608444af895d165e2cd439b801727ea314429094cb093e129424e91870e99010e050873f05361e4c480890510ce21c43d3871f098a010c05392470a32239c2b791bb281a4d9c1f48b9e814f0a6c9cf873f0f2623fc3d28b530422028405380b116722cdc03f94d88163) (q (ReplayFast.packedGroup 6 0x241a093792d461062002c01300120ce41a08237057e0d8c02b81631b8a00142c2405780120dac4c64053802600241728341046e53a4c23809100a605a408b405380120ce41728237050a11141a8404d806200e62f880188063004c54085931525009e1a080268047491c004802300262f7c01883db0cfe055c5ad40318026066401c8b270e422f7c018924700a601342f88d33008a0864b42927917ad014e0098bdf0062002439e840717ad01360098039164e2d6c17e82e903321c840758bde8073004c92380312fba2d6c5ef83db0332002401c840706322f5c93a88ff009a005a018d2470026015c5938ad117be066401880090bca00e40298b5a80af004c5688bdf00ae2ee40cf88ff0f4a20a41ee8199006251d45ad85f1150e0114a1a40578062321c0098bdf15a20664593805716b602ac506405780262c9c0188bdf15a206642f896d7150d014e4238a86809b1e941374039990e06b2018c01303322f1c5ef8ad107ba51cc4818585175244cc6da845d1ada00c41f340238e86008a018c019150d008e5ed80390062008c5e38b5b07b605345dc843710662c9c99e81ad063100e65ed8023033200e4029801907560132029c2e9009b21e45e3403980722f1c2638569304e2d6a01cc019146e179c261814b178e1c7c2b48a8713521522011c01317bd00560c980391a4a04ac5ac4013802a008c02b804d0012004c00c829303260aac12f818308ee23a4156825303620a4200ac015009a017a00ac04d04a6002400a830300a6015a011c009009a0a8421a802280a721ec00b402380ae01340048013002a064c15c825f029a345c62f820510fe2214433889d257a014c00480150046060c38c830304be004c0c980650522519ca4583b303f5019600480150046060c3b883e526ea01dc66f81c104c1015e0268009002a0662026c009002a004c026924707920f5402b801900460ba45e382b901c22d6a02bc009002a013492384771a8e014c009805700de0eac7f9405780120054026831916b600241e483d500ae15a407040578012005402b804d80120194026801500450136004806508ee01d41e483d50ade23a4026807900ce2d5203cc07901c101360048013009a020a03ac00900ca014c23b8013003201bc00b8975046501be01e8dbf0bcd0196004856f00ca01ec037807507865ff41838017011a018424c82dd1d9d01d6037807b00ca0024009801900ea0f345e7406f80120054181871500de01ea032c06500f700240098081174d019603d8064810700240098b58810325d400b407b80121c5400a830300df4f3c00b4067999a2d72032c00900262f3c004801316c605340f3404383320dc404a4035802e534c08e8aa6800700240a38003006a14e4b578015001a1ec201ac0092c9e019416f8053044e13a40338757006a005c3f180db0fd259fc02140658012051c03740358012051c032803500df113c29d859d083d00d6032806700a600d2033c009028e112c29d818d2fc900d6004964f05be089c0328757028e005c3f180db2aae0294803816902ca1fa447280350056010c10686bf00fd019600481472c9e52dcb57853f05be112c54c80170fc6555c052900702d2059406740358baa00d202fc0090026064a02ecd370325015e0098bc680a7002400a80130b020eb2026c19311c62c92023c7e3002d00c62c080350062002401f83ad00870ae42bf403f834e0c02018c035001200c400a80c8806316040048035007e0eb400b87d707660f0c018403f8b0200d472840399cb6064a01ac00900720f242c4803f239a525c01a9613027608fc30f403f87921624003912f007e0c34b0983b1202a0d740c78ed8807f162409a8f892d46022c1674039801200e400a80070b1245ea01cc0092626473401c82d902765ab403740398b02525c8e6826702e100d675d937903fd00c60cc8bb9164e47ac5e34029807e16b200cc23b00120f1c176812b029e1dd4186967302a602dc01482b9003200c4bf880350a6614c419982eb1eb212e402f40358b0e58cc6e2403180120bb4018857e80330024014812b04760f1c1769673016e054cb6e8381003100c63b18493064e0462014c3c72ce604ac0a98029019204ac11d83c705da00bc1348197061a053c128963308820da2017c3270a6a0d3200cc2b903521614126401190960f8a007c3971cb5002600c80110012003c5e387d311ea22d442688ed002e129c01782f116b20b8c33b87672cae2e9c6c9869d061646fc64d97bb106a3d4cc624011802e002454e8038801f00bc00480190062003c01c808100220b8c00b871f006a2e9c8778bcb08b210545e483ff1142104c2fb95291a4900d6004802f00320bc4018800f0072020400b867708b6053401a946500f100e601782f10032005c1ec8b59181a2d52008c0310032005c0048011153a2eda008c04700721a642d8802f0062003c00883d5002e002433b87410086006400b8ba708b2338c10b85f720862f22021c71f08b605340219752808f1a642d8802f05e200c400883d50032005c0048677093613f48778ba5029a116c38f97530e82010e01a838d2ecd00e600c82e3005e0bc400b80090072019c27e891a806302f4017c017001225d40048677002e15ccaa288ed231e00645e9802f24a22eda017c0090cee005c2b9954500322f4c34d88ed231e) (ReplayFast.packedGroup 6 0x2641f781dd2bc2281c2d64013800a002400780070766297403a8341058e07d448484390639000e002800929a6001c1d9800f2d2e02a4276806d00d6069c01e800300ea004c1a082a3011213c2001c009000a5a5c05481a70b5a003c01e84ed29a6135c03d800302160594a9685aa8007002427684d7001e0c1400383b31efa0d3c0d9800306da35ec14f401580120f0cb6282f5274100461bd8f7c800f003c1e7801700221a0c00a800700462f3c5228bb08047004400a8017125e004438a80170d0600542b9877f11da463c011808d073e3532011c0110e2a005c34185730efe25344764011802a0b8c0c98093000f002400b800f000e017c341826f11da00442f2806700a61164011804b189e01dc1c292f880230204003c027000a00240078017002200ac003825f04ea064a015c009000a0f0c144803d034e10c2013c0170022353400480050022009c0cb887904de413c5db4027801206ac00783d501f500460028009001e065c00085e500222d5c12f8b550e7e09bc26286a711e623b4438918f009e634c5af83d5208100460048005001e008c0cb83db004e07540158011175641245044011800a002400880070b8633b40cb94e3046a08c448a8a8301e22a22015cced0ed2025412982a1055a634c22c86a704620152013c00f0bca01d403e4023800a00242f28007079607bc011400f80120014008800f00720a5c58e8057001a4884592400f801200440028017001e081402b800d164a15ac7158b20801f0044539820507660a5c0078017004e59cc55d4027802208142b5805707ba0422011c07b00ea440a00ac009001a0012008c0050022005402f806500a6010404680170d06310200ac005001200440118015004e00345db4027b036025200ac0050022008c39b8041002a064c129945f11fe498c01d4015800a010400880230e6e009c5d386a7002a250c5ac4015800a1a9c18b80410e86005439b871b02562a1434291a2804f0044c0d8023800a008c0138bc103062ec40208bcf24d2005a013c009000a065c04a8ba5002e00349348bb6804700240028065032e01ba008c005001213bc0068069002e0c5c00887210d064d8c0468ba7083e1cfc3538015234500460048005001a017c17180df0129001601b8079009a132c1d18009006600dc03c8023008601340228011005609e41fd80170f0223d44268027000a0122013c0170046010c022878111ee1e9c476918f11ea215442686830066009ca0594731595004600b807f006200e4008404988e22c82018c71f26d623dc3d388ed231e23d442a807f007200c402483bb28162c8204bc07b00ea44c2021c0430099016e0048763310e124a021c009002e00cc02d820500be00dc12984d904c21cf4643804280b700cc02d824b012e0044156409780b6008c00b884f04a5016e150800906720c5c3b9805f0be201fc12f82fd0b660a4427d836b0a0a10f410f846300b60a3401b40938306017c848825280a321e426394010385004600481ab072a1cac028833500221d740db832f2bfa076a00cc307309a0062048c2e3008a0024006404980a6012402b884f0095004e00980d8811b004c5e94083802602ea040c01304b501ee00987fc80f3004c2c3407780262fc203ac01307cd01be0098bfa80d3004c2c4406780262d9a032c0131789017e009822480af004c599404b80262a4a024c01317d100de022917a8067004c02680370b0e321c009804d006e161c26587730012008c0248057006604ac02583991cb2140c2c6960f29ea046c1c5404b8026013402b967e8067004c02b8049006e01343b980090046025c02d8399087a0f9c3fe80b726be012c019825c80b7004c0048e5900d2090a02bc013009200dc02687730012008c0ab81550aaa025c21e83e70ffa02e4063821c80930134024815702c607a2024c013009a00241b0804902de59fc02384632e8613a2024c02b00b601fa01bc04d006e012490a80372842019401140498012055c0aa816302be45a401585e300fe0c245bc87d128420744a6b82d1018100de009804d0ee6002402b89b9037600dc0ab804907ce02443088001012d00de02b81bb004600dcb07813b213900de009804d0046019c01b8057037626e4004805f0abe196c331806f213a12e403996ad0ca60f9c048809680df5adcc7682e080cf015c0dd800900ce04ec266854280cf01343f78057037626e43b9800900464274b07805f048e01b4308827d0a1a0784221842280bf1dcc38084cb1975015e02687730012008c02f966d05f6015c136855f0e02132c09980659dc645d202bc0570045017e0118d2f00af4de4b5191ca809b004c2c28280800b00141dd824b062e0134187405380262ed2026c005002e008c2b8943511ee1e9c476918f11ea215402692a7281607b45d6404d8026090400b80230e422ed49e785172b0a0f7c18685850589009e0098023002e15c40048bb52d120fe41f1823d17d100163908023000a00c400b40058012009c002846e804f00240138005075d009e00982bf004e1dcc2c28db8804f00242824005802e008c390804d046e002417283170ae2014c275845f037e001401380570766017c1b5817480bf004c3418721004615c43bf88ed24fa23cc40d804d020a0cb437c82fd26aa017c5bb85931711017e0098009004e0b9417d967e80af))) (q (ReplayFast.packedGroup 4 0x3c0488019012d000600480050006001c1d9800f00160be4000828303a610e43e689e28003002400280070766003c00580610006005c0088013003a232c43f8867000205f42d1803e8003001400482f9001e0c4c3ec8197092a005c0008105021a30d402c849301d2075c1a685171e09004e004800505f20c4c3ec8197005a00840be859d2c5e016a008c009000a003400480070766003c0058061038600140048017000e0ecc007800b00c2007422d82f906260c1452e801106f6041403182e30e32031428b863a8017003c1828009000a001c1d9800309da13ac16f84db001e0fbc0098197005e06ac00584af0f9a00a4516834903ba28642d580252f161352009c009000a0b7c007800707660fbc0018013099a1f3401e801b01ca05e404588fd008252da00ec05d000d006e1f78059045604341a54013800a002416f800f000e0ecc1f785ad034a069c24380470007002400280070766003c52e8003011e024442c843909f6025a001c009000a003c00383b314ba0c14001973701b60ef400f801d003602143138439005e5aa428081dd0812281c07b852b0069000e0028009001e000c04380852742028c00e94d3000e0ecc52e83050026008c17c843906f6026c1b240238012001400180a3003a003c00383b314ba0c141cd82df09ce) (q (ReplayFast.packedGroup 2 0x1f8c17193ef1b6232f2009c005204e1f347d240118006005c0088009000a01b4038800b00025aa4280807305de00bc003800f0b5a00b4009815f05c6005480b8083003a0534028825e80270014004800f005a002c0008003000e0ecc0bd83052d8a0d3c7c394028023112c3f1400b8012001c1d9800308f2) (ReplayFast.packedGroup 1 0x50012002c00080070766003c00182f90026043421c83050779000e0048005001e00440018017001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39286 : (runProg 6 (evenMask 217) (s39286,get4 s39286 0) p39286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h79 h91 h96 h102 h103 h106 h110 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39286 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3530,(R (R Z7369 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z966,(R Z4520 u103 103),Z966,Z966⟩,⟨Z1735,(R (R Z5657 u102 102) u103 103),Z1735,Z1735⟩,⟨Z2675,(R (R Z6828 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z186 1),Z3738,(R (R Z7530 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1122,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1122,Z1122⟩,⟨Z1978,Z5849,Z1978,Z1978⟩,⟨(R u53 Z2760 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3883,(R (R Z7732 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),Z5288,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,(R (R Z6232 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u121 Z2933 121),Z7070,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4370 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u91 Z1430 91),Z5555,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6630,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3184 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3583,(R Z7407 u110 110),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z4606,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1813 u103 103),(R Z5691 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2703,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R Z254 u14 14),Z3782,Z7580,(R Z254 u14 14)⟩,⟨Z1151,(R Z5134 u102 102),Z1151,Z1151⟩,⟨Z2036,Z5990,Z2036,Z2036⟩,⟨(R u53 Z2817 53),(R Z6979 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4162,(R (R Z7781 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1299,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1299,Z1299⟩,⟨(R u42 Z2254 42),(R (R Z6346 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z2953 57),Z7122,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4437 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1479,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1479,Z1479⟩,⟨Z2489,(R Z6674 u110 110),Z2489,Z2489⟩,⟨(R Z3263 u123 123),(R (R Z7247 u64 64) u128 128),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3642,Z7461,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),Z4676,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),(R Z5719 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6902,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3823,(R Z7657 u47 47),(R u4 Z340 4)⟩,⟨Z1175,(R Z5224 u103 103),Z1175,Z1175⟩,⟨(R Z2082 u102 102),Z6074,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2878,Z7010,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z587 68),Z4224,(R Z7804 u110 110),(R u68 Z587 68)⟩,⟨Z1330,(R Z5369 u103 103),Z1330,Z1330⟩,⟨Z2293,Z6430,Z2293,Z2293⟩,⟨(R u57 Z3013 57),(R Z7155 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z879,(R (R Z4455 u32 32) u96 96),Z879,Z879⟩,⟨Z1531,(R (R Z5622 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2581,Z6716,Z2581,Z2581⟩,⟨Z3378,Z7276,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3692,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1098,Z4730,Z1098,Z1098⟩,⟨(R u53 Z1891 53),(R Z5751 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2743 117),Z6924,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3860,(R Z7693 u110 110),(R u68 Z378 68)⟩,⟨(R Z1208 u32 32),(R Z5250 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2151 42),Z6140,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2910 u128 128),Z7037,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4268 u102 102),(R Z7833 u110 110),(R u78 Z680 78)⟩,⟨(R u91 Z1381 91),(R (R Z5517 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u42 Z2349 42),Z6509,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3102 u123 123),Z7181,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z915,(R Z4482 u102 102),Z915,Z915⟩,⟨(R u91 Z1592 91),(R (R Z5638 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,(R Z6760 u110 110),Z2623,Z2623⟩,⟨Z3460,Z7298,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R (R Z7382 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4531 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5662 u102 102) u103 103),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2683,(R (R Z6847 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z208 65),Z3749,(R Z7542 u110 110),(R u65 Z208 65)⟩,⟨Z1126,(R (R Z5121 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1996,Z5860,Z1996,Z1996⟩,⟨(R u117 Z2780 117),Z6953,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3910,(R (R Z7747 u64 64) u128 128),(R u78 Z467 78)⟩,⟨(R u121 Z1270 121),Z5298,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6286,Z2230,Z2230⟩,⟨(R u121 Z2941 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4376 u102 102),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1447,Z5565,Z1447,Z1447⟩,⟨(R (R Z2453 u79 79) u103 103),Z6646,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7431 u47 47),Z35⟩,⟨(R u68 Z1015 68),Z4630,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1817 u103 103),(R Z5695 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2707,Z6885,Z2707,Z2707⟩⟩,⟨⟨(R Z277 u102 102),Z3787,(R Z7601 u110 110),(R Z277 u102 102)⟩,⟨Z1155,(R Z5144 u103 103),Z1155,Z1155⟩,⟨Z2047,Z6006,Z2047,Z2047⟩,⟨(R u53 Z2821 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4172,(R Z7787 u110 110),(R u4 Z557 4)⟩,⟨Z1308,(R (R Z5346 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2267,Z6358,Z2267,Z2267⟩,⟨(R u121 Z2973 121),Z7130,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4441 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1495,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1495,Z1495⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6688 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3339,Z7257,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3671,(R (R Z7467 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,Z4684,Z1070,Z1070⟩,⟨(R u68 Z1857 68),(R Z5723 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6908,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3829,(R (R Z7666 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1179,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z6082,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z595,Z4236,(R Z7808 u110 110),Z595⟩,⟨Z1336,Z5396,Z1336,Z1336⟩,⟨(R Z2318 u47 47),(R (R Z6448 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3073 u64 64),(R Z7163 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z892,(R (R Z4459 u32 32) u96 96),Z892,Z892⟩,⟨(R u78 Z1536 78),(R (R Z5626 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2598,(R Z6727 u110 110),Z2598,Z2598⟩,⟨Z3412,Z7281,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3712,Z7504,(R u68 Z168 68)⟩,⟨Z1105,(R Z5061 u102 102),Z1105,Z1105⟩,⟨Z1929,Z5792,Z1929,Z1929⟩,⟨(R u117 Z2748 117),(R Z6928 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R Z7702 u47 47),(R u1 Z392 1)⟩,⟨Z1218,(R Z5254 u102 102),Z1218,Z1218⟩,⟨(R u42 Z2159 42),Z6150,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z2917 57),Z7044,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4290,(R Z7838 u110 110),(R u78 Z686 78)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5521 u102 102) u103 103),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u42 Z2354 42),Z6542,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7185 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4490 u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u1 Z1663 1),(R (R Z5642 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z6785,Z2646,Z2646⟩,⟨Z3470,(R Z7303 u110 110),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R Z7388 u110 110),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z4544 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R Z5679 u102 102),Z1782,Z1782⟩,⟨Z2692,Z6858,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z218 65),Z3760,(R (R Z7560 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1130,(R (R Z5125 u32 32) u96 96),Z1130,Z1130⟩,⟨(R Z2002 u47 47),Z5871,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2786 117),Z6964,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z493,(R (R Z4137 u32 32) u96 96),(R (R Z7758 u64 64) u128 128),Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5304,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2239 u123 123),Z6302,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7089,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1470,(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),Z1470,Z1470⟩,⟨Z2469,Z6654,Z2469,Z2469⟩,⟨(R Z3233 u64 64),Z7231,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3596,(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z4644,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R Z5699 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2714,Z6892,Z2714,Z2714⟩⟩,⟨⟨Z304,Z3797,(R (R Z7622 u64 64) u128 128),Z304⟩,⟨Z1161,Z5165,Z1161,Z1161⟩,⟨Z2056,(R (R Z6028 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u117 Z2836 117),Z7001,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4185,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u4 Z564 4)⟩,⟨Z1317,(R (R Z5350 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2276,Z6377,Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4446 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1499,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6700 u64 64) u110 110) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,Z7263,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3682,(R (R Z7473 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1081,Z4701,Z1081,Z1081⟩,⟨(R u68 Z1863 68),(R Z5737 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),(R Z6913 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3835,(R (R Z7677 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1185,(R (R Z5240 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u121 Z2126 121),Z6094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2897,Z7025,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z632 78),Z4252,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u78 Z632 78)⟩,⟨Z1340,Z5417,Z1340,Z1340⟩,⟨Z2332,Z6471,Z2332,Z2332⟩,⟨(R Z3078 u64 64),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z899,(R (R Z4463 u32 32) u96 96),Z899,Z899⟩,⟨(R u78 Z1546 78),(R (R Z5630 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2602,Z6738,Z2602,Z2602⟩,⟨Z3418,(R (R Z7287 u47 47) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3719,(R (R Z7511 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1113,Z5071,Z1113,Z1113⟩,⟨Z1937,Z5818,Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z6935,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3875,(R (R Z7711 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),(R Z5261 u103 103),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2193,Z6174,Z2193,Z2193⟩,⟨(R u57 Z2921 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4296,(R (R Z7843 u47 47) u110 110),(R u78 Z695 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5528 u102 102),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2362,(R (R Z6565 u64 64) u128 128),Z2362,Z2362⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7191,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z944,(R Z4498 u102 102),Z944,Z944⟩,⟨(R u65 Z1698 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,Z6794,Z2662,Z2662⟩,⟨Z3489,Z7334,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z4598,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,(R Z5684 u102 102),Z1790,Z1790⟩,⟨Z2698,(R Z6871 u47 47),Z2698,Z2698⟩⟩,⟨⟨(R Z249 u14 14),Z3775,Z7567,(R Z249 u14 14)⟩,⟨Z1135,(R Z5130 u102 102),Z1135,Z1135⟩,⟨Z2032,Z5970,Z2032,Z2032⟩,⟨(R u53 Z2807 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4141 u102 102),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u91 Z529 91)⟩,⟨Z1290,Z5311,Z1290,Z1290⟩,⟨(R u42 Z2243 42),Z6330,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7112,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R (R Z4426 u32 32) u96 96) u103 103),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1474,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1474,Z1474⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6662 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3257,Z7238,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,Z7456,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),Z4660,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),(R Z5703 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2718,(R Z6897 u110 110),Z2718,Z2718⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3803,(R (R Z7642 u64 64) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨Z1165,Z5185,Z1165,Z1165⟩,⟨(R (R Z2078 u102 102) u103 103),Z6053,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2859,(R Z7005 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z580 68),(R Z4206 u102 102),(R Z7800 u47 47),(R u68 Z580 68)⟩,⟨Z1325,(R Z5356 u102 102),Z1325,Z1325⟩,⟨(R Z2289 u106 106),(R (R Z6400 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3001 57),Z7146,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4450 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1509,(R (R Z5618 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3372,Z7267,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3688,(R (R Z7482 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1090,Z4713,Z1090,Z1090⟩,⟨(R u53 Z1874 53),(R Z5746 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z6920,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3841,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u68 Z371 68)⟩,⟨Z1195,(R (R Z5244 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u42 Z2138 42),Z6110,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2906 u128 128),(R (R Z7031 u47 47) u110 110),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z644,(R (R Z4263 u32 32) u96 96),(R (R Z7827 u47 47) u110 110),Z644⟩,⟨(R u91 Z1373 91),(R (R Z5513 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2344 u110 110),(R (R Z6490 u64 64) u128 128),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3098,Z7177,Z3098,Z3098⟩⟩,⟨⟨Z908,(R (R Z4470 u102 102) u103 103),Z908,Z908⟩,⟨Z1568,(R (R Z5634 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2609,(R Z6745 u47 47),Z2609,Z2609⟩,⟨Z3425,(R (R Z7292 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3729,Z7525,(R u1 Z176 1)⟩,⟨Z1117,(R (R Z5102 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1945,Z5830,Z1945,Z1945⟩,⟨(R u53 Z2756 53),Z6940,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3879,(R Z7723 u110 110),(R u65 Z424 65)⟩,⟨(R Z1234 u96 96),Z5281,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2215 u47 47),(R Z6218 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2928 57),Z7063,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4309,(R (R Z7849 u47 47) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u91 Z1422 91),(R Z5535 u103 103),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2430,Z6577,Z2430,Z2430⟩,⟨(R Z3179 u64 64),Z7196,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4508 u102 102),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1712,(R (R Z5650 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2667,Z6812,Z2667,Z2667⟩,⟨Z3496,(R (R Z7361 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3531,Z7372,(R u1 Z14 1)⟩,⟨Z970,(R Z4522 u103 103),Z970,Z970⟩,⟨Z1741,(R (R Z5659 u102 102) u103 103),Z1741,Z1741⟩,⟨Z2677,Z6833,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z202 65),Z3739,(R Z7535 u110 110),(R u65 Z202 65)⟩,⟨Z1123,(R (R Z5118 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1981,Z5852,Z1981,Z1981⟩,⟨(R u53 Z2761 53),Z6946,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z436,Z3884,(R Z7737 u110 110),Z436⟩,⟨(R Z1256 u27 27),Z5290,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2222,Z6234,Z2222,Z2222⟩,⟨(R u121 Z2934 121),Z7071,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4372 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1435,Z5560,Z1435,Z1435⟩,⟨(R Z2450 u79 79),Z6634,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7204,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7415,(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1814 u103 103),(R Z5692 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2704,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u78 Z256 78),Z3783,Z7586,(R u78 Z256 78)⟩,⟨Z1152,(R Z5136 u102 102),Z1152,Z1152⟩,⟨Z2038,Z5994,Z2038,Z2038⟩,⟨(R u53 Z2818 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4165,(R Z7783 u110 110),(R u4 Z551 4)⟩,⟨Z1300,(R (R Z5343 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u42 Z2255 42),(R (R Z6348 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7123,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4438 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1481,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1481,Z1481⟩,⟨Z2498,(R Z6678 u47 47),Z2498,Z2498⟩,⟨Z3317,Z7252,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3644,Z7462,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),Z4680,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1851 68),(R Z5720 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6905,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3826,(R (R Z7659 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1176,Z5227,Z1176,Z1176⟩,⟨Z2083,Z6077,Z2083,Z2083⟩,⟨(R Z2880 u64 64),Z7011,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4226,(R Z7805 u47 47),(R u68 Z589 68)⟩,⟨Z1331,(R Z5371 u103 103),Z1331,Z1331⟩,⟨(R Z2294 u106 106),(R Z6434 u110 110),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,(R (R Z7157 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z882,(R (R Z4456 u32 32) u96 96),Z882,Z882⟩,⟨(R u78 Z1532 78),(R (R Z5623 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2582,Z6719,Z2582,Z2582⟩,⟨Z3380,(R (R Z7277 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3696,(R (R Z7488 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1101,Z4731,Z1101,Z1101⟩,⟨(R u117 Z1914 117),(R Z5752 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z6925,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3861,Z7695,(R u68 Z379 68)⟩,⟨Z1211,(R Z5251 u102 102),Z1211,Z1211⟩,⟨(R u42 Z2154 42),Z6142,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z2911 u128 128),Z7038,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4272 u103 103),(R Z7834 u47 47),(R u78 Z681 78)⟩,⟨(R u91 Z1384 91),(R (R Z5518 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2350,(R Z6518 u110 110),Z2350,Z2350⟩,⟨(R (R Z3103 u123 123) u128 128),Z7182,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z916,(R Z4483 u102 102),Z916,Z916⟩,⟨Z1594,(R (R Z5639 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2634,(R (R Z6763 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3462,Z7299,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R Z7384 u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4532 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5673 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2684,Z6848,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z212 65),Z3756,(R (R Z7545 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1127,(R (R Z5122 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z1998 u47 47),Z5864,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2781 117),Z6957,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z3922 u32 32) u96 96),Z7749,(R u78 Z472 78)⟩,⟨(R u121 Z1271 121),Z5299,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R (R Z6290 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2942 121),Z7083,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4392,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1450,Z5572,Z1450,Z1450⟩,⟨Z2454,(R (R Z6650 u64 64) u128 128),Z2454,Z2454⟩,⟨(R Z3209 u110 110),Z7227,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3593,(R (R Z7433 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),Z4634,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,(R Z5696 u102 102),Z1818,Z1818⟩,⟨Z2709,Z6886,Z2709,Z2709⟩⟩,⟨⟨Z281,Z3789,(R (R Z7604 u64 64) u128 128),Z281⟩,⟨Z1157,(R Z5146 u103 103),Z1157,Z1157⟩,⟨Z2052,(R Z6014 u110 110),Z2052,Z2052⟩,⟨(R u53 Z2822 53),Z6996,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4174,(R Z7788 u47 47),(R u4 Z560 4)⟩,⟨Z1310,(R (R Z5347 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2273,Z6362,Z2273,Z2273⟩,⟨(R u121 Z2974 121),Z7131,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z811,(R (R Z4442 u32 32) u96 96),Z811,Z811⟩,⟨Z1496,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1496,Z1496⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6690 u47 47) u110 110),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3341,Z7260,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3674,Z7468,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z4688,Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5728 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6909,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3830,(R (R Z7672 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1180,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1180,Z1180⟩,⟨(R u121 Z2121 121),(R Z6085 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2891,(R Z7019 u47 47),Z2891,Z2891⟩⟩,⟨⟨Z599,Z4243,(R (R Z7811 u64 64) u128 128),Z599⟩,⟨Z1337,Z5405,Z1337,Z1337⟩,⟨(R Z2319 u47 47),Z6450,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3074 u64 64),(R (R Z7166 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z894,(R (R Z4460 u32 32) u96 96),Z894,Z894⟩,⟨(R u78 Z1543 78),(R (R Z5627 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2599,(R Z6728 u47 47),Z2599,Z2599⟩,⟨Z3413,(R (R Z7282 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3713,Z7506,(R u68 Z169 68)⟩,⟨Z1107,Z5065,Z1107,Z1107⟩,⟨Z1931,Z5794,Z1931,Z1931⟩,⟨(R u117 Z2749 117),(R Z6929 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3868,(R (R Z7704 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1221,(R Z5256 u102 102),Z1221,Z1221⟩,⟨(R u42 Z2161 42),(R Z6154 u110 110),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z2918 57),Z7045,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4291,(R (R (R Z7839 u64 64) u110 110) u128 128),(R u78 Z689 78)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5524 u102 102),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2356,Z6544,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7186,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z940,(R Z4492 u102 102),Z940,Z940⟩,⟨(R u65 Z1689 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6787,Z2649,Z2649⟩,⟨Z3471,(R Z7304 u47 47),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3548,(R (R Z7391 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4548 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,(R Z5680 u102 102),Z1787,Z1787⟩,⟨Z2693,(R Z6860 u47 47),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z219 65),Z3761,(R (R Z7561 u47 47) u110 110),(R u65 Z219 65)⟩,⟨Z1131,(R (R Z5126 u32 32) u96 96),Z1131,Z1131⟩,⟨(R Z2003 u47 47),Z5954,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2788 117),Z6965,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4138 u32 32) u96 96),Z7761,(R u15 Z500 15)⟩,⟨(R u121 Z1279 121),Z5305,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2240 u123 123),Z6318,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z2946,(R (R Z7094 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1471,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1471,Z1471⟩,⟨Z2472,(R Z6657 u110 110),Z2472,Z2472⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7234 u110 110),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3599,(R Z7449 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),Z4652,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),(R Z5700 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,Z6893,Z2715,Z2715⟩⟩,⟨⟨(R Z328 u79 79),Z3799,(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1162,Z5170,Z1162,Z1162⟩,⟨Z2073,Z6030,Z2073,Z2073⟩,⟨(R u117 Z2843 117),Z7002,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4186,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1319,(R (R Z5351 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2278,(R Z6386 u110 110),Z2278,Z2278⟩,⟨(R u121 Z2981 121),(R Z7141 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4447 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1500,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6702 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,(R (R Z7264 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3683,(R Z7475 u110 110),(R u4 Z155 4)⟩,⟨Z1082,Z4702,Z1082,Z1082⟩,⟨(R u68 Z1864 68),(R Z5738 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),(R Z6914 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3837,(R Z7679 u47 47),(R u68 Z365 68)⟩,⟨Z1186,(R (R Z5241 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2128 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2898,(R (R Z7026 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z633 78),Z4258,(R (R Z7817 u64 64) u128 128),(R u78 Z633 78)⟩,⟨(R u91 Z1368 91),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2334,Z6474,Z2334,Z2334⟩,⟨Z3092,(R (R Z7172 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z901,(R (R Z4464 u32 32) u96 96),Z901,Z901⟩,⟨(R Z1548 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2606,Z6740,Z2606,Z2606⟩,⟨Z3420,(R (R (R Z7289 u64 64) u110 110) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3721,Z7516,(R u68 Z173 68)⟩,⟨Z1114,(R (R Z5075 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1938,Z5821,Z1938,Z1938⟩,⟨Z2753,Z6936,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z418 65),Z3876,(R Z7715 u47 47),(R u65 Z418 65)⟩,⟨Z1231,(R Z5264 u103 103),Z1231,Z1231⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z7053,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4299,(R (R (R Z7845 u64 64) u110 110) u128 128),(R u78 Z699 78)⟩,⟨(R Z1418 u27 27),(R Z5530 u102 102),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u42 Z2365 42),(R (R Z6566 u64 64) u128 128),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7192,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 Z945 91),(R Z4500 u102 102),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u65 Z1700 65),(R (R Z5647 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u123 123),Z6795,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3491,Z7335,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R (R Z7397 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4600,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1793,(R Z5685 u102 102),Z1793,Z1793⟩,⟨Z2699,(R (R Z6873 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R Z250 u14 14),Z3776,(R Z7574 u110 110),(R Z250 u14 14)⟩,⟨Z1137,(R Z5131 u102 102),Z1137,Z1137⟩,⟨Z2033,Z5974,Z2033,Z2033⟩,⟨(R u53 Z2808 53),Z6974,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4142 u102 102),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u91 Z535 91)⟩,⟨Z1291,Z5312,Z1291,Z1291⟩,⟨(R u42 Z2245 42),(R Z6334 u110 110),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2950 57),(R Z7115 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R (R Z4428 u32 32) u96 96) u103 103),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1475,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1475,Z1475⟩,⟨(R (R Z2479 u47 47) u64 64),Z6666,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7242,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7457 u110 110),Z88⟩,⟨(R u117 Z1058 117),Z4668,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),(R Z5704 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),(R Z6898 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3806,(R (R Z7651 u64 64) u128 128),Z334⟩,⟨Z1166,(R (R Z5195 u32 32) u96 96),Z1166,Z1166⟩,⟨(R (R Z2079 u102 102) u103 103),Z6054,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2865,(R Z7006 u47 47),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z581 68),(R Z4208 u102 102),Z7801,(R u68 Z581 68)⟩,⟨Z1326,(R Z5359 u102 102),Z1326,Z1326⟩,⟨(R Z2290 u106 106),Z6412,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3002 57),Z7147,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4452 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1518,(R (R Z5619 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2560,(R (R Z6710 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3373,(R Z7268 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3689,(R (R Z7483 u47 47) u110 110),(R u68 Z161 68)⟩,⟨Z1092,Z4714,Z1092,Z1092⟩,⟨(R u53 Z1879 53),(R Z5748 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6921,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3854,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1198,(R (R Z5245 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u42 Z2145 42),Z6114,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2907 u128 128),(R (R (R Z7033 u64 64) u110 110) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z645,(R (R Z4264 u32 32) u96 96),(R (R (R Z7829 u64 64) u110 110) u128 128),Z645⟩,⟨(R u91 Z1375 91),(R (R Z5514 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2345 u110 110),(R (R Z6491 u64 64) u128 128),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3099 u123 123) u128 128),Z7178,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z911,(R (R Z4472 u102 102) u103 103),Z911,Z911⟩,⟨(R u15 Z1569 15),(R (R Z5635 u32 32) u96 96),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2610,(R (R Z6747 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3427,Z7295,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3733,Z7526,(R u1 Z180 1)⟩,⟨Z1118,(R Z5103 u102 102),Z1118,Z1118⟩,⟨Z1947,Z5837,Z1947,Z1947⟩,⟨(R u53 Z2757 53),Z6941,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3880,(R (R Z7726 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1235,Z5283,Z1235,Z1235⟩,⟨Z2216,(R Z6222 u47 47),Z2216,Z2216⟩,⟨(R u57 Z2929 57),(R Z7064 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4310,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),(R (R u78 Z703 78) u110 110)⟩,⟨(R u91 Z1423 91),(R Z5538 u103 103),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2433,(R (R Z6600 u64 64) u128 128),Z2433,Z2433⟩,⟨(R Z3180 u64 64),Z7197,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z956,(R Z4510 u102 102),Z956,Z956⟩,⟨(R u42 Z1720 42),(R (R Z5651 u32 32) u96 96),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2668,Z6821,Z2668,Z2668⟩,⟨Z3498,Z7365,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R Z7373 u110 110),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z4524 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5660 u102 102) u103 103),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2680,(R Z6836 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z206 65),Z3741,(R (R Z7538 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1124,(R (R Z5119 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1984,Z5855,Z1984,Z1984⟩,⟨(R u53 Z2762 53),Z6949,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z440,Z3885,(R Z7738 u47 47),Z440⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5291,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,⟨(R u121 Z2939 121),Z7072,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4374 u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1436,Z5562,Z1436,Z1436⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6638 u110 110),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3206 u128 128),Z7205,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,(R (R Z7422 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z4612,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,(R Z5693 u102 102),Z1815,Z1815⟩,⟨Z2705,(R (R Z6883 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z262 78),Z3784,(R (R Z7587 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1153,(R Z5137 u102 102),Z1153,Z1153⟩,⟨Z2039,Z6000,Z2039,Z2039⟩,⟨(R u53 Z2819 53),Z6982,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4166,(R Z7784 u47 47),(R u4 Z554 4)⟩,⟨Z1302,(R (R Z5344 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u42 Z2256 42),Z6350,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z2955 57),(R Z7124 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4439 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1485,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1485,Z1485⟩,⟨(R (R Z2501 u110 110) u128 128),Z6682,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3331,(R Z7253 u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3649,Z7463,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),Z4682,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),(R Z5721 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6906,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3827,Z7661,(R u4 Z345 4)⟩,⟨Z1177,Z5229,Z1177,Z1177⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6078,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2881 u64 64),(R Z7012 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4228,Z7806,(R u68 Z590 68)⟩,⟨Z1334,Z5382,Z1334,Z1334⟩,⟨Z2295,Z6442,Z2295,Z2295⟩,⟨Z3061,(R Z7160 u47 47),Z3061,Z3061⟩⟩,⟨⟨Z885,(R (R Z4457 u32 32) u96 96),Z885,Z885⟩,⟨Z1533,(R (R Z5624 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2584,Z6725,Z2584,Z2584⟩,⟨Z3382,(R Z7279 u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3707,(R (R Z7500 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1103,Z4732,Z1103,Z1103⟩,⟨(R u117 Z1917 117),Z5790,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6926,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z384,Z3862,(R (R Z7696 u64 64) u128 128),Z384⟩,⟨Z1212,(R Z5252 u102 102),Z1212,Z1212⟩,⟨(R u42 Z2157 42),Z6145,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2914 57),Z7042,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4280,(R (R Z7836 u64 64) u128 128),(R u78 Z683 78)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5519 u32 32) u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2351,(R (R Z6532 u64 64) u128 128),Z2351,Z2351⟩,⟨Z3105,Z7183,Z3105,Z3105⟩⟩,⟨⟨Z917,(R Z4484 u102 102),Z917,Z917⟩,⟨(R u91 Z1597 91),(R (R Z5640 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2635,(R Z6775 u110 110),Z2635,Z2635⟩,⟨Z3464,Z7301,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,Z7386,(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z4534 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,(R Z5674 u102 102),Z1765,Z1765⟩,⟨Z2689,Z6850,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z213 65),Z3758,(R (R Z7551 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1128,(R (R Z5123 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2000,Z5866,Z2000,Z2000⟩,⟨(R u117 Z2783 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z3923 u32 32) u96 96),(R (R Z7753 u64 64) u128 128),(R u78 Z478 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5300,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2236 u123 123),Z6294,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 Z2943 121),Z7085,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4406,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1452,Z5575,Z1452,Z1452⟩,⟨Z2465,(R (R Z6652 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3211,Z7229,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3594,Z7434,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z4638,Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R Z5697 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2710,Z6889,Z2710,Z2710⟩⟩,⟨⟨(R u15 Z290 15),Z3791,(R (R Z7611 u64 64) u128 128),(R u15 Z290 15)⟩,⟨Z1158,Z5157,Z1158,Z1158⟩,⟨Z2053,Z6022,Z2053,Z2053⟩,⟨(R u117 Z2833 117),(R Z6997 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4178,(R (R Z7790 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1313,(R (R Z5348 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2274,Z6364,Z2274,Z2274⟩,⟨(R u121 Z2976 121),Z7132,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4444 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1497,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1497,Z1497⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6694 u110 110),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3351,(R Z7261 u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3675,Z7469,(R u4 Z152 4)⟩,⟨Z1078,Z4696,Z1078,Z1078⟩,⟨(R u68 Z1860 68),(R Z5730 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6910,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3831,(R Z7674 u110 110),(R u4 Z352 4)⟩,⟨Z1181,(R (R Z5238 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2123 121),(R Z6086 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,(R (R Z7021 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z615 15),Z4248,(R (R Z7812 u47 47) u110 110),(R u15 Z615 15)⟩,⟨Z1338,Z5414,Z1338,Z1338⟩,⟨Z2320,Z6463,Z2320,Z2320⟩,⟨(R Z3075 u64 64),(R (R Z7167 u47 47) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z895,(R (R Z4461 u32 32) u96 96),Z895,Z895⟩,⟨Z1544,(R (R Z5628 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2600,(R (R Z6730 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3415,(R Z7283 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3716,(R Z7508 u110 110),(R u68 Z170 68)⟩,⟨Z1108,Z5068,Z1108,Z1108⟩,⟨Z1933,Z5809,Z1933,Z1933⟩,⟨(R u117 Z2750 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,Z7707,(R u1 Z398 1)⟩,⟨Z1224,(R Z5259 u103 103),Z1224,Z1224⟩,⟨(R u42 Z2162 42),(R (R Z6166 u64 64) u128 128),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z2919 57),Z7048,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4294,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u78 Z690 78)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5525 u102 102),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u42 Z2359 42),Z6546,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7187 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4494 u102 102),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1692 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u123 123),(R Z6789 u110 110),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3472,(R (R Z7306 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R (R Z7392 u47 47) u110 110),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z4552 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1788,(R Z5681 u102 102),Z1788,Z1788⟩,⟨Z2694,(R (R Z6862 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z225,Z3762,(R (R (R Z7563 u64 64) u110 110) u128 128),Z225⟩,⟨Z1132,(R (R Z5127 u102 102) u103 103),Z1132,Z1132⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨(R Z2805 u102 102),(R Z6967 u110 110),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4139 u32 32) u96 96),(R (R Z7762 u64 64) u128 128),(R u15 Z506 15)⟩,⟨(R u121 Z1280 121),Z5306,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2241 u123 123),Z6322,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2947 57),Z7097,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R (R Z4424 u32 32) u96 96) u102 102),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1472,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1472,Z1472⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6658 u110 110),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7235 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3601,(R (R Z7452 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),Z4656,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),(R Z5701 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2716,Z6895,Z2716,Z2716⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3800,(R Z7639 u110 110),(R (R Z329 u79 79) u103 103)⟩,⟨Z1163,Z5176,Z1163,Z1163⟩,⟨Z2076,Z6034,Z2076,Z2076⟩,⟨(R u117 Z2845 117),Z7003,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4202 u32 32) u96 96),(R (R Z7796 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1320,(R (R Z5352 u102 102) u103 103),Z1320,Z1320⟩,⟨Z2285,Z6394,Z2285,Z2285⟩,⟨(R Z2998 u106 106),(R (R Z7144 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4448 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1505,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,Z7265,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3684,(R (R Z7478 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1087,Z4703,Z1087,Z1087⟩,⟨Z1865,(R Z5742 u103 103),Z1865,Z1865⟩,⟨(R u117 Z2737 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3839,(R (R Z7681 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1189,(R (R Z5242 u32 32) u96 96),Z1189,Z1189⟩,⟨(R Z2131 u106 106),(R (R Z6100 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2901,(R Z7027 u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4261 u32 32) u96 96),(R (R Z7822 u64 64) u128 128),(R u78 Z634 78)⟩,⟨(R u91 Z1370 91),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2336,(R Z6478 u110 110),Z2336,Z2336⟩,⟨Z3093,Z7173,Z3093,Z3093⟩⟩,⟨⟨Z903,(R (R Z4466 u32 32) u96 96),Z903,Z903⟩,⟨Z1553,(R (R Z5632 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2607,Z6742,Z2607,Z2607⟩,⟨Z3422,(R Z7290 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3722,(R Z7518 u110 110),(R u68 Z174 68)⟩,⟨Z1115,(R Z5076 u102 102),Z1115,Z1115⟩,⟨Z1939,Z5826,Z1939,Z1939⟩,⟨(R u53 Z2754 53),Z6937,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3877,(R Z7720 u47 47),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),(R Z5266 u103 103),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2210 u47 47),Z6206,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2926 57),Z7056,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4302,(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5531 u102 102),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2372 u14 14),(R (R Z6567 u64 64) u128 128),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7193,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4504 u102 102),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1703 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u123 123),Z6800,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3493,(R Z7339 u110 110),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3568,Z7400,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z4602,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,(R Z5686 u102 102),Z1799,Z1799⟩,⟨Z2700,(R (R Z6877 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z251,Z3778,Z7576,Z251⟩,⟨Z1141,(R Z5132 u102 102),Z1141,Z1141⟩,⟨Z2034,Z5978,Z2034,Z2034⟩,⟨(R u53 Z2809 53),Z6976,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4144 u102 102),(R (R Z7768 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1293,(R (R Z5327 u32 32) u96 96),Z1293,Z1293⟩,⟨(R u42 Z2246 42),(R Z6338 u47 47),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z2951 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z758,(R (R Z4433 u32 32) u96 96),Z758,Z758⟩,⟨Z1476,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1476,Z1476⟩,⟨Z2485,(R (R Z6670 u64 64) u128 128),Z2485,Z2485⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7245 u47 47),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3633,(R Z7458 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),Z4672,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),(R Z5707 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3808,Z7655,(R u4 Z335 4)⟩,⟨Z1169,Z5202,Z1169,Z1169⟩,⟨(R (R Z2080 u102 102) u103 103),Z6062,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2866,(R (R Z7008 u64 64) u128 128),Z2866,Z2866⟩⟩,⟨⟨(R u68 Z583 68),Z4222,(R (R Z7802 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1327,(R Z5361 u102 102),Z1327,Z1327⟩,⟨(R Z2291 u106 106),Z6422,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3010 57),(R Z7149 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z859,(R (R Z4453 u32 32) u96 96),Z859,Z859⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5620 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2573,(R (R Z6712 u64 64) u128 128),Z2573,Z2573⟩,⟨Z3375,(R (R Z7271 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3690,(R Z7484 u110 110),(R u68 Z162 68)⟩,⟨Z1093,Z4718,Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R Z5749 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z6922,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3858,(R (R Z7687 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R (R Z5246 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2147 42),Z6126,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2908,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z651 u79 79),(R Z4265 u102 102),(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z651 u79 79)⟩,⟨(R u91 Z1378 91),(R (R Z5515 u32 32) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2346 u110 110),(R (R Z6492 u64 64) u128 128),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3100 u123 123) u128 128),Z7179,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z913,(R Z4478 u102 102),Z913,Z913⟩,⟨(R u15 Z1573 15),(R (R Z5636 u32 32) u96 96),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2611,Z6756,Z2611,Z2611⟩,⟨Z3428,Z7296,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3735,(R Z7527 u110 110),(R u1 Z181 1)⟩,⟨Z1119,Z5111,Z1119,Z1119⟩,⟨Z1948,Z5838,Z1948,Z1948⟩,⟨(R u53 Z2758 53),(R Z6942 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3881,(R (R Z7727 u47 47) u110 110),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5286,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z6226,Z2217,Z2217⟩,⟨(R u121 Z2931 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4311,(R (R (R Z7851 u64 64) u110 110) u128 128),(R (R u78 Z704 78) u110 110)⟩,⟨(R u91 Z1424 91),(R Z5540 u103 103),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2439,(R (R Z6626 u64 64) u128 128),Z2439,Z2439⟩,⟨(R Z3181 u64 64),(R Z7198 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4512 u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u42 Z1726 42),(R (R Z5652 u32 32) u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2671,Z6823,Z2671,Z2671⟩,⟨Z3505,(R Z7367 u47 47),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3536,(R (R Z7376 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R Z4530 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1762 u106 106),(R (R Z5661 u102 102) u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,(R (R Z6838 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z207 65),Z3743,Z7540,(R u65 Z207 65)⟩,⟨Z1125,(R (R Z5120 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1990,Z5858,Z1990,Z1990⟩,⟨(R u53 Z2763 53),Z6952,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3886,(R (R Z7740 u64 64) u128 128),(R Z461 u14 14)⟩,⟨(R u121 Z1268 121),Z5294,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,(R Z6278 u110 110),Z2228,Z2228⟩,⟨(R u121 Z2940 121),Z7073,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4375 u102 102),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1446 u96 96),Z5564,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6642 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7220,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7428,(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z4616,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1816 u103 103),(R Z5694 u102 102),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2706,Z6884,Z2706,Z2706⟩⟩,⟨⟨(R u78 Z268 78),Z3786,(R (R Z7596 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1154,(R Z5141 u103 103),Z1154,Z1154⟩,⟨Z2044,Z6002,Z2044,Z2044⟩,⟨(R u53 Z2820 53),(R Z6989 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4170,(R (R Z7786 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1305,(R (R Z5345 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u42 Z2258 42),Z6354,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7127 u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4440 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1487,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1487,Z1487⟩,⟨(R Z2502 u110 110),(R (R Z6686 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3337,(R (R Z7256 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3651,(R Z7464 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z4683,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),(R Z5722 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2727 53),Z6907,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3828,(R Z7663 u110 110),(R u4 Z346 4)⟩,⟨Z1178,Z5233,Z1178,Z1178⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6081,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2882,(R Z7013 u47 47),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z592 68),Z4232,(R (R Z7807 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1335,Z5384,Z1335,Z1335⟩,⟨(R Z2316 u47 47),(R (R Z6446 u64 64) u128 128),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3072,(R (R Z7162 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z888,(R (R Z4458 u32 32) u96 96),Z888,Z888⟩,⟨(R u78 Z1534 78),(R (R Z5625 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2585,Z6726,Z2585,Z2585⟩,⟨Z3385,(R Z7280 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3710,Z7501,(R u68 Z167 68)⟩,⟨Z1104,(R (R Z5060 u32 32) u96 96),Z1104,Z1104⟩,⟨(R (R Z1919 u102 102) u103 103),Z5791,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2747 117),Z6927,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3863,(R Z7701 u110 110),(R u1 Z389 1)⟩,⟨Z1215,(R Z5253 u102 102),Z1215,Z1215⟩,⟨(R u42 Z2158 42),Z6146,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 Z2916 57),Z7043,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4288,(R (R Z7837 u47 47) u110 110),(R u78 Z684 78)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5520 u32 32) u96 96),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u42 Z2353 42),Z6538,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7184 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z924,(R Z4488 u102 102),Z924,Z924⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5641 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2639,Z6781,Z2639,Z2639⟩,⟨Z3465,Z7302,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R (R Z7387 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z4536 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1776,(R Z5675 u102 102),Z1776,Z1776⟩,⟨Z2691,(R (R Z6855 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z214 65),Z3759,(R (R Z7556 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1129,(R (R Z5124 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2001 u47 47),Z5869,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2784 117),Z6963,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4126,Z7754,(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5303,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2238 u123 123),Z6298,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2944 121),Z7087,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4414,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1469,Z5582,Z1469,Z1469⟩,⟨Z2467,Z6653,Z2467,Z2467⟩,⟨(R (R Z3232 u47 47) u64 64),Z7230,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3595,(R Z7441 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),Z4642,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R Z5698 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2713,Z6891,Z2713,Z2713⟩⟩,⟨⟨(R u15 Z301 15),Z3793,(R (R Z7617 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1160,Z5161,Z1160,Z1160⟩,⟨Z2055,(R (R Z6026 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u117 Z2834 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4182,(R (R Z7791 u47 47) u110 110),(R u4 Z563 4)⟩,⟨Z1316,(R (R Z5349 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2275,Z6372,Z2275,Z2275⟩,⟨(R u121 Z2977 121),Z7135,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4445 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1498,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,(R Z7262 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3677,(R Z7470 u110 110),(R u4 Z153 4)⟩,⟨Z1079,Z4700,Z1079,Z1079⟩,⟨(R u68 Z1862 68),(R Z5733 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z6912,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3833,(R Z7675 u47 47),(R u4 Z353 4)⟩,⟨Z1182,(R (R Z5239 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6090 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,(R Z7023 u110 110),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z631 78),Z4250,(R (R (R Z7814 u64 64) u110 110) u128 128),(R u78 Z631 78)⟩,⟨Z1339,Z5416,Z1339,Z1339⟩,⟨(R Z2321 u47 47),Z6469,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3077 u64 64),(R (R (R Z7169 u64 64) u110 110) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z897,(R (R Z4462 u32 32) u96 96),Z897,Z897⟩,⟨(R u78 Z1545 78),(R (R Z5629 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2601,Z6734,Z2601,Z2601⟩,⟨Z3417,(R (R Z7286 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3718,Z7510,(R u68 Z171 68)⟩,⟨Z1110,Z5069,Z1110,Z1110⟩,⟨Z1935,Z5812,Z1935,Z1935⟩,⟨(R u117 Z2751 117),Z6934,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3874,(R Z7708 u110 110),(R u1 Z404 1)⟩,⟨(R Z1229 u96 96),(R Z5260 u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,(R (R Z6168 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z2920 57),(R Z7049 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4295,(R (R Z7842 u64 64) u128 128),(R u78 Z692 78)⟩,⟨Z1394,(R Z5526 u102 102),Z1394,Z1394⟩,⟨(R u42 Z2360 42),Z6564,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7190,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4496 u102 102),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1694 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u123 123),(R (R Z6792 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3488,(R (R Z7331 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R (R (R Z7394 u64 64) u110 110) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z4592,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,(R Z5683 u102 102),Z1789,Z1789⟩,⟨Z2697,(R (R Z6868 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z228,Z3763,(R (R Z7566 u64 64) u128 128),Z228⟩,⟨Z1134,(R Z5129 u102 102),Z1134,Z1134⟩,⟨Z2031,Z5966,Z2031,Z2031⟩,⟨Z2806,(R Z6968 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4140 u32 32) u96 96),(R (R Z7763 u47 47) u110 110),(R Z517 u27 27)⟩,⟨Z1288,Z5308,Z1288,Z1288⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨(R u57 Z2948 57),Z7109,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R (R Z4425 u32 32) u96 96) u103 103),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1473,(R (R (R Z5591 u32 32) u96 96) u102 102),Z1473,Z1473⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6661 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3237 u47 47),(R (R Z7237 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3603,Z7453,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),Z4658,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1833 4),(R Z5702 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2717,Z6896,Z2717,Z2717⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3801,Z7641,(R (R Z332 u79 79) u103 103)⟩,⟨Z1164,Z5183,Z1164,Z1164⟩,⟨(R (R Z2077 u102 102) u103 103),Z6042,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 Z2847 117),Z7004,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4204 u32 32) u96 96),Z7797,(R u68 Z577 68)⟩,⟨Z1322,(R Z5355 u102 102),Z1322,Z1322⟩,⟨Z2287,(R (R Z6398 u64 64) u128 128),Z2287,Z2287⟩,⟨(R u57 Z3000 57),Z7145,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4449 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1507,(R (R Z5617 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,Z7266,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3686,(R Z7479 u110 110),(R u68 Z159 68)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨Z1871,(R Z5745 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z6917,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3840,(R (R Z7682 u47 47) u110 110),(R u68 Z367 68)⟩,⟨Z1192,(R (R Z5243 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u42 Z2137 42),Z6102,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2904,(R (R Z7030 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4262 u32 32) u96 96),(R (R Z7826 u64 64) u128 128),(R u78 Z635 78)⟩,⟨(R u91 Z1372 91),(R (R Z5512 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2342 u110 110),(R (R Z6489 u64 64) u128 128),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3094,Z7176,Z3094,Z3094⟩⟩,⟨⟨Z905,(R (R Z4468 u32 32) u96 96),Z905,Z905⟩,⟨(R u15 Z1567 15),(R (R Z5633 u32 32) u96 96),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2608,Z6743,Z2608,Z2608⟩,⟨Z3424,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z175,Z3727,(R (R Z7521 u64 64) u128 128),Z175⟩,⟨Z1116,Z5083,Z1116,Z1116⟩,⟨Z1942,Z5828,Z1942,Z1942⟩,⟨(R u53 Z2755 53),Z6938,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3878,(R (R Z7722 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),Z5277,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2212 u47 47),Z6210,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2927 57),Z7060,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4303,(R (R Z7848 u64 64) u128 128),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1420 u32 32),(R Z5534 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2428,(R (R Z6568 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3158,Z7194,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z952 91),(R Z4506 u102 102),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1706,(R (R Z5649 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2666,(R (R Z6805 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3495,(R (R Z7342 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3582,Z7401,(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z4604,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,(R Z5688 u102 102),Z1805,Z1805⟩,⟨Z2701,(R (R Z6878 u47 47) u110 110),Z2701,Z2701⟩⟩,⟨⟨(R Z253 u14 14),Z3780,(R (R Z7577 u64 64) u128 128),(R Z253 u14 14)⟩,⟨Z1146,(R Z5133 u102 102),Z1146,Z1146⟩,⟨Z2035,Z5982,Z2035,Z2035⟩,⟨(R u53 Z2810 53),(R Z6978 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z546,Z4157,(R Z7773 u47 47),Z546⟩,⟨Z1296,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1296,Z1296⟩,⟨Z2248,Z6342,Z2248,Z2248⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7120,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4436 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1478,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1478,Z1478⟩,⟨Z2487,(R (R Z6672 u64 64) u128 128),Z2487,Z2487⟩,⟨(R (R Z3260 u123 123) u128 128),Z7246,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3641,(R (R Z7460 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z4674,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1838 4),(R Z5717 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2723 53),Z6901,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3809,(R Z7656 u110 110),(R u4 Z339 4)⟩,⟨Z1172,(R (R Z5222 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z2081 u103 103),Z6065,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2875,Z7009,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z586 68),Z4223,Z7803,(R u68 Z586 68)⟩,⟨Z1328,(R Z5362 u102 102),Z1328,Z1328⟩,⟨(R Z2292 u106 106),Z6425,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3011 57),(R (R Z7151 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z864,(R (R Z4454 u32 32) u96 96),Z864,Z864⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5621 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2576,Z6715,Z2576,Z2576⟩,⟨Z3376,(R Z7274 u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3691,(R (R (R Z7485 u64 64) u110 110) u128 128),(R u68 Z163 68)⟩,⟨Z1095,Z4727,Z1095,Z1095⟩,⟨(R u53 Z1888 53),(R Z5750 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),Z6923,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3859,Z7691,(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),(R (R Z5247 u102 102) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2149 42),Z6130,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z2909 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4267 u102 102),(R (R Z7832 u64 64) u128 128),(R u78 Z679 78)⟩,⟨(R u91 Z1379 91),(R (R Z5516 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2347,Z6494,Z2347,Z2347⟩,⟨(R (R Z3101 u123 123) u128 128),Z7180,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z914,(R Z4480 u102 102),Z914,Z914⟩,⟨(R u91 Z1590 91),(R (R Z5637 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2613,Z6758,Z2613,Z2613⟩,⟨Z3430,Z7297,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3737,(R Z7528 u47 47),(R u1 Z182 1)⟩,⟨Z1120,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1120,Z1120⟩,⟨Z1949,Z5842,Z1949,Z1949⟩,⟨(R u53 Z2759 53),(R Z6943 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3882,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),Z5287,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2219,(R (R Z6230 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 Z2932 121),Z7068,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4369 u32 32) u96 96),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u91 Z1429 91),Z5551,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2448 u103 103),(R (R Z6628 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3183,(R Z7199 u47 47),Z3183,Z3183⟩⟩,⟨⟨(R u91 Z961 91),(R Z4518 u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u42 Z1729 42),(R (R Z5656 u102 102) u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2674,(R Z6825 u110 110),Z2674,Z2674⟩,⟨Z3527,Z7368,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39286 ok39286)
