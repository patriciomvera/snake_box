import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36767 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 720654007852548110) (lf 90117)) (node (lf 99517413531813) (lf 1035953267547095140) (lf 7969786161343779700768) (lf 99517413531813)) (node (lf 1548473) (lf 8053702710) (lf 1548473) (lf 1548473)) (node (lf 15101321425) (lf 1022418280549646358) (lf 15101321425) (lf 15101321425))) (node (node (lf 1138699) (lf 3342673) (lf 828743699054936084) (lf 1138699)) (node (lf 26941055082509) (lf 10603839518) (lf 6789194543922755797030) (lf 26941055082509)) (node (lf 14027399365) (lf 125356808634426) (lf 14027399365) (lf 14027399365)) (node (lf 128108541542568) (lf 1022418281623388198) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013723795) (lf 3539325) (lf 999913476418306068) (lf 12013723795)) (node (lf 1482805) (lf 8412679162496524402732) (lf 999903583497863228) (lf 1482805)) (node (lf 123159329734856) (lf 1035945568885194836) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023669) (lf 1044959921408114758) (lf 2023669) (lf 2023669))) (node (node (lf 4093911053) (lf 8926167094) (lf 828752495148040218) (lf 4093911053)) (node (lf 94905178124558541550600218) (lf 9298194936729743179822) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287332425) (lf 9372081023002843512934) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436586065690684) (lf 7969714092754625363980) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1138823) (lf 3260721) (lf 990879888481452046) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 16912449541) (lf 990895282852429856) (lf 88859811120685952419553286)) (node (lf 8338874188302428700867) (lf 1144034160575987766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 138000520839194) (lf 811075) (lf 811075))) (node (node (lf 774698310208405636) (lf 3342681) (lf 7674566191972782178324) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 8265123216608507674654) (lf 999903582021468198) (lf 8707709976289488486564)) (node (lf 14698520779) (lf 1035940071327039564) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 1022431476434206768) (lf 1958125) (lf 1958125))) (node (node (lf 84023517438318590189256710) (lf 1134993975837704199) (lf 6125039690877872898070) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 139649520484396) (lf 999906882167013438) (lf 103915996995749)) (node (lf 14698569923) (lf 17046683732) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 127558584352872) (lf 2007157) (lf 2007157))) (node (node (lf 10551816850382935736334) (lf 963872580610506759) (lf 846777889042399258) (lf 10551816850382935736334)) (node (lf 68723570810925) (lf 102266661453876) (lf 68723570810925) (lf 68723570810925)) (node (lf 1794139) (lf 1022424876948422668) (lf 1794139) (lf 1794139)) (node (lf 17114587327) (lf 7010555458514021908492) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1613957) (lf 3359035) (lf 999895883829346318) (lf 1613957)) (node (lf 3825606697) (lf 9371720695450234617886) (lf 999913477223612448) (lf 3825606697)) (node (lf 1026932878448541828) (lf 918836583800078394) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 1022408385615937568) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 711647915559436422) (lf 3359079) (lf 990883187419037716) (lf 711647915559436422)) (node (lf 97318524477583) (lf 1144001175227400222) (lf 8560136023695180660784) (lf 97318524477583)) (node (lf 121510062301381) (lf 119852807913550) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 1044959920468590648) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 95666571755566) (lf 7010555464011580047382) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 11677384750) (lf 999917877820325958) (lf 9002857885867424645268)) (node (lf 12618104419557713788998) (lf 1135024762164019286) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817079) (lf 7010429357724455305228) (lf 8523817079) (lf 8523817079))) (node (node (lf 999903581552427150) (lf 119852807864327) (lf 120959432949786) (lf 999903581552427150)) (node (lf 34638576148527) (lf 98964100251700) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160135155916) (lf 1022424877082640398) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227913) (lf 990895281510252556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 7969885230639977381902) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 86867056181278) (lf 7010591500505180471332) (lf 3959791659)) (node (lf 1035945575395639430) (lf 12482936890) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 138003474546720) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715087) (lf 3506547) (lf 7010609506107596963860) (lf 10805715087)) (node (lf 1369121227842846736) (lf 1026915279751790636) (lf 999902483717783608) (lf 1369121227842846736)) (node (lf 43435743043599) (lf 1026943867054456910) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 972881979761164350) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 98961281417223) (lf 999907978994302998) (lf 14564139161)) (node (lf 66524279136309) (lf 11677630510) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 1026943868396666976) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164280) (lf 792710503452590092) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476967587) (lf 1026938371845161046) (lf 990882088712699936) (lf 11476967587)) (node (lf 17114325151) (lf 9371981916323250487348) (lf 17114325151) (lf 17114325151)) (node (lf 1008928926708973726) (lf 1022420479438716948) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211543) (lf 7010429358823966933006) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286727) (lf 3260709) (lf 846754799297970190) (lf 286727)) (node (lf 8412490009117514285188) (lf 125353252028516) (lf 6936804522011184791584) (lf 8412490009117514285188)) (node (lf 12416589985) (lf 119852807913526) (lf 12416589985) (lf 12416589985)) (node (lf 15101305049) (lf 1022425977131155478) (lf 15101305049) (lf 15101305049))) (node (node (lf 9597722763) (lf 3490133) (lf 972858889278275604) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 963857187447930910) (lf 999895885439959078) (lf 90673421238057828838834188)) (node (lf 15638077641) (lf 9298194943326812946490) (lf 15638077641) (lf 15638077641)) (node (lf 128108407095464) (lf 1022425978204897318) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3556941843) (lf 3441023) (lf 122060555845652) (lf 3556941843)) (node (lf 33538930286629) (lf 119858310889516) (lf 999906882032795708) (lf 33538930286629)) (node (lf 123159329702032) (lf 1144031961552699476) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007219) (lf 124809469624400) (lf 2007219) (lf 2007219))) (node (node (lf 18144022454295) (lf 1089590) (lf 828753594659684378) (lf 18144022454295)) (node (lf 1126004373065261234) (lf 139649654702126) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 66526963769369) (lf 1022395190134030348) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980484317) (lf 6789140486433576091660) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1597579) (lf 3424565) (lf 6936723447322287325198) (lf 1597579)) (node (lf 8486285992611741450374) (lf 17046741118) (lf 7969849211738563002400) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 1035953265466703926) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 124807723647002) (lf 1859747) (lf 1859747))) (node (node (lf 918828891648401540) (lf 3473755) (lf 8560009907512451268628) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 9371954882630858309662) (lf 6936804530807277813808) (lf 8707709976289488437388)) (node (lf 981896882577490058) (lf 117661435084876) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958115) (lf 138003474677808) (lf 1958115) (lf 1958115))) (node (node (lf 118207768879251) (lf 837764097616855084) (lf 7010483406417541988374) (lf 118207768879251)) (node (lf 103916265447573) (lf 810743594062610478) (lf 8560226103384309628990) (lf 103916265447573)) (node (lf 46734814781461) (lf 9371927891819419615318) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131061) (lf 6493893502061884063756) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282383) (lf 12482723847) (lf 120958627545114) (lf 105014166282383)) (node (lf 12685107381) (lf 9371864822732938641460) (lf 12685107381) (lf 12685107381)) (node (lf 12765696388194831515674) (lf 124809334849548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072801) (lf 999895883695128588) (lf 2072801) (lf 2072801)))) (node (node (node (lf 319495) (lf 3506491) (lf 7010609502809062080526) (lf 319495)) (node (lf 11879653543) (lf 783713201815928862) (lf 8560262115688654241824) (lf 11879653543)) (node (lf 56630687948871) (lf 963872580610670650) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1130504672277626912) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3506535) (lf 7674638249566820237332) (lf 1187857)) (node (lf 96218744414351) (lf 8264925065921484406828) (lf 7969876242132420296752) (lf 96218744414351)) (node (lf 130306155323533) (lf 139646433132622) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 1022425979681292348) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825475609) (lf 11677319173) (lf 7674674279463350894614) (lf 3825475609)) (node (lf 34638441930791) (lf 8264979110216524578862) (lf 122060556337232) (lf 34638441930791)) (node (lf 12618104419007622332438) (lf 9371954915616207143002) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800679) (lf 990873291277369356) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509830169) (lf 1105998) (lf 122059749982234) (lf 6509830169)) (node (lf 69823216705583) (lf 9371909858729212428340) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 124809334865934) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195149) (lf 990896381021896716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646727) (lf 3342663) (lf 990906276760911886) (lf 1646727)) (node (lf 11745468587) (lf 86869472100382) (lf 8560118002699601379364) (lf 11745468587)) (node (lf 5973286983) (lf 117660227125306) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1022408385884373028) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3408249) (lf 7969840197942238478356) (lf 11879456909)) (node (lf 11879686289) (lf 837764094328520748) (lf 999903583229427768) (lf 11879686289)) (node (lf 1712209) (lf 15301640270) (lf 1712209) (lf 1712209)) (node (lf 139654017630382) (lf 138003474792510) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6107389979) (lf 12080685108) (lf 122060555862038) (lf 6107389979)) (node (lf 66524279119897) (lf 8265105211006091182126) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571270) (lf 139653010145376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 936825693675929612) (lf 1024123) (lf 1024123))) (node (node (lf 12013887651) (lf 117655797940229) (lf 6936723457217891975200) (lf 12013887651)) (node (lf 140200551768223) (lf 1144013269855305780) (lf 140200551768223) (lf 140200551768223)) (node (lf 1843297) (lf 936830092997951508) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 990873291411587086) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 120955808727054) (lf 286739)) (node (lf 1368103) (lf 15436128358) (lf 990893083829141536) (lf 1368103)) (node (lf 855787295642878112) (lf 138546787287094) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101304993) (lf 124809334931478) (lf 15101304993) (lf 15101304993))) (node (node (lf 13624270987) (lf 3473751) (lf 6051252713483388846100) (lf 13624270987)) (node (lf 103915728511141) (lf 1134993975838146590) (lf 990893084231794726) (lf 103915728511141)) (node (lf 5302231115) (lf 1144016568390189114) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 1044959919260631078) (lf 892971) (lf 892971))) (node (node (lf 99516071190675) (lf 1089543) (lf 792716001010728982) (lf 99516071190675)) (node (lf 64325524299797) (lf 9298167914032467279916) (lf 999913479102660668) (lf 64325524299797)) (node (lf 6107603027) (lf 15033172052) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 122060287008856) (lf 2023603) (lf 2023603))) (node (node (lf 34636831121431) (lf 138546787041285) (lf 122056931065882) (lf 34636831121431)) (node (lf 1548349) (lf 98961281433652) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297449857048) (lf 1022405085738827788) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089087) (lf 7969732107153134878732) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 7969741115451901263886) (lf 7158066364012550996100)) (node (lf 1384489) (lf 139646903238776) (lf 7969876233336327274528) (lf 1384489)) (node (lf 97926681115943860034904068) (lf 126451891093558) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280612) (lf 124809065988122) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43433863667727) (lf 3375457) (lf 7010501419716539875348) (lf 43433863667727)) (node (lf 34637904994319) (lf 9298185920734395400222) (lf 8560118009296671146032) (lf 34637904994319)) (node (lf 12249124497688531386380) (lf 125358016593996) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859787) (lf 1022421581366280248) (lf 1859787) (lf 1859787))) (node (node (lf 7895918115861830975622) (lf 1026915281966759980) (lf 999887088273063958) (lf 7895918115861830975622)) (node (lf 134702591025301) (lf 9297969756748374245422) (lf 7969885260326791331908) (lf 134702591025301)) (node (lf 12544182333624451366932) (lf 9371954913417183887446) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564565) (lf 999877191997177868) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218043535) (lf 1144016568860000314) (lf 972880879511109658) (lf 122606218043535)) (node (lf 139100906021045) (lf 98964100202548) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126021967399051474) (lf 1022399588314824718) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293443) (lf 7674674273965792755724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3350935) (lf 999902480899211278) (lf 1368199)) (node (lf 12416524453) (lf 95668115193886) (lf 6789194542823244169252) (lf 12416524453)) (node (lf 98531217821735768226848774) (lf 12482887738) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 1130511269347491872) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3359083) (lf 6936804515414115024916) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 810742496564248620) (lf 8560226095687728234544) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 1035945568885194830) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 1022435875286089788) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780631) (lf 1144009971319816197) (lf 7969840199041750106134) (lf 10805780631)) (node (lf 30239992635415) (lf 9371783754641110941742) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653084887) (lf 9298185953719744233562) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 5903633720499123699724) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829777) (lf 125353251864660) (lf 14899970074) (lf 10805829777)) (node (lf 69823216672799) (lf 9371927873127721943092) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862871) (lf 1022399588717477908) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 990910674673270796) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646725) (lf 3408207) (lf 5903633724897170210836) (lf 1646725)) (node (lf 11745452195) (lf 7896044219945569435678) (lf 7969840206738331500580) (lf 11745452195)) (node (lf 7047028805) (lf 8265123232001670463546) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 1022421580024102948) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027202705) (lf 3187075) (lf 7674701299961603538964) (lf 14027202705)) (node (lf 3959857203) (lf 9297996777246626889772) (lf 990910677626060856) (lf 3959857203)) (node (lf 53331750412361) (lf 126451891093582) (lf 53331750412361) (lf 53331750412361)) (node (lf 958515) (lf 1022431477776384068) (lf 958515) (lf 958515))) (node (node (lf 2214813717) (lf 1135006071070359604) (lf 828750296124751898) (lf 2214813717)) (node (lf 11511308765289616048152) (lf 119858445107246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061472918) (lf 9298194966416557129828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 1044912086343434252) (lf 2072827) (lf 2072827))) (node (node (lf 55528894308389) (lf 14630821978) (lf 990883188224344096) (lf 55528894308389)) (node (lf 1564861) (lf 12482723894) (lf 1564861) (lf 1564861)) (node (lf 193520556703776) (lf 138003474448404) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440925) (lf 6493929531958414721038) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 6936696425724523053070) (lf 1138821)) (node (lf 56628540203047) (lf 983045) (lf 7231970441589584003104) (lf 56628540203047)) (node (lf 13624713411) (lf 117655797940278) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 124805307432986) (lf 15101206689) (lf 15101206689))) (node (node (lf 81000834017446539126980612) (lf 3211609) (lf 6936696429023057936404) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 8412679154799943008286) (lf 7969840207837843128358) (lf 103915460010125)) (node (lf 5302214723) (lf 1026932871938031692) (lf 5302214723) (lf 5302214723)) (node (lf 811083) (lf 1022421580829409328) (lf 811083) (lf 811083))) (node (node (lf 98966248267908) (lf 10604290078) (lf 936831191234068502) (lf 98966248267908)) (node (lf 93091568007182266614972436) (lf 126455380754476) (lf 8560262131081817030716) (lf 93091568007182266614972436)) (node (lf 5839151123) (lf 15435874388) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 14899970147) (lf 1859795) (lf 1859795))) (node (node (lf 34636696870927) (lf 139647037456438) (lf 936845484885409818) (lf 34636696870927)) (node (lf 4094124077) (lf 12080037940) (lf 4094124077) (lf 4094124077)) (node (lf 123159866687640) (lf 828739303894351884) (lf 123159866687640) (lf 123159866687640)) (node (lf 1720444884832075838) (lf 7674593209172499939340) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 565253) (lf 3227961) (lf 7010555459613533536270) (lf 565253)) (node (lf 7046766631) (lf 7895981169550786134046) (lf 990900780410650656) (lf 7046766631)) (node (lf 125907840344261) (lf 17046683702) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644037) (lf 15235530778) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81605370723245044590043142) (lf 3490145) (lf 6494001592850987663380) (lf 81605370723245044590043142)) (node (lf 91277957943849737030778894) (lf 10604183582) (lf 7674692308155511570480) (lf 91277957943849737030778894)) (node (lf 114912724082829) (lf 13691191372) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 1022435875017654328) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1253401) (lf 94566926450732) (lf 7674593214670058078230) (lf 1253401)) (node (lf 9002857885867424759972) (lf 95662746550318) (lf 8560226106682844512324) (lf 9002857885867424759972)) (node (lf 12544308436063486509076) (lf 126458199326806) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980549813) (lf 6124985642184786214924) (lf 16980549813) (lf 16980549813))) (node (node (lf 999887088878010510) (lf 13690830855) (lf 936853181466918938) (lf 999887088878010510)) (node (lf 16980091053) (lf 1008905279020630068) (lf 16980091053) (lf 16980091053)) (node (lf 123709890977997) (lf 1022408384407977998) (lf 123709890977997) (lf 123709890977997)) (node (lf 3514795) (lf 7231970430594467725324) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3227973) (lf 990896381156114446) (lf 335889)) (node (lf 15637881001) (lf 810734797969588254) (lf 990888686051000356) (lf 15637881001)) (node (lf 963880284776317062) (lf 963872580610719802) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 135805324288167) (lf 1022435873407041568) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 3482023) (lf 7969822183543728963604) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 810742498980167724) (lf 7231970454783723536440) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 1144031961552699470) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 1044959920737026108) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 98959670804485) (lf 7969849206241004863510) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 1144009971320078382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 138553095848026) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 990874390789013516) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 138546787287045) (lf 6493992592248802672672) (lf 2617548835)) (node (lf 12819325087) (lf 1026919679140855860) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099679) (lf 1022408384810631188) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 6124985643284297842702) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384601) (lf 3178833) (lf 720657306387431444) (lf 1384601)) (node (lf 12550758539) (lf 9371783745845017919518) (lf 990896382632509476) (lf 12550758539)) (node (lf 13490512069) (lf 9371927876426256826426) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757233557544) (lf 124809335046180) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5570224147) (lf 3416479) (lf 999906879348441108) (lf 5570224147)) (node (lf 12148170899) (lf 918828890037256236) (lf 7305766440476973973564) (lf 12148170899)) (node (lf 12396644407632502259728) (lf 17046683726) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 1044959921273897028) (lf 811091) (lf 811091))) (node (node (lf 4093861909) (lf 102258474139653) (lf 972865486348091418) (lf 4093861909)) (node (lf 1531963) (lf 9298167915131978907694) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 139653278580836) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 6936696424625011425292) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 15033171973) (lf 7010555469509138186272) (lf 88255274414891845003001860)) (node (lf 12819243169) (lf 112158239719478) (lf 12819243169) (lf 12819243169)) (node (lf 123710025212065) (lf 1022405086409916438) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522847) (lf 7674521152677973508110) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 747675606019424270) (lf 155653)) (node (lf 125905692598437) (lf 1035953267681312868) (lf 990888685782564896) (lf 125905692598437)) (node (lf 12685025441) (lf 138546787237942) (lf 12685025441) (lf 12685025441)) (node (lf 123710025113761) (lf 1022420479572934678) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1006739467) (lf 3375445) (lf 846758097832853524) (lf 1006739467)) (node (lf 33538393350157) (lf 86869472296990) (lf 6936768496512700645414) (lf 33538393350157)) (node (lf 14564270277) (lf 1026922977675739194) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1022420480646676518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161207443) (lf 3359103) (lf 990910675210141716) (lf 14161207443)) (node (lf 33538930286643) (lf 117659287601196) (lf 8560145037491505184828) (lf 33538930286643)) (node (lf 1008921229187940496) (lf 14362001492) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056437) (lf 1022435876628267088) (lf 2056437) (lf 2056437))) (node (node (lf 4093812749) (lf 119852807667717) (lf 846766893925957658) (lf 4093812749)) (node (lf 94905178115550791936065562) (lf 9371981913024715604014) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769429) (lf 16912449656) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347516) (lf 990879888347234316) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1204359) (lf 3309873) (lf 999887087736193038) (lf 1204359)) (node (lf 127005338443943) (lf 16912523388) (lf 999902482107170848) (lf 127005338443943)) (node (lf 1613893) (lf 15033172022) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 124806918242330) (lf 1876195) (lf 1876195))) (node (node (lf 918813498284261508) (lf 3359067) (lf 7969714097152671875092) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 119857371365406) (lf 999907980068044838) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 13690896460) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 936845487771353136) (lf 1941731) (lf 1941731))) (node (node (lf 84023517546404981246148614) (lf 783720902088310828) (lf 6493974572352735019030) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 1135001672419835948) (lf 999907981678657598) (lf 103915996995733)) (node (lf 14698569875) (lf 139646433427540) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 5534662810227242549260) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357582479) (lf 1026922978548154426) (lf 855785088431357978) (lf 88521357582479)) (node (lf 8389107765) (lf 9297996781644673400884) (lf 8389107765) (lf 8389107765)) (node (lf 1558312547387064394) (lf 1022425976460066828) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 9408965512754617893054) (lf 7674638245168773726220) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3391803) (lf 6936804512115580141582) (lf 1105927)) (node (lf 7046832169) (lf 6641611579735509680158) (lf 8560226086891635212320) (lf 7046832169)) (node (lf 1026932878649892996) (lf 7896125300132025040954) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8707908163813707907236) (lf 1022413883174158368) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 783705509597364358) (lf 3408231) (lf 6789194534027151147028) (lf 783705509597364358)) (node (lf 105015240155279) (lf 9372080983420424912926) (lf 990896383437815856) (lf 105015240155279)) (node (lf 130306155323589) (lf 688206) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 855787289937690684) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797333) (lf 837765197128482862) (lf 990888685111476246) (lf 2214797333)) (node (lf 34638441930803) (lf 95665565122606) (lf 990910679236673616) (lf 34638441930803)) (node (lf 12618104419557713788950) (lf 1144031961552978006) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 638981) (lf 120959567183898) (lf 1318945)) (node (lf 34638576148511) (lf 1135006070466052148) (lf 34638576148511) (lf 34638576148511)) (node (lf 138553499295962) (lf 1022425976594284558) (lf 138553499295962) (lf 138553499295962)) (node (lf 3260681) (lf 999902480764993548) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3211591) (lf 990900779202691086) (lf 1187975)) (node (lf 3959808043) (lf 963857187447685150) (lf 7231952429390097743908) (lf 3959808043)) (node (lf 1646665) (lf 102262635135034) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 124809469231136) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456911) (lf 3539315) (lf 7231970434992514236436) (lf 11879456911)) (node (lf 1369121227708629008) (lf 11543167020) (lf 8560136028093227171896) (lf 1369121227708629008)) (node (lf 12322920481182758551622) (lf 1035951066443415630) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718439) (lf 1022435875420307518) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969822190145161576596) (lf 98964972666932) (lf 990906277297782806) (lf 7969822190145161576596)) (node (lf 66524279136297) (lf 95665565368366) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976533143) (lf 126458870415456) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466033208) (lf 828739301008424972) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 999889287967440928) (lf 12013838499)) (node (lf 105015911243935) (lf 12080578612) (lf 105015911243935) (lf 105015911243935)) (node (lf 9371954918371161194654) (lf 1022421578950361108) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3227927) (lf 7231790287708884205582) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 855761998686928910) (lf 155659)) (node (lf 8412526037914533249156) (lf 125352379449351) (lf 7010591498306157215776) (lf 8412526037914533249156)) (node (lf 1515697) (lf 123151745450038) (lf 1515697) (lf 1515697)) (node (lf 123709890961569) (lf 1022431474689376278) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476770955) (lf 3359063) (lf 120956211380244) (lf 11476770955)) (node (lf 97318390292621) (lf 1008893184392724510) (lf 8560081975002093977638) (lf 97318390292621)) (node (lf 15638143177) (lf 12483231802) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 1022435873809694758) (lf 909421) (lf 909421))) (node (node (lf 3556974613) (lf 3473791) (lf 1044956069761974292) (lf 3556974613)) (node (lf 33538930286613) (lf 9298140892434703007788) (lf 990900782289698876) (lf 33538930286613)) (node (lf 1008921229187940496) (lf 14630469716) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056439) (lf 1044959922079203408) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454287) (lf 442375) (lf 846767993437601818) (lf 18144022454287)) (node (lf 1126004373065261226) (lf 1144009971320422446) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 103971162662587912732344344) (lf 1022398488668962828) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980484285) (lf 6936714439023520940044) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1335443) (lf 3522869) (lf 7010510423617259749390) (lf 1335443)) (node (lf 1035920284480454790) (lf 17046683655) (lf 990896382364074016) (lf 1035920284480454790)) (node (lf 97926090784102505085681668) (lf 15301640246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 124807857881114) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3490139) (lf 6493992585651732906004) (lf 1171471)) (node (lf 1433647) (lf 8486529181489698734110) (lf 7231952435987167510576) (lf 1433647)) (node (lf 1679437) (lf 8412724216084984234060) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 124809469362224) (lf 2056431) (lf 2056431))) (node (node (lf 118208171548823) (lf 918828890909671468) (lf 7674566193072293806102) (lf 118208171548823)) (node (lf 134702859493557) (lf 6862999539014284247086) (lf 990910678028714046) (lf 134702859493557)) (node (lf 48933972254741) (lf 8412724221582542372950) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 6936615359831718608908) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326799) (lf 12483354682) (lf 122058139172890) (lf 122606352326799)) (node (lf 12685107373) (lf 98961684283444) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350227) (lf 138003474382860) (lf 122610379350227) (lf 122610379350227)) (node (lf 17047716064) (lf 6936804511016068513804) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 581639) (lf 3522875) (lf 7674692289463813898254) (lf 581639)) (node (lf 12416524455) (lf 783713202218582046) (lf 122060555943968) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 981886979388588090) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1022420480244023328) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140973581) (lf 3211625) (lf 7969786154746709934100) (lf 1140973581)) (node (lf 105015105872015) (lf 9371729710346070769708) (lf 8560172052492199690288) (lf 105015105872015)) (node (lf 130306960629957) (lf 981902372551442510) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 936852083230507068) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959257) (lf 11678031918) (lf 990893083158052886) (lf 5972959257)) (node (lf 34638441930775) (lf 102266258800686) (lf 1044956073788506192) (lf 34638441930775)) (node (lf 122610110882003) (lf 8486529214475047567450) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 999880490532110348) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509830161) (lf 119855693643860) (lf 120960775290906) (lf 6509830161)) (node (lf 69823216705567) (lf 8265123228703135580212) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195735) (lf 138003474399246) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 999903580276637708) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187973) (lf 3375437) (lf 990910674807488526) (lf 1187973)) (node (lf 11611234467) (lf 1134993975837900830) (lf 7010609514903689986084) (lf 11611234467)) (node (lf 7047028807) (lf 963872582892437562) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 1022413883442593828) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940557) (lf 3424633) (lf 990895282047123476) (lf 14026940557)) (node (lf 797232803100295312) (lf 8043618180232095678508) (lf 990899682509619256) (lf 797232803100295312)) (node (lf 44535523156041) (lf 125352379449422) (lf 44535523156041) (lf 44535523156041)) (node (lf 974965) (lf 122058542178366) (lf 974965) (lf 974965))) (node (node (lf 50031738740763) (lf 12080021511) (lf 1044957169407819798) (lf 50031738740763)) (node (lf 11511025036863824265240) (lf 117659421818926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8191327264458147414166) (lf 9372081019704308629600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 972854491231764492) (lf 1040507) (lf 1040507))) (node (node (lf 8338730055520019054755) (lf 117656804851798) (lf 7010510433512864399392) (lf 8338730055520019054755)) (node (lf 1144019321196232862) (lf 9372080995515052818484) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332287299617) (lf 1022431474555158548) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244315) (lf 675618011176157198) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 122055320354830) (lf 548883)) (node (lf 30239724216359) (lf 15435874311) (lf 999900283083882528) (lf 30239724216359)) (node (lf 1597507) (lf 139646433132598) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 124809469149206) (lf 15101272273) (lf 15101272273))) (node (node (lf 909820592747806859) (lf 3490135) (lf 6125039689778361270292) (lf 909820592747806859)) (node (lf 97318390243469) (lf 1144001175227105310) (lf 8560118003799113007142) (lf 97318390243469)) (node (lf 5167996995) (lf 9372080998813587701818) (lf 5167996995) (lf 5167996995)) (node (lf 909411) (lf 1022418282294476848) (lf 909411) (lf 909411))) (node (node (lf 83572884127876) (lf 86865042718725) (lf 828744798566563862) (lf 83572884127876)) (node (lf 64324987297813) (lf 9371954890327439704108) (lf 8560226102284798001212) (lf 64324987297813)) (node (lf 5704933443) (lf 1144037459110920276) (lf 5704933443) (lf 5704933443)) (node (lf 2056419) (lf 124809469689944) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121423) (lf 138547391594550) (lf 828759092217905178) (lf 34636831121423)) (node (lf 33539064504365) (lf 98961684086836) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622509721) (lf 1022407284762116108) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884832141422) (lf 990882087370522636) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 106501) (lf 3522871) (lf 990883187016384526) (lf 106501)) (node (lf 2751782949) (lf 1144052852743716988) (lf 990899680899006496) (lf 2751782949)) (node (lf 112713432342723) (lf 1144040757645852726) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 14764761114) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81604190059559036492267526) (lf 3408225) (lf 7231862348601457147924) (lf 81604190059559036492267526)) (node (lf 34637770743823) (lf 9371972897029367824414) (lf 7010609521500759752752) (lf 34637770743823)) (node (lf 12249124496039062568972) (lf 1026932873280389196) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859755) (lf 882806688678707256) (lf 1859755) (lf 1859755))) (node (node (lf 963853893275631750) (lf 11543085061) (lf 999889287296352278) (lf 963853893275631750)) (node (lf 103915996881045) (lf 9371756733043346669614) (lf 999907982081310788) (lf 103915996881045)) (node (lf 12544308436063486623764) (lf 8486529212276024311894) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564533) (lf 666609712409772044) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365592727) (lf 1026932874152804428) (lf 120958896013338) (lf 122608365592727)) (node (lf 139100906021037) (lf 1135006070466002996) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126021967399051466) (lf 124804099424270) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326211) (lf 990893082486964236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1630343) (lf 3547567) (lf 7231979438893234110478) (lf 1630343)) (node (lf 15637749925) (lf 783713204634501150) (lf 6936768495413189017636) (lf 15637749925)) (node (lf 118210990497987) (lf 102262635085882) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777095) (lf 1022425977802244128) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 3391851) (lf 7010591491709087449108) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 8043591158634331406380) (lf 990910677089189936) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 14362001486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 124809335242812) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393367) (lf 1144009971790233646) (lf 990895282181341206) (lf 12416393367)) (node (lf 34638307581975) (lf 112161863598126) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 9371972930014716657754) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 6124994649384040972300) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813471) (lf 1089620) (lf 127558113624090) (lf 15100813471)) (node (lf 69823216607263) (lf 123157382692916) (lf 69823216607263) (lf 69823216607263)) (node (lf 123710025162911) (lf 124804502077460) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326223) (lf 122060555780108) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253521) (lf 3440975) (lf 6789077440436839301140) (lf 1253521)) (node (lf 12550791339) (lf 8264979101420431556638) (lf 999902482375606308) (lf 12550791339)) (node (lf 5973352521) (lf 8412697184591615311930) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738601) (lf 1022424878559035428) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1204243) (lf 3219847) (lf 990896381558767636) (lf 1204243)) (node (lf 3959873587) (lf 9371783753541599313964) (lf 999917876880801848) (lf 3959873587)) (node (lf 53331750412305) (lf 1135033558256894030) (lf 53331750412305) (lf 53331750412305)) (node (lf 974947) (lf 1022435875822960708) (lf 974947) (lf 974947))) (node (node (lf 2214813709) (lf 1144013269854748677) (lf 846764694902669338) (lf 2214813709)) (node (lf 12416622761) (lf 981880384332185646) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 9371981942711529554020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 6125039685380314759180) (lf 2089211) (lf 2089211))) (node (node (lf 55528894341157) (lf 14630838362) (lf 8560036935707285307424) (lf 55528894341157)) (node (lf 12819308721) (lf 102262634922038) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401054597152) (lf 124809469132820) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408159) (lf 6936651389728249266190) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 7010483402019495477262) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1089656) (lf 7305757417884556427296) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 1135024762163740726) (lf 14161584323) (lf 14161584323)) (node (lf 8302034753247350751392) (lf 124805575901210) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112709673787531) (lf 3227993) (lf 7010483405318030360596) (lf 112709673787531)) (node (lf 130303739076749) (lf 117658348077086) (lf 999902482509824038) (lf 130303739076749)) (node (lf 6107553867) (lf 1035940071326990412) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 1022424879364341808) (lf 811051) (lf 811051))) (node (node (lf 1237015) (lf 10603446279) (lf 972859988789903382) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 9371981911925203976236) (lf 122060556173372) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 1135033558256894036) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 15235530972) (lf 1859763) (lf 1859763))) (node (node (lf 34636696838159) (lf 102263507501114) (lf 972874282441244698) (lf 34636696838159)) (node (lf 68723570860077) (lf 1144013269854765108) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311374549144) (lf 1022418279878557708) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529086) (lf 990883186882166796) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1155205) (lf 3277113) (lf 7674638246268285353998) (lf 1155205)) (node (lf 3288670245) (lf 8412490003615593103390) (lf 999907979665391648) (lf 3288670245)) (node (lf 918844288368394372) (lf 138546787582006) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644005) (lf 127558583386138) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 96217938927759) (lf 3514795) (lf 6789149498030877360148) (lf 96217938927759)) (node (lf 97318524510375) (lf 138549069316126) (lf 7969840213335401267248) (lf 97318524510375)) (node (lf 121509793849541) (lf 138552156323916) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 120958627897400) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 1135001673023848492) (lf 990883187553255446) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 95663149203502) (lf 8560262135479863541828) (lf 9002857885867424759956)) (node (lf 1761367) (lf 14362280022) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 6493920523659648335884) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581619609750) (lf 112159112495180) (lf 972881979022753818) (lf 999903581619609750)) (node (lf 139100905971885) (lf 1026919677798547508) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103322218715) (lf 1022413881966198798) (lf 139103322218715) (lf 139103322218715)) (node (lf 3383707) (lf 7305757406889440149516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3260741) (lf 999903580410855438) (lf 598033)) (node (lf 8560118009301034123428) (lf 98966650126366) (lf 999895885305741348) (lf 8560118009301034123428)) (node (lf 1035937878814244998) (lf 981886979388637242) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608413863) (lf 1130522264463933472) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 3359091) (lf 990893083023835156) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 9297969755648862617644) (lf 7674692312553558081592) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1035947767908483150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1022424880303865918) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877013) (lf 98964972421172) (lf 990896381692985366) (lf 14563877013)) (node (lf 1515577) (lf 963865983540953134) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 139652607492186) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440164409) (lf 999881590043754508) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2885984291) (lf 138547391594580) (lf 6789140497428692369440) (lf 2885984291)) (node (lf 17114325179) (lf 9371972909123995729972) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612319) (lf 1022413882368851988) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277077) (lf 6493920524759159963662) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646745) (lf 3211601) (lf 738671705165348884) (lf 1646745)) (node (lf 6862972516324592599178) (lf 112160789856286) (lf 999903581887250468) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 123157785346106) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 124809469263908) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10134659219) (lf 3441021) (lf 990900779605344276) (lf 10134659219)) (node (lf 12550824099) (lf 11543363628) (lf 7674701321951836094524) (lf 12550824099)) (node (lf 12396644407632368042000) (lf 138546787582030) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811059) (lf 1022435875957178438) (lf 811059) (lf 811059))) (node (node (lf 4093861901) (lf 102263507337270) (lf 120957016735770) (lf 4093861901)) (node (lf 34638710399003) (lf 125356003328046) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106603545) (lf 15436021862) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436586065756268) (lf 7010483400919983849484) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88255274414894044227608580) (lf 15033475168) (lf 7231916398394055458848) (lf 88255274414894044227608580)) (node (lf 1564849) (lf 5637783606) (lf 1564849) (lf 1564849)) (node (lf 123710025179345) (lf 1022407285433204758) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 7969669057857863204878) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 792711602964217870) (lf 286725)) (node (lf 125906229502117) (lf 15301910628) (lf 999895885037305888) (lf 125906229502117)) (node (lf 1548465) (lf 139646433083446) (lf 1548465) (lf 1548465)) (node (lf 15101321377) (lf 1022421579084578838) (lf 15101321377) (lf 15101321377))) (node (node (lf 1812045835) (lf 3391829) (lf 855765297221812244) (lf 1812045835)) (node (lf 33538124849165) (lf 1134993975838097438) (lf 7231916401692590342182) (lf 33538124849165)) (node (lf 15638012101) (lf 9371972912422530613306) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 1022421580158320678) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 945853788350218387) (lf 3383707) (lf 999917874464882708) (lf 945853788350218387)) (node (lf 31339638579221) (lf 8265123224305089069100) (lf 7969876248729490063420) (lf 31339638579221)) (node (lf 114912656949392) (lf 117655797940308) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007267) (lf 120960238510160) (lf 2007267) (lf 2007267))) (node (node (lf 1279055281267048460) (lf 125353251864630) (lf 120957285203994) (lf 1279055281267048460)) (node (lf 94905178124557991190806554) (lf 11677925422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426865737) (lf 17046683768) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549853) (lf 999887087601975308) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1204363) (lf 3375413) (lf 7305649321597894688782) (lf 1204363)) (node (lf 127005338427555) (lf 16912449543) (lf 8560136014899087638560) (lf 127005338427555)) (node (lf 55530505150531) (lf 1135030259721961526) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892579) (lf 124807186710554) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 990879888884105236) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 123155906297886) (lf 990906278371524646) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 112158239785036) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 1022435874480783408) (lf 1941707) (lf 1941707))) (node (node (lf 84023517546408279848181766) (lf 810742499852582956) (lf 6789122477532624715798) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 1144008871808794668) (lf 990906279982137406) (lf 99517816152213)) (node (lf 48933972369477) (lf 119861129461846) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131109) (lf 5903597691702104670220) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282391) (lf 12482723845) (lf 936849882931986458) (lf 105014166282391)) (node (lf 8389107757) (lf 9371783757939645825076) (lf 8389107757) (lf 8389107757)) (node (lf 1558312547387064346) (lf 1022431474018287628) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2089213) (lf 7969786150348663422988) (lf 2089213) (lf 2089213)))) (node (node (node (lf 122887) (lf 3440955) (lf 7305739393590442262542) (lf 122887)) (node (lf 7046897705) (lf 783713200205316126) (lf 990910676015448096) (lf 7046897705)) (node (lf 1630279) (lf 112162668904506) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 1130500274231050272) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 783713206245908614) (lf 3424615) (lf 6936768486617095995412) (lf 783713206245908614)) (node (lf 131403519221903) (lf 783720896786710572) (lf 999903582692556848) (lf 131403519221903)) (node (lf 114912724033677) (lf 8053751886) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 1022421581634715708) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410069) (lf 837765192095219719) (lf 999895884366217238) (lf 3825410069)) (node (lf 31339772796967) (lf 1135002771930923054) (lf 999917878491414608) (lf 31339772796967)) (node (lf 103367511405016791359471638) (lf 123159932829786) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 7674512144379207122956) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830175) (lf 1089614) (lf 972891874627551258) (lf 6509830175)) (node (lf 69823216705591) (lf 1144013269855010868) (lf 69823216705591) (lf 69823216705591)) (node (lf 1135030266232520908) (lf 1022431474152505358) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293449) (lf 8560136003903971360780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253511) (lf 3227975) (lf 999907978457432078) (lf 1253511)) (node (lf 3959775267) (lf 1008893184392478750) (lf 7674674287159932289060) (lf 3959775267)) (node (lf 4899528773) (lf 1135009369000935482) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 1044959918857977888) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940559) (lf 3252619) (lf 7305757411287486660628) (lf 14026940559)) (node (lf 11879702701) (lf 1135001672419295276) (lf 7674701319752812838968) (lf 11879702701)) (node (lf 12322920481182758551566) (lf 15033172046) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 120959030550590) (lf 16040911023) (lf 16040911023))) (node (node (lf 3959676955) (lf 1026919680013271092) (lf 999913476552523798) (lf 3959676955)) (node (lf 66524279136281) (lf 1135002771931168814) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804653068439) (lf 15033368672) (lf 135804653068439) (lf 135804653068439)) (node (lf 113643491687329514818043960) (lf 846753699786342412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11476983971) (lf 14362386518) (lf 6494001599448057430048) (lf 11476983971)) (node (lf 140200551866543) (lf 138550545711156) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479582) (lf 1022424877485293588) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277079) (lf 7305577264003856629774) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 936826793187557390) (lf 286731)) (node (lf 8412526040113556504708) (lf 1144039658134208519) (lf 7674674284960909033504) (lf 8412526040113556504708)) (node (lf 1515681) (lf 688182) (lf 1515681) (lf 1515681)) (node (lf 15101305041) (lf 972859989528608790) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624254603) (lf 3408215) (lf 122055723008020) (lf 13624254603)) (node (lf 95119232770189) (lf 10603888670) (lf 6936804525309719674918) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 138550948364346) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893027) (lf 124809335062566) (lf 893027) (lf 893027))) (node (node (lf 5704687637) (lf 3506559) (lf 720658405899059222) (lf 5704687637)) (node (lf 31339638464533) (lf 9371927868729675431980) (lf 7969930291925018607676) (lf 31339638464533)) (node (lf 1728595) (lf 119854821228628) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 120960775381080) (lf 2023651) (lf 2023651))) (node (node (lf 34636831121435) (lf 1105974) (lf 855775192826560538) (lf 34636831121435)) (node (lf 1126003273486450858) (lf 9372080992216517935150) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 103972048106303450790821912) (lf 1022399588180606988) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980353213) (lf 7231862344203410636812) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597587) (lf 3408183) (lf 7231871352502177021966) (lf 1597587)) (node (lf 1035923583082487942) (lf 17046757502) (lf 999903581618815008) (lf 1035923583082487942)) (node (lf 97926681079912863791333380) (lf 1144039658134208566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 124808529051674) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 43432789811215) (lf 3539291) (lf 6789140490831622602772) (lf 43432789811215)) (node (lf 34637904994343) (lf 125354929586206) (lf 990893084902883376) (lf 34637904994343)) (node (lf 44535388872717) (lf 123158993305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 1044959919931719728) (lf 1958091) (lf 1958091))) (node (node (lf 118208171532435) (lf 94566926155820) (lf 7969714098252183502870) (lf 118208171532435)) (node (lf 101716973625493) (lf 8264952088618760306734) (lf 999917877283455038) (lf 101716973625493)) (node (lf 64327403610133) (lf 123159664394326) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 7010402336126691033100) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365609119) (lf 102263507845178) (lf 855787287454646298) (lf 122608365609119)) (node (lf 16980091067) (lf 963869282075787316) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350219) (lf 124809469067276) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 7010591487311040937996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3195197) (lf 7969840194643703595022) (lf 1171591)) (node (lf 15637749927) (lf 8043564129339985739806) (lf 1044956070567280672) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 1008908577555464250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 1022421579755667488) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731791) (lf 3309929) (lf 990888684977258516) (lf 2214731791)) (node (lf 131403384938639) (lf 810742494550982700) (lf 990906279042613296) (lf 131403384938639)) (node (lf 121509793800333) (lf 1008923970718318670) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 1022431477239513148) (lf 15906676909) (lf 15906676909))) (node (node (lf 5973155865) (lf 11678048302) (lf 7010609507207108591638) (lf 5973155865)) (node (lf 31339772698647) (lf 837765196256067630) (lf 122060556402776) (lf 31339772698647)) (node (lf 119311441748119) (lf 125358956118106) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 8559955859918876213260) (lf 8523800631) (lf 8523800631))) (node (node (lf 10625756950164884619280) (lf 123151745449989) (lf 122060286918682) (lf 10625756950164884619280)) (node (lf 34638307647519) (lf 119858847760436) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202833862875) (lf 124809469083662) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 990899679556829196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3440973) (lf 999917874062229518) (lf 1253509)) (node (lf 12550774955) (lf 1144001175226859550) (lf 7231970443788607258660) (lf 12550774955)) (node (lf 5436416069) (lf 9298122885732774887482) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498697) (lf 1022418281489170468) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879587985) (lf 3449251) (lf 999902481301864468) (lf 11879587985)) (node (lf 1466419) (lf 102266124582956) (lf 990906279579484216) (lf 1466419)) (node (lf 53331750412365) (lf 1144039658134208590) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 1044959920871243838) (lf 958563) (lf 958563))) (node (node (lf 50031738707979) (lf 12080701492) (lf 747685501624123418) (lf 50031738707979)) (node (lf 94300641405253634983526424) (lf 963865985822670894) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076798002144061571222) (lf 126459138850916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 120955674509324) (lf 1007707) (lf 1007707))) (node (node (lf 1351717) (lf 1026940570734198874) (lf 7231871362397781671968) (lf 1351717)) (node (lf 12819341497) (lf 102259816349750) (lf 12819341497) (lf 12819341497)) (node (lf 193520556769360) (lf 1022435872601735188) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277083) (lf 5903633721598635327502) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 6493974567954688507918) (lf 548899)) (node (lf 56628540153895) (lf 15436144742) (lf 8560118000500578123808) (lf 56628540153895)) (node (lf 4765294659) (lf 1035945568885194806) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 138003608682518) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1155085) (lf 3539287) (lf 6493974571253223391252) (lf 1155085)) (node (lf 103915728511117) (lf 8043744273325080887326) (lf 7010609516003201613862) (lf 103915728511117)) (node (lf 6107537483) (lf 963882476215320652) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 1022420481317765168) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 86865042718727) (lf 846759197344481302) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 125355869110316) (lf 990910677894496316) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 15301640276) (lf 5704933395) (lf 5704933395)) (node (lf 2056403) (lf 122060287205464) (lf 2056403) (lf 2056403))) (node (node (lf 17044242358287) (lf 138546787041287) (lf 846773490995822618) (lf 17044242358287)) (node (lf 4094124085) (lf 981883680853508148) (lf 4094124085) (lf 4094124085)) (node (lf 123159866687688) (lf 1022408384273760268) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093884496544902529086) (lf 999889286625263628) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 172037) (lf 3178809) (lf 999890386271125518) (lf 172037)) (node (lf 3288670247) (lf 774706000950558750) (lf 999906880153747488) (lf 3288670247)) (node (lf 125907571876035) (lf 983094) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132933) (lf 15235514394) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81605370651179753903570950) (lf 3440993) (lf 7674584206371291693076) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 126454441230366) (lf 7231970450385677025328) (lf 34637770711055)) (node (lf 12249124497688531337228) (lf 9371972922318135263308) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056363) (lf 1022424879901212728) (lf 2056363) (lf 2056363))) (node (node (lf 963857191877664902) (lf 11543814188) (lf 6936723451720333836310) (lf 963857191877664902)) (node (lf 134702322458773) (lf 837765192095285294) (lf 7969930296323065118788) (lf 134702322458773)) (node (lf 102762974708232082422267924) (lf 125358687682646) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852433461) (lf 5903624713299868942348) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592719) (lf 13690830853) (lf 122058407641114) (lf 122608365592719)) (node (lf 12685058221) (lf 1144013269854961716) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820241098) (lf 1022405085873045518) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3416479) (lf 999900281741705228) (lf 3416479) (lf 3416479)))) (node (node (node (lf 139271) (lf 3178821) (lf 7674701296663068655630) (lf 139271)) (node (lf 12416589993) (lf 9297942726354516951070) (lf 7674638258362913259556) (lf 12416589993)) (node (lf 127008023060679) (lf 1135009369000886330) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777063) (lf 1022431475360464928) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473613) (lf 3457387) (lf 7231952420594004721684) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 8264952087519248678956) (lf 122060556075056) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 117655797940302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 138003474776124) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 1144009971319816199) (lf 8560136009401529499670) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 981880382318821422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 126458467762266) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 6936651388628737638412) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813457) (lf 1106004) (lf 127558247841818) (lf 15100813457)) (node (lf 11732412989545260630046) (lf 9298167918430513791028) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202833862815) (lf 1022405086275698708) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178773) (lf 5903624714399380570126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384593) (lf 3457359) (lf 6936651393026784149524) (lf 1384593)) (node (lf 11745452171) (lf 102265185058846) (lf 8560136017098110894116) (lf 11745452171)) (node (lf 7047094345) (lf 119859250413626) (lf 7047094345) (lf 7047094345)) (node (lf 13282128667113555558440) (lf 936838889090973732) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1543675923) (lf 3375485) (lf 999903580813508628) (lf 1543675923)) (node (lf 12550840499) (lf 8412634126500250615852) (lf 122060556140600) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 983118) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 124809335308356) (lf 974931) (lf 974931))) (node (node (lf 4093911067) (lf 1144013270325116980) (lf 855771894291628058) (lf 4093911067)) (node (lf 12416622745) (lf 9371927869829187059758) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 15301804132) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 6493974566855176880140) (lf 2056411) (lf 2056411))) (node (node (lf 88253503491431971867082756) (lf 119855693889626) (lf 6789194540624220913696) (lf 88253503491431971867082756)) (node (lf 12819308705) (lf 1135009369000722486) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212121) (lf 1044959918052671508) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440927) (lf 7010438366023221690382) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 7674566188674247294990) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 983047) (lf 7674692299359418548256) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 1008926169741606966) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 124805710135322) (lf 827491) (lf 827491))) (node (node (lf 112711552835723) (lf 3277145) (lf 7231844334202947633172) (lf 112711552835723)) (node (lf 130304812884109) (lf 963857189729648670) (lf 7674701309857208188966) (lf 130304812884109)) (node (lf 5302214667) (lf 13690847308) (lf 5302214667) (lf 5302214667)) (node (lf 614443) (lf 1022425978875985968) (lf 614443) (lf 614443))) (node (node (lf 47832447049751) (lf 10604306462) (lf 120956345597974) (lf 47832447049751)) (node (lf 101716973740197) (lf 11543707692) (lf 1044957171957956668) (lf 101716973740197)) (node (lf 14430134467) (lf 983124) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 16846143708) (lf 1728691) (lf 1728691))) (node (node (lf 10551816850933027127318) (lf 102259816349703) (lf 120958090608666) (lf 10551816850933027127318)) (node (lf 8389107771) (lf 837768491972378676) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627905540248) (lf 1022420478901846028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783967) (lf 6789194529629104635916) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1220741) (lf 3309881) (lf 7969786151448175050766) (lf 1220741)) (node (lf 3825541157) (lf 94568603549726) (lf 7969930276531855818784) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 139646433427510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 1022407286104293408) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 96217938911371) (lf 3424613) (lf 7010510426915794632724) (lf 96217938911371)) (node (lf 97318524510351) (lf 139648580960286) (lf 990895283926171696) (lf 97318524510351)) (node (lf 112713566560397) (lf 139651667968076) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 124809335210040) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797335) (lf 1144008872278605868) (lf 999890386807996438) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 981880382318624814) (lf 122060556238916) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 138552827412566) (lf 48934106488855) (lf 48934106488855)) (node (lf 138554908639412) (lf 6789068428839538032652) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 999903581619609742) (lf 1135019265209892940) (lf 120959030247450) (lf 999903581619609742)) (node (lf 1135011022429913260) (lf 1035926877187506228) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103053766861) (lf 1022418280012775438) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178761) (lf 7674692288364302270476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335897) (lf 3293509) (lf 7305793436785970806798) (lf 335897)) (node (lf 1400875) (lf 9297969747952281223198) (lf 8560081973902582349860) (lf 1400875)) (node (lf 8486466154191170060422) (lf 1008908577555513402) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 120957017284640) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219409) (lf 3391859) (lf 999900282278576148) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 9371756731943835041836) (lf 7969840217733447778360) (lf 11215841098488869093392)) (node (lf 8707854109071898083468) (lf 14630469710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 1022425979815510078) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416458905) (lf 837768495663366196) (lf 999903580947726358) (lf 12416458905)) (node (lf 31339772813353) (lf 981880382318870574) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976631447) (lf 1135026961187274842) (lf 122609976631447) (lf 122609976631447)) (node (lf 66527500640313) (lf 720652908340920332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422871587) (lf 138546787287047) (lf 6936714450018637217824) (lf 3422871587)) (node (lf 12819226783) (lf 126455917625396) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 1130500273425743892) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326229) (lf 6789068429939049660430) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646761) (lf 3244369) (lf 747678904554307604) (lf 1646761)) (node (lf 1417261) (lf 981871586225799198) (lf 990899681167441956) (lf 1417261)) (node (lf 14564270279) (lf 9298167921729048674362) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659625) (lf 1044959919126413348) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12013707411) (lf 3473789) (lf 7969930269934786052116) (lf 12013707411)) (node (lf 12550824083) (lf 11543412780) (lf 7969849227131725791292) (lf 12550824083)) (node (lf 123709085556937) (lf 139646433427534) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 124809335324742) (lf 679987) (lf 679987))) (node (node (lf 2214764557) (lf 112159112134710) (lf 122056528363546) (lf 2214764557)) (node (lf 94905178124558541550665770) (lf 9371972905825460846638) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 138553901154406) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050675347516) (lf 7305631306099873546252) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565667) (lf 15033171975) (lf 7305703374689027883040) (lf 125905692565667)) (node (lf 1564833) (lf 119852807864374) (lf 1564833) (lf 1564833)) (node (lf 15101321433) (lf 1022408384944848918) (lf 15101321433) (lf 15101321433)) (node (lf 3211553) (lf 990874390923231246) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 828740400520052750) (lf 548869)) (node (lf 6641602578041397330052) (lf 15301927012) (lf 8560081971703559094304) (lf 6641602578041397330052)) (node (lf 1548449) (lf 117653516222518) (lf 1548449) (lf 1548449)) (node (lf 123709890961617) (lf 1022424877619511318) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1812062219) (lf 3424597) (lf 936830091722440724) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 1144001175227056158) (lf 990888686185218086) (lf 90673421238059478307651596)) (node (lf 14564335817) (lf 126456320278586) (lf 14564335817) (lf 14564335817)) (node (lf 128108541313192) (lf 1022424878693253158) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1220629) (lf 3408255) (lf 8560262109091584475156) (lf 1220629)) (node (lf 33538661834773) (lf 8412697176895033917484) (lf 990899682778054716) (lf 33538661834773)) (node (lf 123159329734800) (lf 1135024762163740756) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007251) (lf 124809335406672) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 442373) (lf 792724797103849498) (lf 1302559)) (node (lf 9224227824150620029098) (lf 138550143057966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769417) (lf 139654889193596) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549821) (lf 8560009903114404757516) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1335435) (lf 3391797) (lf 7674584203072756809742) (lf 1335435)) (node (lf 783718705347707014) (lf 16912539772) (lf 7674701306558673305632) (lf 783718705347707014)) (node (lf 55531042054213) (lf 1144037459110920246) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 124807320944666) (lf 1859779) (lf 1859779))) (node (node (lf 918828891447050372) (lf 3440987) (lf 999887088138846228) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 9298167906335885885470) (lf 990910676418101286) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 8486466156383682871372) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 124809335144496) (lf 1941675) (lf 1941675))) (node (node (lf 84023517546408279781031942) (lf 94566925910060) (lf 6936696430122569564182) (lf 84023517546408279781031942)) (node (lf 103916265447589) (lf 9372080991117006307372) (lf 999913479236878398) (lf 103916265447589)) (node (lf 48933972369429) (lf 981902374564741206) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131093) (lf 6124958620587021942796) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326807) (lf 12483338298) (lf 972878680487821338) (lf 122606352326807)) (node (lf 11658900734477227950124) (lf 112162266251316) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1558312547386998810) (lf 1022435872064864268) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2089185) (lf 990888684440387596) (lf 2089185) (lf 2089185)))) (node (node (node (lf 188423) (lf 3473723) (lf 7674674275065304383502) (lf 188423)) (node (lf 11342766245) (lf 6862972508620426952734) (lf 999917875270189088) (lf 11342766245)) (node (lf 47834057990211) (lf 102260219166778) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003074083391570215076) (lf 1022418281220735008) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 783713206178758790) (lf 3457383) (lf 7010555462912068419604) (lf 783713206178758790)) (node (lf 105015105904807) (lf 6862972516317008347180) (lf 7674728336952530599984) (lf 105015105904807)) (node (lf 121510062301325) (lf 138546787287118) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 1022424880169648188) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 1035923580733145134) (lf 6936804516513626652694) (lf 5972893717)) (node (lf 31339772796951) (lf 837765193437495342) (lf 8560262142076933308496) (lf 31339772796951)) (node (lf 12618104419557713690646) (lf 9298167939321234718810) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147447) (lf 7969660049559096819724) (lf 8121147447) (lf 8121147447))) (node (node (lf 53328528793625) (lf 638983) (lf 120960238354458) (lf 53328528793625)) (node (lf 34638576082975) (lf 117659824472116) (lf 34638576082975) (lf 34638576082975)) (node (lf 138553297944780) (lf 1022435872199081998) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326217) (lf 7674701295563557027852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384583) (lf 3260743) (lf 8560181040999756775438) (lf 1384583)) (node (lf 3959775243) (lf 10603642910) (lf 990893084097576996) (lf 3959775243)) (node (lf 5436416071) (lf 1144016568389894202) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1130531060557086752) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 3375481) (lf 7674692292762348781588) (lf 10805715085)) (node (lf 11879686313) (lf 1144008871808253996) (lf 990896383974686776) (lf 11879686313)) (node (lf 12322920480632667160590) (lf 1135030259721961550) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718383) (lf 124809335259198) (lf 17114718383) (lf 17114718383))) (node (node (lf 6107160603) (lf 12080021509) (lf 990910675344359446) (lf 6107160603)) (node (lf 66524279119913) (lf 1144009971320127534) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 138553498501216) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496542763149099064) (lf 855760899175301132) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013854883) (lf 14362402902) (lf 6789149504627947126816) (lf 12013854883)) (node (lf 140200551866527) (lf 139650057355316) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621446814) (lf 1022425976996937748) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293463) (lf 7674512145478718750734) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 972855590743392270) (lf 548875)) (node (lf 8412526040113757855876) (lf 15435874309) (lf 7969822190140798730272) (lf 8412526040113757855876)) (node (lf 1450145) (lf 8053751862) (lf 1450145) (lf 1450145)) (node (lf 123709890896033) (lf 1022435872735952918) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11476787339) (lf 3424599) (lf 1044916484389945364) (lf 11476787339)) (node (lf 103915460059277) (lf 86869472346142) (lf 7674674288259443916838) (lf 103915460059277)) (node (lf 1663051) (lf 139650460008506) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 124809469280294) (lf 893003) (lf 893003))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 747680004065935382) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 123156845821996) (lf 990906279847919676) (lf 33538661720085)) (node (lf 5839167571) (lf 1144034160575987796) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 124809335472216) (lf 2023635) (lf 2023635))) (node (node (lf 18144022421519) (lf 8926462006) (lf 120957419438106) (lf 18144022421519)) (node (lf 1126004372998078634) (lf 837768490630168628) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 103972048137830297584074776) (lf 124803965206540) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9335178535360133824700) (lf 7674584201973245181964) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597603) (lf 3424567) (lf 7305658328797149446158) (lf 1597603)) (node (lf 1035923583015338118) (lf 138547391594616) (lf 7674728328156437577760) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 15435874358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 118753900298266) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 43433863553039) (lf 3318163) (lf 6936714443421567451156) (lf 43433863553039)) (node (lf 26941189316623) (lf 1026907584512950302) (lf 999900284157624368) (lf 26941189316623)) (node (lf 12249124497688531386436) (lf 9298167931624653324364) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958059) (lf 1022420481854636088) (lf 1958059) (lf 1958059))) (node (node (lf 711652314142883974) (lf 981879285692973100) (lf 990879889018322966) (lf 711652314142883974)) (node (lf 134702591025317) (lf 98967723868206) (lf 122060556189758) (lf 134702591025317)) (node (lf 12544308436063486623812) (lf 9298167937122211463254) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566517) (lf 7674485122781442850828) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014031999119) (lf 1135009369605242938) (lf 936852081955274778) (lf 105014031999119)) (node (lf 103916399665325) (lf 12080234548) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029675210) (lf 1044959917515800588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 7231952416195958210572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3309887) (lf 990895281644470286) (lf 1237127)) (node (lf 11879653541) (lf 8264925058224903012382) (lf 1044957170078908448) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 1026922976333381690) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 1022424878290599968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473615) (lf 3342697) (lf 999895884231999508) (lf 3288473615)) (node (lf 131404458745999) (lf 6862999537914772619308) (lf 999913478297354288) (lf 131404458745999)) (node (lf 130305886822541) (lf 1026938369496236110) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 972880880249536572) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 95666438078510) (lf 7674692293861860409366) (lf 10268893333)) (node (lf 34638307680295) (lf 9297996778346138517550) (lf 1044956074325377112) (lf 34638307680295)) (node (lf 122610110881991) (lf 1026940569861783642) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 675616911664529420) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829785) (lf 123151745449991) (lf 1044953867785797658) (lf 10805829785)) (node (lf 69823216672815) (lf 9298140896832749518900) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195679) (lf 1044959917650018318) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 990906276626694156) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3457357) (lf 675621309711040532) (lf 1384581)) (node (lf 11611234443) (lf 837756397344473118) (lf 7674692301558441803812) (lf 11611234443)) (node (lf 5973286981) (lf 9371909862027747311674) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 1022420480512458788) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027071633) (lf 3506553) (lf 8560136008302017871892) (lf 14027071633)) (node (lf 3691421747) (lf 837764096744439852) (lf 999913478834225208) (lf 3691421747)) (node (lf 44535523155985) (lf 15435874382) (lf 44535523155985) (lf 44535523155985)) (node (lf 958547) (lf 1022425980218163268) (lf 958547) (lf 958547))) (node (node (lf 85232590957989897410068490) (lf 98964972961844) (lf 792721498568917018) (lf 85232590957989897410068490)) (node (lf 11511308765289750265880) (lf 9371909855430677545006) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 1035953266674679908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 122055186137100) (lf 1007675) (lf 1007675))) (node (node (lf 55528357404707) (lf 1026940570868416602) (lf 7969741125347505913888) (lf 55528357404707)) (node (lf 12819341473) (lf 1008908577555300406) (lf 12819341473) (lf 12819341473)) (node (lf 193520556769312) (lf 124809334915092) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375389) (lf 6124994650483552600078) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 6789122473134578204686) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 1144040758250029158) (lf 7010609512704666730528) (lf 30239724199971)) (node (lf 13356277955) (lf 14362001462) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 1044959918186889238) (lf 15101272225) (lf 15101272225))) (node (node (lf 5167751181) (lf 3178841) (lf 6789122476433113088020) (lf 5167751181)) (node (lf 130304007577741) (lf 8265105202209998159902) (lf 7674692302657953431590) (lf 130304007577741)) (node (lf 5167996939) (lf 1008918473160114252) (lf 5167996939) (lf 5167996939)) (node (lf 909355) (lf 1130506872374657072) (lf 909355) (lf 909355))) (node (node (lf 98966046916740) (lf 10603446277) (lf 855766396733440022) (lf 98966046916740)) (node (lf 93091568025198314593337364) (lf 9371972904725949218860) (lf 999917877149237308) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 125352379449428) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 1044959922616074328) (lf 2056371) (lf 2056371))) (node (node (lf 34636696870935) (lf 139646903238710) (lf 855780690384781338) (lf 34636696870935)) (node (lf 68723570860085) (lf 1035926877187260468) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008925627905540248) (lf 1022413881831981068) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141374) (lf 7010510422517748121612) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 303109) (lf 3211577) (lf 6936768483318561112078) (lf 303109)) (node (lf 3825541159) (lf 6862963501421172195358) (lf 7674737335355692335136) (lf 3825541159)) (node (lf 125907840311491) (lf 16912449590) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 16846127130) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81605370723237347941498886) (lf 3473761) (lf 990882087907393556) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 1035914783767707678) (lf 7305757426680649449520) (lf 91277957943850287122169894)) (node (lf 121510062301387) (lf 126457528238156) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 1022425979412856888) (lf 1663147) (lf 1663147))) (node (node (lf 963857191810515078) (lf 11543085063) (lf 7305658333195195957270) (lf 963857191810515078)) (node (lf 6936804533563976614036) (lf 918829986595913774) (lf 999913479639531588) (lf 6936804533563976614036)) (node (lf 12544308434414017740820) (lf 1026938370838528086) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549861) (lf 6051198665889813790732) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771900802154638) (lf 13691297868) (lf 1044938474622779418) (lf 855771900802154638)) (node (lf 16980091061) (lf 981883680853753908) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331868874) (lf 1022407284896333838) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3449251) (lf 7010609501709550452748) (lf 3449251) (lf 3449251)))) (node (node (node (lf 204817) (lf 3195205) (lf 7969849201842958352398) (lf 204817)) (node (lf 15637815465) (lf 9371729702649489375262) (lf 7969786163542802956324) (lf 15637815465)) (node (lf 127008023044291) (lf 1144016568389845050) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 972865487086747680) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957261) (lf 3285391) (lf 7674674278363839266836) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 98967589650476) (lf 7010609525898806263864) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 1135024762163740750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 124809469460540) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 1144009971924451374) (lf 7674701301061115166742) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 11677581358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 14630715482) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 7010438364923710062604) (lf 17114783959) (lf 17114783959))) (node (node (lf 1008894837821472912) (lf 8926462036) (lf 6125057710773940551712) (lf 1008894837821472912)) (node (lf 12819325103) (lf 125356405981236) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612375) (lf 1022407285298987028) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 6051198666989325418510) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646737) (lf 3490127) (lf 7969669061156398088212) (lf 1646737)) (node (lf 12550758563) (lf 9297996769550045495326) (lf 7674701308757696561188) (lf 12550758563)) (node (lf 7047159881) (lf 9298140900131284402234) (lf 7047159881) (lf 7047159881)) (node (lf 13282196222757367775272) (lf 1022435873675477028) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1812127763) (lf 3391869) (lf 7305793440084505690132) (lf 1812127763)) (node (lf 12148170915) (lf 112161729380396) (lf 7231979464182001549372) (lf 12148170915)) (node (lf 12396576851988690042896) (lf 16912449614) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974899) (lf 124809469526084) (lf 974899) (lf 974899))) (node (node (lf 1812111373) (lf 1144013269854748679) (lf 936836688792256538) (lf 1812111373)) (node (lf 101716906541208) (lf 123156980039726) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 138553766936676) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 6789122472035066576908) (lf 2056379) (lf 2056379))) (node (node (lf 88255274378863047984037892) (lf 1144034161180262490) (lf 6936768493214165762080) (lf 88255274378863047984037892)) (node (lf 1564857) (lf 13690830902) (lf 1564857) (lf 1564857)) (node (lf 15101321437) (lf 124804636295190) (lf 15101321437) (lf 15101321437)) (node (lf 3490079) (lf 7305586271203111387150) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 7969714093854136991758) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1106040) (lf 7969840204539308245024) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 14630469686) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 124806381305882) (lf 843875) (lf 843875))) (node (node (lf 112711552868493) (lf 3293529) (lf 7305631310497920057364) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 9371909846634584522782) (lf 990896382766727206) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 1026932871938080844) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 936845486160740400) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84022336846697872777953286) (lf 1134993975837704197) (lf 122055857225750) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 138550008840236) (lf 7674728344649111994430) (lf 101716973740181)) (node (lf 14430134419) (lf 16912449620) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 127558584336488) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10551816850933027127310) (lf 102263507550266) (lf 122057602236442) (lf 10551816850933027127310)) (node (lf 4094074925) (lf 8043618184630142189620) (lf 4094074925) (lf 4094074925)) (node (lf 123159866572952) (lf 1022421578413490188) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114718431) (lf 6936768482219049484300) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1351813) (lf 3326265) (lf 990888684574605326) (lf 1351813)) (node (lf 7046766629) (lf 774706005379743774) (lf 990906277968871456) (lf 7046766629)) (node (lf 1026930679425286276) (lf 1144052852273938486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 1130493677161185312) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 6420178585566483398790) (lf 3457381) (lf 7674593213570546450452) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 1134993975838441502) (lf 999902483180912688) (lf 105015240155303)) (node (lf 121509793849485) (lf 117653516222542) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 124809469427768) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 95661135872007) (lf 6936768487716607623190) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 1008901980485500974) (lf 990910678565584966) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 139652339056726) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 6936642381429482881036) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843072142) (lf 117656804573262) (lf 122058541875226) (lf 8191210140627843072142)) (node (lf 1564735) (lf 12080283700) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 1022420479036063758) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211529) (lf 7969840193544191967244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598057) (lf 3342661) (lf 999906878945787918) (lf 598057)) (node (lf 3154485291) (lf 9371756724247253647390) (lf 6936804524210208047140) (lf 3154485291)) (node (lf 1035945575462789254) (lf 1026922976333430842) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 135805189808295) (lf 124809335013408) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731956877) (lf 3424627) (lf 8560117993903508357140) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 837764092583657516) (lf 990895284463042616) (lf 11215841098488869093392)) (node (lf 44535523106831) (lf 119854821228622) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 1022431477373730878) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 98961281417221) (lf 7305793441184017317910) (lf 14563942553)) (node (lf 31339772813337) (lf 1008901980485746734) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 125359358771296) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 747674506507796492) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11208532131) (lf 139646903238740) (lf 7674584212968361459744) (lf 11208532131)) (node (lf 17114325167) (lf 9298194940028278063156) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621479638) (lf 1022418280415428628) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162391) (lf 6936642382528994508814) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7379454317793767374980) (lf 3260753) (lf 792714901499101204) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1026907583170592798) (lf 990910676283883556) (lf 33538393350181)) (node (lf 15638012103) (lf 9371954898024021098554) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 1022413883576811558) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161191059) (lf 3506557) (lf 990906277163565076) (lf 14161191059)) (node (lf 837768498751226002) (lf 1135001672419541036) (lf 990896384243122236) (lf 837768498751226002)) (node (lf 123709085556881) (lf 1026938369496236116) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395718072385586) (lf 124809469542470) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093911061) (lf 5637586949) (lf 1044923081459761178) (lf 4093911061)) (node (lf 94905178124558541550665754) (lf 126455514972206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882121) (lf 139653412798566) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711436586065756220) (lf 7674566187574735667212) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 125906229436579) (lf 15033491552) (lf 7674638256163890004000) (lf 125906229436579)) (node (lf 12685090977) (lf 639030) (lf 12685090977) (lf 12685090977)) (node (lf 123710025179297) (lf 1022413882503069718) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 999881590177972238) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p36767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed447a88a527f61a3c3c054478eee09cc1eb838aa88b1ddc13983e50dce1e8c388838ea887241445154178eda169c2d28695282d1e663b58798a8831ddc13c838ca87f01dc03d81d6a87b1b743cc539b8eee4e6aa1dc74d0f2d22e63b48903120e1eec3da88f5114a50ea3dcc7b9117150ee2d385a50d1e1bbc3bd543984324a82a1bc7910f5550c62bb85428b331b14a1887928b2b165403d8598a8271ddca0945718eee50422b5c5710e1e15aaa1ac6df0ed61d341e78794a8671dac3a486d70f29194630f8650a863500c3c0542f849a091c320542d8c4a18a411448d18f76234434f542b8d3e23d448288d091571ee445554298d86509e3b594250ef64e5e47a87bb1146240c9cb542589361b743b586eb0dde1e4c28385a2a84723e44525421894e507e2528030a83b128c24f8030a8371e4c283c507114950661d986d105415006a008908a82f1bd43c954158c4e18a4018541387b20e3aa08c51b0bb216daa07c74b0f2521be46c886ea81b091411f9260a7971b4c9e5540b8ed61e52a04c6230e6e1b24320540783ce08baa02c27305ad500e9f78902a80323b446253ff889219429fec8c711b222429fdc76d0b461bbc3bf53f985e60df29fbc26305e60e129fac50f0a814fce3b4877a8f271dac3c953f191464fbe48288f49037236440d53ed9036236448553eb818e0314012807302614fa611386e504554f9e02882270dca4eda9f2c36f00c220ec3e1c8d70f854f8e20b845a868300fc12381df04150cde19b87090681028601d829501414f8628d85b0a7bf03fc07e871ea7bb0bd41c345518e221c742b4454b8a96154438f5215a42a47d41229206a42b09041219214a7b74f6c924847524794f6e23b8473248548de2348473246d1976312865d0d714f660ef8209040e1cec19d53d783be08229eac33b066e1cec1298684a7a3014c9e853d38492091c15053d1883a11629e7c1e504f54f36121823f23ea0a4c8ed53cb8eee09b435c53c980a2092c03f53c784820daa9e2c2690da6128435c53c38ac2156c38f53c188f614229dfc05308fe01fa9ded3bb01461b4c15053bb80760282402c8f310094ede12393b6a7730fd420483ff25654ede02881df04554ed615f93b380a20924116486191e221829d8c4fd00fd4ebe1c281a11087210c47c87f28f071eec47a8782a75b1da442088490f761ee447a88ab0b4a169c377868f0f054eae1e380b1033d1ede0f9839f0f6d4ea63b5874d07a21e6a9b9d3730f0623d43dd884111b60df434d86fea6e71a3434886ff06fa4dbe46f88ed10894dae1ec9368902f03ec08b47b788521cc404b861d0c6622f43db881710da0a2434e84b2a6bb01cc2cb53598a1e15dc2a04389a6b235549b78ab51afe1dac1c483bf185e1d343cb8903120e1eec3da88b111ea210c1ec8c8705e64d749b98d7d07ba4dac5bf8b1904c60e641be53a38a361dd42db84a508b54e2e482884087134d646aa936f156a0e246bf53858ed60bcc3a6838527061e529add3890bd935b648288b08a0f1ed448345018a0201dc28343898ed60e243dd890326b50e263b58389190e23d49ae8d7d1162220c412937326d62c641cc9385196e16f49ca83b717ba34641788d6ca70b21ac363809719de12c62768491096135b639a810d063607b40f98d6d0c461b2432384230a72160c6bd53738ed623d49ae8d7d11ce220c41287210e721cdc6bd8bdd1ada34643a08583072a0bc4086875f0a7218b418d536b8da20ee43ba878f0b7a35ec68c8cb70b064dfc677535d873a1dfc3968d1887131dac9b48b1926e6240c3dd88e711ea4e142ec8d390e960e249ae8d7c87131dd41d6838905ea2f749b58d7aa70b4da458c877526ba35f41d6838b07121adc38e85b6a6a34d442db537589da17c29acd3591af54da63bb826d07560e2a9accd7f26b205a4643936f156a4e8c3dd88f50ed60f649b48d7d270a1c8c9ba5369a6b205a49b48c86a6b335fc3b58d7b0e824d6448387b5114a4e2c2d253598ed64d629d3c76b108621243da87b9120e22ac3c986950b4d0a263638288a74b1b441dc82a4a6d34dbc55a8d7b075a0f649b4935ea747240c9b953a185ea0cfa9cfc4ed273b15dc2f6463f8c4618fa9cdc38907161c24353878ea7331dd425085b4a72f1dac36e849b0f261bd42d153958ee21b3c250878f0e0e16d29c9c76b079605941cc826107014e461cf81f3271f0434857538d82d60e129c5c5111a314e269b088b0a6df4dbc6bd53878e5e1b141d0877ca70b0e443bf87810e5e1b145ee83af16314e0e483938191f2210a144c09705114df6178837ca6df35fc9be8d7f0e821dac9b7537f89da17b29b7c79712061eec458936ea6fb0f44617537b890a1a1a9bcc2a107e60ce29bbc76b114622943dd87b511ea241c3bd868b0f254dd63bb876b26e6240c3dd88f50ef61b1458c826d07154dce3b5935aa6e31f344788878a6df34642c1936d838a17ba9b4cd7f0e821dac17a935b185e2f7448183610e521eec4739368a6d71ca4617836126d334642c1876291a71dac36f825f0f2a1a7c48388f911a54d9e39186c30ef94d961798382a6c71db428885a2a6c32414481535f8eee0e229aec6c5074a1e029adcc2f0e9a4d663c986dd19dd4d5e3dc890ca6ab16d438e838ca6a716d49a8c5210a4600c2340c41d08c119fe33f807d0d01) (ReplayFast.packedGroup 6 0x11405940b7808a02da05ac045016902e602280b8843b012410e421f8092087a10dc049043510c601c843083f700dc0fd42218092088245dc76f26c91136025844c889f012c227444b8096112a228c04b08a11e5e3b58796910b23e444247c5920a1f12445c905118121fe482888a90b7235c42d481391ae204a404c8d71011208646b88208fa3235c3e8486791ae21fa432c8d710cd216647288589023239440847e391ca1f8a3ecc8e50fb1214e47288649067214c419482b90a620aa3fcc8530ff1224e45d8892911322ec44447f791761fda34fc8d90d3d22f647688ea905323b4414488791da221a42fc8ed11792146428885e919b214446748a190a22282440c851110121a64288868915f22bc466484f915e213a411c8af104520564578814901722bc40547af91e61eba42bc8f310ad2136479884c8f5b23c43d6480d91e2203237fc8e30dfd1f1e47086fe8f8b236c37f40618f8e01823dfc7c500c11ef63df80608f671ef403040178f66005a3d8c7b1002d1ebe3d78016a99310a435f87310966025415381ed0c65212e4258853121e502aa1ec76b28790df63b7837c870b1dbc1c2437f8ede0dfa1c1c76f07051e063b48780a6cf1da49b345a78eda169a2d1c76d0b4516963b685a48b531db42d446318c3a18c2319c61d0c651ede36387b6a96f014ca5b54b5809a52d2a56c6272959521e0279486a8af0134a2b540780a2501a9f3c24727cd4fa602893e8814303a4050542f8c4650ba9f1c05327c550661369418a98f1b74a0754118eea50429f0c77527c14f763bb93dca7af091c9eb422780a2089a114c051045108ae028822a845f0144117445d80a61172230c05308c1116e029845a88b3014c22c445f80a6117a340c0530d011e8e3b987a2845b01441164209807e08222d9c7750b6516c63ba85b0871f1ddc1c745b78eea16da2d7c7750b5d16d63ba85b4a72b16f49ca40a78076029a051c03b014507ae31481ea8843189c2104117807a045a089c03d0225030e02680c2818f013406346678c4a199a40bc03d102d04c602781308267013c0994137809e04da09ac04f0269031602680c4817f013405f40c1809a0302052c03b014902a601d80a8822b00f408a412f809e04baa62c03d0231190631186408c8b188c32246658c4a1992331c6250cc519863128660840f00fc103420f807e083a105c03f0415083601f820c887b010421e443b808210ea220c041088110fe020843e8887010422143878eee0e1a1c5c77707150e363bb838ca70f1da49c346438c46190a323c6230c8d1e3e3b8878e98ef1da463b54558eea5152a16c0512859530e3618bf68f5b1eb400b549581ba119ca4a54c1817e023ca5fc0910d71107e22e8627083e1c7aa5ecf5120e205dc88654bb8d6609e413b871f2973147428f8030a6af1acc3588093282921de94192a9069a44fa3cdc76b0dba13943cd935710ed52de20e845aa96b02440604c778eda1dbc63b53ed8dbe02c49d493ed057152ce30e861f1ae152c624884ed09c952be919862d23c152b623e8483084152ae0b8817d1ed9427e884817d1fa53f568508fd509be427aa54d05b264e137c991545ba2f644bc0ca90208f071da43c1464f8c3e1b6c3a8864e91ef516c47b464f8432193aa53c72b0d7a1df63b4877c9033236440c54a589364d8a9bec1771c3146268b7909502ee3dd23bfc7690efd45b6131937ca12745b47b98177212542ee8c490bb02e2479a9f7c5170b491e569f7879490eb236443a4f6590823de40bb9172908305c40be8f648f071e0c42054a385fe1c7aa50c76f04c60f041be549f9036211a9b7d36f0dfd52760f98e6ea93708cc74848c5857a0b0c1c748a39146241445885ec90e723144768872917f236445f54998dae1932a4bc4f9039a21fc46b88008f8323943e08060a92b13e443ec87d00c151f6030947d03e9524e39586bd0c3a0cf419d81ed072218c43be9491917a23b447d42bf857e08a2a47c1cd290a163aa46c8970fbf23c43ef48dd91f2237437f5483a9061f8a3ebc8f30fad522e56e839715e5522607a8120a90f0554097482f91da20ba46fc8ed11be1bfa413c8f9104d226e472889a8f9b23c43e654859136520e47287fe90f721ec3e4c8f30f915206077807e93df108c29749ed93de27b403f547f910614caa3ec8050f7d51ee9c0882c8f8701843e1889ca8f3018427d887d8f82239443e480791ca201aa3bc16100fd51d609f814d0a851dee9b1872d0d1e1deaa39c23b03e951c60e285f0a8df0bf417d941ca8db212c42988aca8d71dbc1e2943aa8d317c46b6cd6d1145514e3a99452911f23b4447546790a6212aa32c2e505a5518e17282d6918f236446353f98ede0f149fc49038ede0bcc1e1837c8f2b240c42086f78ed61e5437b837ca8c322cc2f7545fa71623d2a2ec76f02d6169aa2dc8f911654ffe30f93fea8b31d2436b8792a8af038c06054558d621c642da5453823a0d62a28c4490c99505e45c9416a89f1b1c04b84b0a89b025c21484b2a6ab1ddc9a9838d26aa0bec17e9420a897145c2d154498f8601829a9c7770d6e09dc13c93529073239441c483d915e20f2a0fc5170a85235632d86848f771eec3c9469f91aa1a7a9fdc7770e3a0bec17e941f0b6d2f063bb85b10e3a0e3a452c72d17811ed63da88f68f771db448189070f76)) (q (ReplayFast.packedGroup 6 0x125464e545d87860bcc0b583850d3a5172ad0c77f2b3a0e945e3954b1605567e1399542ab3b0e8cacdc72f0efd56660c4818d22b1565e34693f2ab2b04dc080935eab271c8c3968d1cab231f1447a558f823615d42b7558d85e6514aac5c07d2b1301e42cf558781621b84a5854318a1e50c2ac2c2ef1741560e35b82a4ab03145c2888d02aaff0bcc1bf557d82aa04d2abdc3cd07862d2aabcd57917ca0e54646557987460e745d05577849608b2abac07500f2075aaaec5a7093633d2aacc6690c81554eaa983a3073e2c7aaa9cbe5074a2b5a533c15d03ae01d41bb41dd83ba1ea40ee8a67181a308c3d29553186954ee039850aa98705941bf4f1985ea0cea272c57b0f45077661b81dd181a1cb478c870709ca54eca668bf70d8655749f94f19981a30dc27294c32a7607743d38c3927c21cb43b481dd1e32305c287874b14ce30d42bc934d0c2e492caba8797265e24241fb83f1110e556446f853317320bb4083833aaaeb06348e8557382a204baab8c3df0f45530e2728c37181a1cb4a9d94c32abb23d49b087a7186a557461c553baa761eaaab0c2050d9a191aa9dcc0d184630d42c18c370e5a299c0e2953b2ac1553e3dc85eeaa770e741d283a317e22b8c5cc94e187b6552a272cc0d186e307ca7084e5186e1444396953aaa9b1cb4a6f93f1279954ee5338c2303ba07140b3924b0b4a22ac1fe88ff2a9e1a3c9f954e18b8630dc6068c1f09cb14443d38c351872111e3a0953a83bb55343d48c3729c2553461a87230b96305c2e68c3917fe531c48387b5121222f44478887121621d43a586dd14ce30340ee8c2f088e1392aa9c5832aa630e2ab7c26105e20e0aab6c26107015536aa68c0caad70d6c3b1554daa9a30e46118a67186a160caa9d55326d9556e287852eaaa71d0445893612ab55536aa9877914ce5384aa687aaaad30e942cc556784da0e1aab2c2f50e3d55363d085d7182e308c60681c52a9a558e39685772ac31dfcaafc8f70bdd55763a0955b8f261b745ff5559910e22f446f8533060a1d8aaabc475048a21f643e84f6aaa31d0439184eea9c3299c60f95510f4e30e461a874117fe1b7424d879329c2241aaa8d5510bc9555635e872b27e55546aa895538f4a30daa70d42329c1554661a8723183e1e845338bff0936553e0b385a7115623fc3bf954d87460e741d28b9917e22b8caa5c26d2a85552604593baaa8f1444a9d54cd89425332aa2d5370bdd550e1d493dcaa83106c21d553f87ae53ea277d3770b461a3c34a84eeaa7b1cd446f553b8e5a53ac9bb85a3120e54caa9cc57d0bdd54de45988b10f6a4d849f9868b0f2554d69b085a32a671a543c95529888a1502a3ac669088a1982277c793120e1ed49f944e598561af49f944478c561c8c3248987131615e4287875f0ec615042359475048a111c33a88cb115e215c3df80ad2a522fdc24884ef09c954a631584ab085a14ba332c6610cca1a84372942f2a52089aa98c8af0ce954bea01877caa5b1b94330552b911223faa94c1df0c81549e20b8458a9a3537c27694d111fd54963be945f06fd548e44987c6aa071c8c3a295030af24d8c22288a72a261982a90c6e30eaa199c330824d0d11547e1268226aa3b0e8c08690ecaa37508c2d1551987461df2a8bc72d29bd5456215885100c10776224874f130e262c2bc850f03ba150460f888f0b9a2424a638c389117222c4735513917a19a43af44398d9610e431f551186b60ce2a87c8ab0f8d539636494e4aa1b1ed4474550b82a604baa84c02d08b5541e12c8686a8c315dc482d4eb28c115ee357838a89c71c8c2c194eb11d21d8a0eec4490db2126c28b876d0e9e187c39693631152229c43a88c7111e237c27384e3120a19442a080b1015a11d411c81dd0af61efc40a821aaa0b0b5c16c82710455540e28b857926c654062a094ff911e229aa7ec159022953ee1398386a9f34f7c08a54f781b253d63df882305c153ce33594518d7e5142a78c205067153be9f8877ca9db1b143be54e3838a059ca7154eba8461ed43bd54e98246539e3ef87b2a9cb1cdc31f54c38b72530c9f954e38b4a35b66b685eea9c3059c2d354df8d864fcaa6ed3f10efd533e36194cf29b74fc49f954d9a8be0e02a6bc0e50189535607781d6a9a7153c2ce54d18f7217b2a67c517092a168aa66c5b90b5d4f9612093e4a997095c34154c18936168a173c2e905ce01faa4cc887114d525639385830ebd524e3df882305c552262e594738a3616baa28c4290c5d512e2be875ea877098c1c253f784ae1a1a9f7c0e301894fb620b845ca7d71eb43d953d98af21d7a9e6c49526c54ef60259494a75f1da4a4945998ed216629d1c76f275d4dce3b49372a71b0134a60477b8ed21dea9a8c77526a14e1601f93d8a6cb00ec9de516d879a4fb2482c74f28a123e612293cc91e7014c9d148f18ede4e32476c3c5270923163bb88c4908305fc42048eb8ede45b2472c0472911238e30f9498857f014415f48e18ed64fba46dc76d2895236601b947291af013c9f548cf87824fda460c76b2875046601d811887031dbc1c0462f8c3a18ba326c61f0c9907de01b81f683f300dc0fc41f5806e07d2216c039085910ae01c842a885f00e4217409980660262091c047024504860238120824f011c0934125808e049208fc047023d043e01a810e8167) (q (ReplayFast.packedGroup 6 0xe3a9fdc71d27f55bee35b827704f24d42b7cc5170b5124162c18904adef239c3b156f58e96145c27756f3aa5e1e4ab78c71d0b564d4c1c756efa7e64fc4a6056ed8e8a15f49f9950d0ebd5bae0158226add3175c3d156e7871a5b961f8838ea7f716dc25393faadc715c435b838eadc31284a0856df876a0ce2b6ec5cb27c15b6e2e594cc8c9b1d7c445864cadb3209c47456d7a8161a5c1be56d5905222f446f83170a4e1d8ab69c7590cc15b4617787c4ad9f530445588ff0f015b363a08792ad970a8415382e9014554464858909117e22f4318876103da5442b64c71106715b1e2e58568833b1fdc0ce56c5840a1b3415056c3a6c2502ab60c39d0f015afe9b08792ad7b1cbc1cb877cad774e243c955b18d9a56c2a5dc77729755ae639693f2ad6f0e246b14129805600940949400ad6b0ad410d56b3861a07d2b58c1332d5f040c080871e8027004c00584df016a112cb56c8690fa55aae37282d2ad5314ac07a810e89bb1a8435684d689ab137435284d4ad4f134425f86b8ad4b0bec13b838cad47055c08956a190162172b4fc2cd2d055a76325821cad370d4c325821ead331f7c406811f0436061c15580be8c6b00cc06b87b2898718d4261843cad2f194c22d56958cae155422e41f183e210bab49c73b0c8d5a4643487e8ad1f14ac20a842aad1b012c0239160928b1b8c3d142df8f7e208c16f493f92aa25141e2893ead1701e42ce5689898e142ab43c11f0022086a22fc47f08bd5a1635086ad09b15a0e36995e8ad03057c2ce567f80fa01d4284567d88d61f02b3dc6a50d6e0a821b9c373082159e636896778e721e3ab3ac4b909921ae2b39c23d006e011c09f9448abfb0964afe5671828e03d429e8122acdf0be41bb566d8c7a10fab35c02d08b159a60f1820a866b094c01593df066a599e31d820aaccb091c11356638cb61a1ab30c34d03b2087ab2fc06500da01e41348275040e0be401840b7810602dab2ec639087d1bee04480df01811bde3b786f30d3e211c48586f68de71bcc37d9383a8164e0c1be565b811603ac0515659849e082a6b0c51b0ad9345e6b085771a2d595e3a2857d0a815956345940aaca70bcc9b95651819e03348ff564f810e02d2b26c0db01a24052964c47308da4b22b25c035007200dc8594fe3806a00e47f14efb88e63c2a457cefb1d16192c78b4679915e19e2969d20325a617ac9665645ac8a2fa439a8d22ac8b1c9c3948bc4a80352e42b648e38e9250cca0088e2ac2f041401853ed88f24fb2affc8bd121157460ec81f4ab430a4c104558f8f0a1cdc21f84d2a2db18fc21c93ec916f010401d84d686af57fc2d595a10bee59143c687850b7a22dc6b48d11195a061ca238d6503ba2ddc3a0872707a257ec36f890b121221d4417888f117a587c6968ce5092202c4273844522da0bb438882f517a60d841ab958f0ec545b64ff89fb0eee0e34ae8825d0eb245b467248b7916e061c0ee95fb121a1ee40e285f10bde585c2768cc30b0633d245bccbd038a3484a238d851712160c2f788b710ea561c67c5649874a591e3628780ac8b17dcad087aaa7d7500cace4217842e4faab21c15b29895906136838aac7f01dc0eb563d8e120e32b1dc2fd071958e6a01877eac6f23d4b00d3612c0145b68b682191ac558d62bb810d2c67143c299563181ce02a2b17c151026958b607080c4abff17dcad095feac5707b4144562981be02a2b13c6df281556863d295a0a037065480d562190520c5ab05c2ef2b7b043418b55a1ab421734ade55ad89da32a2ad0d5bd0bae1e84ad081c52b595686ad095ad9ace34b49b48b0f1aca1b141d2878111f6223c6888745030e143cadd81dcab43061cad08d3d1b0615f42f788b5111e58840ee55a186f25684ad6956307220e2c9af826d05ea554aad6d5ad2c1e557aad0cd030e5a34ecad085832abd50c62bb960b28615896391877eac470e94a765621ab6e347c69e8d832c3f143cadd54ed8e5a53b2b0ec5770bdd586e35f8632ac3309cc1c756179946160c65c56158e821e5ab09c8b50bdd5846b078d030b0634eab07c57d0aee347243dc87b013158363618780ac1717bc43f88b0ac130bbc1ab560798a213b4622560583da108c323560380e6044ab00d5fb03b957fe0c385e4abfb122c34455fb87a22302afcc3d30f2d57d61e995f4888f144422355f7872e23aaafac6df0f3157ce1d59566abe31cb43bf55ef8d221df2af6c269054957ae13482d6abd309a435c55e78f4a170aad7c6c32b5d57963358630abc71af43628b14abc3059caefc5110b49577637383e50f4518ce2148632abb7081419f55d9974e13b45d754bb85ea52ec9ee49b5936a26e64dc93eaabaf141c2d355d58d86574aa78c73b29e1574e9f994030f2d5746a5d838c9173059c45c55cf8eb21c7aae6c73b0c7d572e34c85a2ab93221444655c7811200c2ab8c6e72ae1571636293f2ab871b7c5bf559f87ae567aa8cc72f2a314de63bf93f32b3a0e441d286bb0d7a2f345848d4d05ea09b439d820526f20e1aae0c74d0e8e3612adfc6dd275156f62fb85c2ab770474adcc5790a8556161799584ab6f1d4c3a38d3aab6b053c09755b385ea0e32ad8c2050c8156be3628af6ab5b564c63093f326d21b1457e55ab8c3e1d4446f55a985ea4d7aad3c3c3191d22e645c8796ab4b09e41c555a38936) (ReplayFast.packedGroup 6 0x1acc38d86230c5237b41538e8b049e0cec1054e8b8c46189cbd8843f090a103cbd78e590eba39926f6c3b90da21c143c783a71bd7188c3139780927f1acc31186272f020a921d3c7a90f4a5d4c20783fd074d213638d86b3070e3b647568eed1d2238ec156834916690e9e38d86b307720e1c36882a1054a1894311867f01e21c143c7862904fa0e9c19d820b068201f411897a5109a24fc6f58eaf1d6a377c295839518c137aebc686250c4619fc0a697a9009237b46f58df51bb611d406e94929bdb1894311867f06163b64763875d0a56347249fceb91da20c2c6f6484daf1a1894311867f109a3ae47818f171bda3a2c7528ee308ea03740a2804906925cb2426d78d109a3ad46ef852b177d213635986a905a61894311867f029a5eb477c8ead1dda3a44785846f055a24fc1a497b4874f1b4435983b9054a039c01d82a101e21c143c786250c5209f43bc97a72f62055c65096a303ae0c04011802501e608ac0c3807f0146118c26383a7109a380470b875d1c1d213635986a905a65e4c38d83872f6621347578e931d023ac471182ad06a62cd61bd8b34909b050402397930eba3be47568e91109a3c2abdac0dd2e595ece0238eb91e063bcc7458ea5027e213606e8039069a5cb21d3d793109a0e9c7818ef31d163a9470780dd00720124bbbc13f2925213635986a905a63a4c7408eb11c020ab41a98b42874f05341b88835106e1f7c42683a7023e0d2c1a68e84874f380c6fb8e0506f60e9aba9c6250c460ee433f80f10c52391c72c8e4f1cca1d74bbb8d1d2ea63754bd397b104565ebabd8c14f01f6044abd7ce411c8e37e41a68c34af5b1d745f157abaf5637841848dd6af570c2c1868e6eaf533a0c1858dd8aeef392c723871b0c461c1471e833906125ddabd3c07904025312bd2c60d2d115e8e76685eb1da103c607897a18c4a188c33f579f898e028abcec23f047239a2bcdc47508e23bc2a3ec1d928f95e5ebcb817f02ea374abcbcde102e23892078c40d01e15e5606980db1b4903c636883b90d6603c420582a0af0313342204cff99fe3412078c6d10e0a0ee43c780f10c1a5e04bc7c4c70a015e3601a80391bc95e06359840b054903c62059737065a094407883b90c4a18a413e87a904561894bc08e651ca6390432587a52d6d5e06bc986252f1a5e04024978f1bce37d46ed864b08ce283c6b181c92ec15e3e02480db006a050cbc8847502fe524c74a45bf8042018c05140f18da21c141dc878f0d6603c42df840b05425cee19697369a035db40894b5f9e1617ac78b40f180a61acc31286270c1a11ec22e9689054e0a9401f825101e25cec680807e8b7f1894314862708b601f411586d10d660ee420582a50c4a189c22d847908fa118c03d807708c21c143c786a904fa5e5cbcc85bf004a02745af57819d0605fc6ec4b5faf2614ec35887a907ee1704a08812f2f365e544fe97808b7f1894313845b00ee1acc35497972f325e4c23e847908c214ec23180a30b7e16f43d283f72f3a5e2c4fe97811baa390472697531c860ab45af5781af1a5e3cbc080db006a050c3e1852b2f095e76bc986250c4e116c23e846308c217942b181872f365e34bca978f01b627f401a81432e355e6ebc98dd51caa39047268df91b6a390c01a8049055a04ec06882deaf330224061579787ee0b4a9e9d3d304555e56bc4978d0bd605fc7685793af263ab411a8e90af27090c11c8e7eaf2305fc76c578f81b637b4bc7814b13fa207c4fc87c0af1f036c1718ddaaf1b3b340bf8deaaf17398c78485eb1e255e266f685eb1bd55e1e0b88e38af0b393c0b88e28af0732742148cc29ba3379c29e8dd0af0337b40b88e30aeff189469c4ca59a1a05a46314ca182ae531264fcca5194219ac64f577d824252342c5577b8c963a02bbcc66b17b95dde3168bd8aeeb1f3405957378c4618a4b9b57739d7a1d7478757719ac619ac6af576fa7162092bb6c02501455dae7118e1b061a374abb4c62d1c9d5d9e09e8120aecb216c3f257638096011c704576181b2524a680c1532ebd33fe31186251a0219ac67f575f8e1a1c64312862708b615babaec6250c5208aabadc3832eb31a742d457578c4618a4129820aaeab526429957539c9e14ac72c57518a2e1692ba7c6230c4e10faba6c2af05bd5d2e260848108795d261a68df8ae8f39f46fa830d1d815d160ac94c4ae87120407584c50a155d06483938106fd5cfe72f8da902e638d2b44c0eb2d115c6e3e0971aae77058403f82552e755cf61a082d2ae770944151573981d6140ab9bc25104155cd67238e3d061a3752249ceff1e2614f470944258d7e109424984b2ae67188c312807b00f21a0ab98c49b0b4d5cbe39b878eab631cecad848d588fe23523e1c7c30b155cb63df883d278d5cae35086a705ad5ca623484150a56113c2c6886511395c9e1a097152e4b1b3431f48d5849a2352505c75d0c5a282ab91c417087d5c8642d889cae3f197c115571d8abe159c38f571b8ffe0732b8cc24b04555c5e07d814f02655c560ef8206ae2703a49dd5711856a4a0ab2bc5172cad5c3e17d8277070d5c36333951f0cc15c2e32382530c7d460e8c18f8b02ee42bab84c6cb086e191ab83c6d3054d5c167e1927305024afab81c5832d771d04b5d85eeae03013c02681c0adfb4fecb7e56ff894216e42d956fdadf6)))) (q (q (ReplayFast.packedGroup 6 0x5edcb3692b5082a0c04324822706b603ec08093850caa431402f805d01e60fd495d852b021e1f54430844f0a7604d495f81b3036257aa1fac02d047a494c12292c1046200ac11b9283045659b495a835b01f604049c2827d0cb64adc862919509160fd4c0c410382060dda1fac023003601fcbe380e101de3e7c81b92b909be21ea081c15330224b04b47830101f643148ca81030462008c00d8e951d2e0fd4941823324a60c743ac8135301a05c403f81d123ed0fd607d90c5232a0fd4c0cc17123ed5fd6bfa903687eb08c401593e9044e00941fa98190346606e07080c0b03303ec8629195004a57ac0bb8f9f302f039c9dd581181f643148ca824530224aa2b47c23100565a3cc09d2c10472601ab47c30101f6431402f805d046203cc0128e951d2e604cb57873b2d1e1a12c0ac0c1206d604e07d90c5232a0404380833b302305c4c07c40d23ed603602f805d01e60094b47c07708fe12242458485256e4ae495d92b50a56043c3ed885b2d1e602e25584ad01463e7ac04c10300565abc18e9666b00f08ac941580583164652c01c52b08764ad2c00c41708f210eabffc75d2ffb103495457fb88ce112abfcc13f048a047c1b797f7907a1f9abfac2cb25655fce2fe92beafe3061c0c797ef8df640dabf6c08901be028abf5c253277d5fa624386150b395f9e11b823325520cb4929567d809659f2bf2c01b004601fabf1c1e305fd5f869ef8112863b0cbc18e871eafbf01cc03b859e8a0703bc28157dd890e5f6e2a78458aa2b012c20a9514afb31224306850a863f045418f83310e3d5f5e045808d0d715f5624381550aa6165ab36c4852cd95f4e15a80b2ae2b091cb8a57d189be02d2be7c07902695f360d186faaf971054325844caf93037c9dd57c78076039c03f487b88da0344256808310f613dabe2c85710c55f0e3a2850f0e4e1d8c473887f0a8959e61dd9678af83106c22042bd857a0b1435c57bf88c601dc42a968f0956028abdec53d02415eee1408098acc701e403d9662996f08dc65b5485a90a162abdcc5f903ad5ede31d8340af6b05542a98130af670124bd7c7bf107a0daabd6c23d06960daabd4c02901854d7603b935c83f308cc0ec81f8af4709641288640ae370364b8d552788f2549abcec03908de5122bcdc481098210ea799c087016521064208f3302ea3cfabc6c7390e6e082aba9d753030205d46c74ee38a7a385a76fcee30bd63b7abbdd77702ea5e8abbbce310bd638b2a4dced902ea38ea153c6b3054d377ebd58e6d1d5e0c3c6ef4dc5819a3712745d3610f2d0a9e1539215054937b615682dc9a9f04ec07a811e996f0d241b54aaf8c4a2abc68e842919712abe3358cb70852346249fc62317ad0e9ebcd8ef908da3c2a078d79d293639f2008c01103e9001607880052f4224fc55783a69a2f037c04480be874f0ee43138623087e09f4bcb8ded2f62345c0ba8ed91d8e0e9c7014d179c7638a46fb83a788e2011c1d34c838c4618a4bd3820a955f5ddc38d86b307720e3431386230da21c143c7893f087e5e8400280f10d620a4c19c97971bda3a2cb2188171db238947378ec71c063b4431681890eba320c55781691a9e16eca088d171a6d5ddebd0800501e21b4438283b90f1e1acc1528e8b2ea738940b98d9cab1300fc01d82a6927f118cbd0800501e21b4438283b90f1e09f4bcb8ded0292562449f975302ea38ec70f8e29048a036401c97b12eee37daba9c14908c601c40348ed91d2a3b1c12280d900725d4ca0a80fb1c065dde0239492aea701ecb50c02502255966a24875d10760dc2ac4c3b9000a5e5c03d97a101e21b44382878f0e363a2c71281731b3a0a4c19c94c49d1737b4bcb871b0c46189c382818102ea363c71d82932f020ce470d8e292c860c243168e310eba2f626f6ceaf02ea388a1d3c3a704823a540ba8e1e874f05246f681751d2a0e9c7634ded8292387c71483a780725d82002c6d10e0a0ee41d3878f0c123a2c00288f9081e37b290ac6230c525962745c6230da21c141dc878f074e182400288f90e3603c419d86b30c520a84ac4820a9bdb07ec72548f982b6167a002c6230da21c141dc83a701e21acc38d862900ee01ec03e800511f20a9415080a304160094089833a91f301f43118629081e392c47c95a11b222cd60bd8e1891f3392c38d87050672590c0fdce1902f23752002c3a7090e11f4245846300fa189c31186d10e0a0ee46f680f10d621acc38d86290956135c002833b04160a842078e4f1ca65cd471e84151cca09f447c862d03f65a84216400580d201c431386230da21c141dc878f074e37b4358848709ae0274a0a80f30c12165423e848b08c601f403d807701e21c3438c871b0c4a18a413e96432f620ce42b995a1000a391c7608eb703ae1774b5b822b2ef5001638687190ae65d8c29d86a90d6618943148e8b04560b4cbc9884d0d661aa4169871b071a10440eb81ab030e001474a8e991b7639fc70f8349056a2cd2002d7631d4a485409f812129261f9c01c8005102a3bbc76d969b1d0d485638d86b3071a18947018df71bfa3814704837b0c96321a752c0dd019e3712745c3fd1c9e390c90a8e551bf200e406e97769bdb120c21f43a78c4e188c368870507721e3c1d3843f00fa03c449f86250c5208ac6f6840f1c8d37b636883b90e0a1e3c07883a7127e) (ReplayFast.packedGroup 6 0x81c315813b008e00d402e81f100c2214421884ab0a3e1f5603983768caf01ccbe380ef1f3e12b495c451f804a006c9df80a302ba3e7c0be91f683e311fc00d802d1d2a3a5c06493bf02ba47dc06980db1f3e4ae414696972cea1412052c1d50c7618ac8628101256e166c95a852b0276011c01a805d004a006c18082f9040a5aa419d87db10b6512421880c909564efc052815d1f3e034c8fb41d582024adc08d802b04160be4b2f802b041611fc0168e951d2e1a1432b831d0a3e1162080d0c5005a164c08092bb03e202b629e813b008e00d402e80f3004a00ac20a852b03aa5aa4180820b0c5610bc42a885710c21f7c05687bc83ab14f4023805d01e600943ea87db10c21f7ca2480ad88965ef406480ad0207061cc0a41018b260404862813b008e00d402e802b1d2a3a5c245859b256a1054b9087b303aa218410582f902064f5432488d5089d5c8608d8023003600ac064807f02c2057c954887723ee0d2c11380cd2fe907563158415091604ec023803500ba00ac3d987c100c221843ff8851085a12acb9097e50b3e17a40ea982323ed5c86245811b00e605849548877069608ac11392b30c920b2c226903709be141495c459388ca166c95a4101a18a04ec01a81012576166c95a85932bf91f5e26392bc8b271054245804700ba03cc011801b0a76048c3eb87e10fca192442b9449019201fc0af859323ee1a1406980db0c563e7c95c842d09565ce2b38c7df0245235629d95fc8faf048c197d691089d040e17c848b004a008c00d802b02060cbc34294b92b9d166e016966c820300ac016810103e359b495a4101ace21f843eb813b0b365aa431583010415017e09d804700ba0094244848525724ad431a97bf1f3d0176015823100be040489f81f1255208f412292532582017423f848b090a4adc95d92b511aa4314b90830106ba082c315859a91ab07c49548245258208f49298237250608c40158e951d2e235202ec1f125520914960823d24a608dc941823100563a5474b805d11ab5f1419a405d83e24aa411b9283046200ac02e822a8b3714ac20a96712eca10ba02ec02d03e24aa411e9253048a4b04b3692b5218a08dc9418101227e0174324865b256e166c95d97210a7a0d9cb94459b805a07c4954823d24a60914960966d256a08dc941865b256e1054bf38649218a23542cd815f302747dcc02c171232923560f892a9048a4b0411e9253005608c41058637040e08dc9418101227e017c02e80f3004614ec22788d510d20a943f49195024206248fb97f382be5f1abf3c1f102020be4b2fc33b0e0e0412afed7f30b2923560158269044d07c6080913f005a3a5474b88d5256e07c418082f92cbe5f9c86295fd067e59b495a9721257660342a592beae43105402f805d2e425aa4295862b0fb6216c21755fdafce4314b2f81f10602235495b8101227e00b439d9811256a5c84afe92baafcf597c0f882f9046200ac74a8e9701fe0cc4bf3871f25065f1632c822aae4314f402f805d2d5214ac3ea87db0fba218442d88a1303e162ab2fc1f105f22354080802b2582597c11f870f24a60cb4082571f8df657aab37c60b257919ee7cf8639899a4af210ac025277507c6118802b005a3a5474b863903e24b0411f823924a64a0c103820b2d1e089c9f486cd04d20ddc15286b900f612f421d41f18c72235495b8101227e017c118802b005a218c95d853d03e218ac33d822b250608cc929966d256a1054b3790c50a5610bc42a88610fbe113c10a9670acdf05641bb5667ae42162a33dc101227e4adc11888632576017402c80f3004a19ec1bb807302b2057486291f72cce608c3fd87df2f7a061cc029814accf17a42f58509257107c6080913f046200ac0168e951d2e082c9298233250608ac324865927be43140f8981c90c705841bb41f1882a017c29e844f10c61f5c42b81f08c73235495b8101227e017c118802b0e02597c1bb807b02c2056495d90c50a7a599c9298233250608ac32486890c5618e495a84150a56113cbe2842eacbf08c49608239250608ac9f48660a90b14ec22c48d591aa597c8629485301d597e118802b1d2a3a5c0ac93df06ee5f9cb8f9282a90b2354c1092bb04620094011801b005600b474a8e97305252e4c099485250608ac113865b0eb24b0438f823f2cde0be4929820704165a3cb2f86cd08760a9425e865ca90b608495d98290a762354080913f00be017402c8231005a3a5474b823904664b04929966d256a14aca4285e90bd64ae495f93c3278201ccb375485a90a608ac09c23108fe1154c095829820244fc02e8059046200b4c1498230ffa1f5cb35807b08f20ddc95a83012d5160a62f592b9304f11ec22c48d5820208c4383870911aa0ddc0ac8104b04b089c9415823839a05f4bf88f9e91ab1c1c3808e951d2e0c7439d9253046608fc94188d5258160860b0847d0b36153c95f5483a9060732c0fc05f04621054225844f08561924276868509124ae20f8c05f00ba5aa429581f0b03b4ad4c08c485087d60360b097b789165c96bf9859cad1f081cb92820aa90305dc7cf80e7270b1334051410382c2122c2cd4101846204049548153020521ee011801b090252021fac0e70145040607d90c5232a04040a89818820309149608231005608dc941822b0cb64adc016823d24a63a5474b86592d5e)) (q (ReplayFast.packedGroup 6 0x10beb2e96950e3d07568ca80fb227e038481b8195010a00cc064804700ba10bc95b97d10f9e4af43e0814103aa4aea217d19501f644fc0ca8033008e0174079802d085e4aec0a087dc885f4af40eac60b11f1040602f80fb227e040409f97fc8203040495d847d256e120c95a803909164b0403b80832572017c0ab81d507eb185c0eb41d580ba195c95f410188c601dc04192b900be055c07d913f008e465402e8025005600b40a08101256e11e495a80390206075429d92bf085e1ecc3e683f503ae06ac0d6903725663ccc1558227010e5f4c94143f58bf24af20eac03901f644fc0a0804700ba03cc09087e5015a5122080c05f01f644fc0a0807701064ae48ca80f3004a04043ef97bd0207061c0ca98148203040495a80fb227e05042318077008e017401286350b25040607d913f0a7a0504231807701e6009420a810110c21f7c081844a820300e407d913f0282011c02e87b3015b1fa495f408380be055c07d913f01e6008c00d802b03aa03bc43d92bb00fe4ad40a08463091211ec96092b70a7a105495e860f03ae061cbde87e510ca214202fc025218a465428f80832576017c29592b529024af202fc51f08a202b48ca805f2582020c95d84770c72431401a805d01e60094015810102ee01dc7cf92bd07ea5f349c284ab206e4ad402294490f7a1f6c42b8431021d147e8ca98192189114606480ad0046006c228807f02a247dc06680d3206e3e7c2c692be88a302b4228807b0a3d214605b844e8a3f0094056851f1f3e032495f858d206e03348fb86030cf3069c0eb458d83621bea28fc0c901a6032c8fb903703460302228d2b901b6035c06891f71f3e5f3481b442f88b211ec42892b8858f4acc1a592a8816f19243259806815b44fc023805f2582020c95d84770c72431401a805d0056147c95b853d300a47dc05692b5058e032407380e101de59f43d98f9f206e4ae43e7886109be02dc22882ab0c966092056c083257614f402f92c108ee18e4862852b082a02b4929862d085e215c44c97ff0b190b1e02f92c101064aec23b8639218a017401682c7257221ec240815d25521d7495e84c1300610f42c6862b0cf2227a404c4c501450b1e02f92c101064aec31c90c5004a202416385939f3e132e9c292bc858f017c960808325760574954875d00f6011c23b8639218a00d402e80f3005600b474a8e9701ae18d4a2492bd0fbe2274091858d0b260d2cc0193e9044e4acc25d84cb058e1ae2404c04708ee00d402e8025257a4e147cf80d70c6a51243ef889d11ca061c0eb85e92ffe163a28fd13f004a147c03b847b08f24ae495a980b257e2024428c0db0fd247da404c08325764314295804700be4b0423b8639006a017401594490f7a1f6c42b96a9086310c4180862b0c5a082c92947e981ae03447cf903703561bea28fd0c5300a47dcb35853b227e011c02f92c101064aec23b8639218a00d402e80f30046006c28f81210fce1f943f4883d28922284064807f02ba4aa43ae858d021a0dc228fd13f218a061c8ca8177032a147a3eec7b30bff1f7c2cdd4850241155e075979e81074314c09863900be4b04862803500ba008c00d815f03aa4ae423a8557227e011c2cd92b7257e17fc32b87dd2f8e01fc7cf80c901c218d481b87cd09be020c05a819b07fa4aca3eec15f2c7d195e0c381ab232a40dc068808709be59f43e780b48b374afc23e815f0a9e17fc2ce455782be166c95b847d0aae59bc2ce459b80be4b040ea92b90c7243148ca859b02ee3e7a2cdd19502be00d402e802501ce166c95e860b03ae5f340c3903701a259f43e7964e83ab121c0ea4639a18a05149548143301d166e26f92bf206e06c4060459382a2057443b40a588b24ada02fd0c500be604c05285919f3e05dc8ca42a98c16057c2cf40a5804a008c07380a3014a4aec29586392569029624597f280bf4314c0990c500be0294929859123290a7e14f86a705511646080913f02760174012802302ee3e7c95e97c701ce4eec05184c72902057c0ae827d09564ae495a92bb25524b2418696a90fb6202442d81f5002a10aa080c023232a05c40bb91f71f3e0544be3405f80ee118c23f84890916121495b92b925764ad40a3805f227e0404c09405f89164aec0a38485256a11fc95b841509124ae4231807701e6009429e805f10c21f7cbfd8103af7a137c0814101806a0174012919502ee3e7cbe680a3206e12ac32b40a5a18a00d402e80250046029489f9195020216448fb81510b26166c0bb8f9f257a5f1c07397cd0146131ca40847f206e12ac95c92b5256e195e06895148b370544016966d256a14ac95d92bd0916182c2cf45939d2a3a5c0a3814525764aa4c04855930191646c0290c48a3f5fbc7cf4101814a44fc01684630b264adc2cd92b508de4aec2ab8458814b00b408092b70b364ad4052846f08da4aec95c81f1afba4afa0eac15f01de5f92052c101256e029423f802d2fb64afa052c101256e166c95a847f218a4aec29581d50c5602940f892a90a3e18ac295847f027603cc01685910862215442b88510fbe22643ee96a908b214ec09183610b19164601284ab01463e7c25692bd2fb24ae228fc52b0276011c01a805d01e6008c06487b300c251243ef88a110a21f6c21896a90cae47dc0be8f9f01d65fc495c811f0bd60d842c841f18056) (q (ReplayFast.packedGroup 6 0x1a8c15355a1849e5682b28c0d12ca1593606e964c91cb04ec47242bf84920afa467c76f119d04660ab8118acdf033c1709775103959b604497c8acd711e4b91566781be5e62b32c4832e9d25163aa8944aac31cecab0565f88f652da9f3c1df27cd4f8e23c93e2a7af00fc9eb484b878a212c9fc565d84c20f141be563f8eaa5c323fbc2f90fed57f61029561099a5c1aae6d46712021dfaab2d38b06f952160b485a6a90351b41c1547b8b4e51de283940aa8e71a2c3489382a7ab02c437083d32816242c40d887527730ae434e84e6a6e317744a252b78916167a941c6e3128a158c3335195986e32341e08b8684ab0954a3b506d849e081a832c55902653e7e0ac94c506625f8205bc43b016e10fa799c47301ba1eca74bc0eb0151048e29e80f7024523563ae836e914306c4a6b489f808e05043e04899840e5734104487b84ea0b34a5f463d8c7a082a43bd37109e9216e0c58f3290ab1a8435782a090a72084400485181ca030a404c0eb10111fde17b80308fd3077cb3247dd85e60d64a3d837c8857599c21547db8eee5592257c491095d1f5ea8c82ef2b210b6623d845a85a30b6435782d08cf71b24b974657a7ba1ce431cc6a70f1d17fe13482e52e560a922cdc5b30b6a146c2f34593a0da14f4832458d880e0cea052c0a509a51136226819e8997146c2eb85ae889b1fdc48644318e021c4419d428d82ae044c07f85b4844314842da421f872a0dfa0fcc7232de5049e04e809384de024a081c10d21d1040613188ec815b41b49a284df2681029636993bb09a9017e2ec947280bb512444e858e800f4afc02e913f01f643148ca800702e247dc95e81a70bf255d202ec05d000e01f429d807900be5c9495d405f80ba14ec003807d005a14f4052405d80be47dc02e81012551017609392bb028203cc02e81210206465202ec7e703f220f409392bb028202b402f91f70236001c03c807500ba087c81b861903ae06a4959834b06d60dbc180875d2582094c929830d298a431210fc0ab0c32001c03c807503ee075a0fcc83d102a049c95d8141015a017c8fb800700f201d402e860303ae06ac0d6903725660d2c1b7875d25820934129928324a60764b5a41f787fa0702093c05f23ee02b430a958b000d04069dc800704964a0c128925303b20964960807d00ba00b41a981010fce205410f969b0c92116c95b410181e6049c0cb9194815b017c8fb800701e64ae4056813b027e4314954824b232a4a0c08093b9032e0d4c0934101800e0964960825124a6092c941807d005a1f9c4058101256a18b40fc830119410406650843b087e0cc405bc6cb0c8102b6023800700ea01740798025005a02b486280fd01fe465408080b7020604843f287df010618d42c992b48207001c03a8025020507c614686b8816f00b405690c501fa03fc080800700ea0174079802501ae03447cf90370df64eecbf6818704fa12ac09087e70fc2202c42b80b72506091c126925325824af49c292b50c5a10b400ac01503ed02de07980d1206e035c7cf805f23ee1bec0c381210fce20540d492b306a6001c03a8025277601f402e802d2f320aac134822126ca1924129845b016d02b602f91f7015a017c8fb8047000e01e403a843111ca061c0f844318fca00d402e808328924ad4003807d005a11d423392c1256e116c33e981083e34afcbdc92bc80bf465409e804701e60624bb3805f0fc907560ec821a816f4adc32592c0810700e4236944880bf001c03a805d004a00b40b88173218a3e7c95e80fd01fe132c05192b5098e00e495c80db02025122003c05d01e600b402f80fb232a44fc023808323ee062409e80072572113481b80cd03aa4aec21880eb1f3e00cc0f892b70b1a5d9c3f2944908ca02dc95a458d8a764afc2fd935c83e3001c95c81d5257600b40f841d58b1a020c8fb844d206e033400392b900be03ec89f813d232a0624023805d01e600b40ea92b7257a5e6c95a979d0fca166a0eac08323ee113481b80cd00be03ec89f813d232a0624023805d01e65ef43f2979d03aa4ad22c6c08323ee113481b80cd000e4ae402f80fb227e04f48ca8189008e0174079847b090e120495b92bb256a5ef4bce87e4889b001c95c844d1f3e1f5cbf6444d810647dc0b991948863008c00d815b090e01fa0eac007257200b405bd79b2579001e04191f7232a00940b98f9f086200e495a800701be132a003c431000e0754960802d00be03f407f8101010647dc06d80fb227e46540c4802b206e163495b842f09be1f3c42980b7089916362188039256a00b423c843b086200e495a9195010647dc0b9867a886300b402f80fd01fe040404191f701b603ec89f813d232a0624023805d01e61ecca2487df1002048429d8431256e116423e92bb0bd60732228c47d00fd10c602f80fb227e03cc04191f7027a46540c487df024214ecbde95fd257510be04397d083ab00b402f80fd01fe040404191f701b603ec89f813d232a0624023805d01e610bc3d987df03aa048495b853b2f7a4aec0ad97b6885f00b401c8037256a59b492941d588fe03cc02f919501f644fc04191f7005a04f40c485fe8203118c23a846725824adc74a8e9708da11cc95a842f2575020e02f80ff01fa008c0168e951d2e055c04192b902025f94be38f9f03aa11d4236847308ce4b0495a92bb256e) (ReplayFast.packedGroup 6 0x3b3c46f58e5873653b2475c39711d5638e9f895deafb7081cbec97daabc7578c9f958e18e0a188c9eb8338b1bf1e3496d58dd81460a7ac6dc90911815f06c0797c10b6d636635f8632b1af1adc25284a72b1200c2c6ac0a7011a16d2c69c5d927c1240e1308902b1a3010401e92ea83ff12140ff58cf8a36175c2db58cd8bb2146c3ba98872821632e0b890e8b193149425958c7a5fa3b1438f82ed316e149429392f721c26004bd8856eb18b00fc01e833e8def1b7424886f6b1871b9cb74c7572dd118ce1ad84290e4e217c443863328a207b43ae8337020e14e2098c14f026160d638887a2a99321bc45f861d0d7e60d4a64541ba8364f32c25c6cd309563063688b0eb00f1dfcc0388f4b17f1444c5b58bd84321942c5dc5bd0f1d572e46f94232b9562de3b598b6b0b35154c2c85b4ad875b0c47a58b98a0e5302c5ac845316962de37986ff11be519cc5ac9092dad1bce34d86f2b167141caef55cdafaa241a475d5cd11d562c6241859eb15f1c1c2b958ad8c3e126cc2758ab8ee61b9c9e258a9adaa23eaa6dd4db2949608e2ed83e730456166290852330b21ae2aacc1ed0e6e5562c53c1b70f4206e2c52d4e702413d760c18f5cb147115cb864d6d9ada577aa7dc3e529f55b463a396d08cc31b8c33055e98da20014af458a1a61a1e349a1589fa5ee4bf42418442b12f1d5c3739896b13b1b2432358978bba625a451c4ed11464f32c4dc35715491216020803f0c8d07fe0ff8484a71b03849c658998dce625e1f487a293df1c9c44388bd0ece1d8c33486f513de18fac4ac4a7014d60de2879836b1271d7491258918a1e56e2beec2692bd65f7437d81df0545623e0b8919ab11b15e49ec988bb0ee14bac25c2052d26612caed482b90562402c44d7d7014d621ea1098858d621c7a9b9c2f30e5a4dcaa10c2f72841620e3fb871eb10300a40178221094a17dc9a853738a1e4dcac3fd87f0bee1814910587fa446184498d587d8c5a10b2c3dc1771f0561e60868974b0ef19a4211863e87c709cc1f1838ab0eb124434f5873a99233a2c38c6e10d3d4dce3a99372b00f4e2ca21851102d2601ac37c1710a6561b602880530ccd61ae35b82a29027086c40987e4aca71d1cb29586980fa08a2c33c74705de5b52c32c1df0451618e3668642a483618c308860d2481618e9a486192495618601a80390a6d617e3658642b0bb01ccbb6585ba7be045aa51c02d005e528ac2cc27504e200c2c2bc5cf0b6561560838532b0a714ac92258518a5e222644487c6b09f1b64468584d805e10dcbe853d98e4e4f62c03c5a90d3a0e0226ac727300d10fe21f84d4aeb7510c9c5975ab097108c0838536a7b31d149ec584991d2108c442852eb08f01ec03c8688b08b173cb7f484f909e1f9aa40d2df2e8a43aa24ad4810929610e0b891a8b08360ccc1fc8450b521a6446f57fb840a60bc01496caafe709a4bfd97f3307b4f9c150583b90161ec2c1cc6e30eaa198ac1bc5790a6560d612e869eb0671dbc45388ad11be519c34d8384adab1c9cb6a5831807e00ec14f4485ad261214320441b88361212adcc7452b7160beab095b1090b121421d55db8e76576a143c0970d8e0a1a7d0d0c7232e05dc7d0582d8d8e1a7a20cc419095160ae0bc9170875f09b417a83af07195beeb7d93fb071960a66c198259aee19ac6be5823871e1abc35b87a30e1e16dac10d0cd233a05dc7d344cf897a133c35c581f87ca586224ac511092960768d4921102e63eca24ac4950b516066beb80a2b02b1f34799581381d202a2c07c419088118e631c838c83ff07fc018580dafa25f6421d580ba2de05ec7ba580980c2220427a58078e8a15e43b158038cd207b432057ffa40643340b8919c88af014c22b8030affb1ab42db534188924d02975d2f121b614ac97557fb854a5fb416857f58a2216a2bf9c2a52fda57aabf8c04f009a06fabf7d8010c7e5fa623f970a97832f0435b85b2afcf04345f357dd85a6515c16d54878aa2521c2b942fb85f60e3abedc6870c815c2eb8586870c7d5f66be8807d090a081c32057d58eda144446e57d38b9e5bf2be8c6472e16081abe5c8c70ca15f2613983e3071d546ea0785172a36241abe2c81b10615b2638096c8af870f141e58a60af7f09cc9ee57bd818e023c1c6413181f604c2bddc6bd0e5618c2a10c71d05f250842db57b9894e00c29d8c521094a16ba27fc4ff2761240e3be945f1205505e0b39416af6f31840b48d0aaf5b19ac3275565aa5e23d434b9564af3f11fc22c444d8dbe02c4226940aadb7146cb6d579b8d7e328abccc02704d65b2abbac0a701160e2aa97d52f28155d96b5e945f2bed5cbe178839529855ca61b087470ec110ae237842aaa2b1194a8a431f82b20c7aac7c6cf2b1d56ee3a995ba883f014c20f484b8e9a212aafec73b2bf923560a688d4aab71cb4aad5725827a5eb20fcc74103f15c8e2bc97c2ae43051cb94401381a2004a094c06d025156d607d95b4a2db1b2c8b646f38d261bcab0fc7532c3d5976179965cac7f1b8cb1f52838eae4a0a091c141024510be068842ead6b0354bdd56b381a25f42b54c4712f955a760a097bc84431294110569b84725a72b4bc23d2d654dc63aa9370a0cb0554832463d84a618f2261c4890985195e1d886568947057cbf441278946049ab4ac5fb2fa9574611995d0854f))))) (q (q (q (ReplayFast.packedGroup 6 0x62dabe5c2f3070923c6179876d11e11e0e3c1837cab9b2ddcae68d5ead87643434686932d864fcab42c4cb077e5f2c6b4560bac3e223cc6d463d84d618f2ad4c8290629518e1cb86f2a723059cc59879295ab588c0b398e28997132c6114aa98e4e60da265d5a90f4a359c55484cb07560ea41c8872715aa23ec5e988290e4e0d84b0544cb95524da42654bd58d422f52657c6e728c52f56b4284db09021422588d3b7053d132ec6e8aa92b521e94265990f0b8632bc5888bd5021a0e7c8754cafb1ba63b4265d8dd155256a43d293910b925dd42659939162232bc5ea8097073e3f029c8caa931ba643cb879929272164e6c6e872715aa23ec45e993906c22f4ac9cc4d51a5964a6365970f07164d7c35782790e121c4417e9928afeb1a64a2197f4ab5356a46b4593780e60baaad4caa926d22aa43d595a9075a643cc9a9936b2531214c269928b26f2f4c5878b77073e04341e790e0b26b0eb4a235391841a2f4c58793911abd56a63d58aa9075a56a2c99c097161d564630e95912aa964b61b082ef074656f2c94d92d3251573660e861d2b9964c60869108b25f0d84c0e592db0da00c2c95cc1d16ed64a636584852fb661340338030ac435884a8c59278dba33920aec15d03ad6496027804d036d648e1a5932eac43588447d59218b3e15bac8cc3a92b51645e35b838ab2271c6c1c758ddab522aa260ec3cf2c4d2aa655487a5183a35a29fbc2e518ed10d6ad897fb305e5584102826f086a4dec9fb807531b9199631f98010cc95fce36897f2983b308c3938c7b0e8230746a298c78a220bcc3b79912983b30746115867a842573e28d95ce983b307463d95db872a1bce1b083c505e61d043b798b50de6619a60ecc1d17a62aa439b83b73176576cc6398d7aac260bcad8820526f600a403a825731b9576e55483b70e6e62ec36498d72ac260bc10297f32ff66004016802f0d5e0dd6b8687112d92576c1ba8112b1af2aa41db87373176631e5878c7b078a098465686c707321bdc6724c1d98f60f145548bd30e720edc60e98bb2f975f2c48588bf1abe32b4a798d62b1870e64b2e57cba866358a60ecc7b078a2aa43b88739076e62ecbe58b0f0da25fccc4f8c1d05e61d043b78d2d16ee63f413186df270605e4476589f8c4a1d6428d871f05ee0be44ff8b7731ae098c36f88ed02ca504455257f385ca5fcabe5caa90e720edcc5d8c7b078a0bcc3a08aa90ee21c9c1cc98b70a1a143c6968759078a0e64c6385751abe32b4214989e9a5709844254c25843221144178354983b165430e8ee10af234aa5f7c12b039e06ea554cc231ace2fbc63d83c3183a2aa455297cb312e165417987470ede1c9cc6188fb1a5a143c2bc88df0b863c3260ecaa9322e309460e8447184d645e55487270e8e0f146b58d4931d21444179876f11f623d446f94430d3205a4bfa4aa998462aa46b387270ede0bcc3a38595318623ec47a888727160e74696850f0af2639c46f84070d36395c45dd86f1175630e39398e8ab7313541a595b895532aa4c618c232f970f045bb4aa99552309c1e5991914c92aa61e183c515512246be58890a7c3146c2db991727c1647e9c087b52bde0df25f7cc7b17de1eacc8e8c231ace0e749b98d2cb23b146cb7485d72ff963ae17998eb11ea4e2c1ce837eb2370594554caa932335044c69991789421722c8ac2f30e8e1c9cc7ac39d31ea63a2c72c8fb31d12a5e0b28a96b00f0e749b956c5ada25bda815c219016240aa772c26311a131f69db82d298ef09a4b624bef98ee1c9c2e18ee5300e63942888bef0e8e237c42288a711f66444c758c7cb22305a4bacd75907096396c0385c31a8e31c460e98e5073a2c1497f83b508022f2c1b092e6b00f1c9cc8a991117df3094c038beeb22b31c41798c1cb22751acae589090d26237ac72c26107366394a2f837cb2230bcc63d590f822e53fe17e935ea83f04740b3941f29fe1692c84c76f04c260b202fc4a10b7a017ac16c491305953ce39394f2a6df0f0c179876f0a2223c60b599090b521a7434c936f11e14fee2ec93fb2dc564363b488dd11be241c47d956486870d0c26a590b8bb65bf2a91c2f30af2143c3a38727078656ec7709522b2130f0c179816b3065503e4708507281d572e3b687931212572c483588d8a1e6232c83c2f1063561de45e88870e4e14e4c3b875eb20b1edc5e9590389225322c5dc6cf3175640636e9740aedf0bc413081f307065dbc18d50af83e60e7c85758ff8e8a63f229ac5790a1e1c9c44388bd31fe14d29c1c3c90dbe098c9c158ffb0ee4f62ba0c16507965d04a0558fd8e4e143c2bc87c528fd63ee433883ab1f3237cc7bc8a70b45526629994990b45132eb7486ad09952346370849111a161c624d98708eb71444086872705e205a41ca875b0b521a7434c936f07055ee635782a4acab043447d88870a655596b2a93f2a7631b0cab294de8b5f4ec4bdc85aeb1eb23d49b0938b2dad2b569f9877f0d8a0e8c56a58f38dba1e4ac27c61f309d63c636b8650b00f0e74c0356bd87960e5c17894732aca5af2c77d475114d63b66a28bd319ca2c3ca5293f1270d5cb61ab904e8f8f0904b96475b85e21c9c45388ad1156221c41494670a660c5c1c1875b0d361f1ac75cc7b31d30e743bf54758e8a15e4287888f117a1504a3a93d8b1cf1c9c28785790e8a) (ReplayFast.packedGroup 6 0x1f5cb6d8cbb02ca289451083010b960bcc3b587470e4e33dc36e95bf320223b44858909073222dc348869b04ce099445f88df163e0fdc1fd85150a2631dc3d88d77101618ccb0d88d9255d22de1e288b70c224cba45bc165078a0bcc3b586dd2b7e640424888ed12162424997922d1dd61a4443786090302237cc64932c8faf1d1c39387d690571fdca7847d785e60f1454b839d0d2e5d02080c6df020114861e8960a86870d0c64787470a4116bea528c548a4331d4aa38c8c89971b2ca0e8b0f00610d0e56489ff0e8e1c9c41583bf2e1e5694a7f84cb1b0e28b45148769116e5f4c0188d3f2b2a2af4290850f0af20d0c1e6811d299a16bc5c48cbd0c12567c3618e0d0fae2f9a265c3bf07a20f3c6118b05157629445b4959f0b72132c52d4c23adb6308c5b48aba9847645c2b84b698e4e29ec52894df2b3e23ec52d88290f5920ae393882b1b0e22dc69f850f0af22da465e94df11f6221c41488bd155214bc3d684d5020e10a45f3835b1e322de639d8d7896d328a451685b926a922de5148a2d0b965bea415c8b716f22c144158b68960b0f642e781d32fe253fcb7e81bb00da04ca415c82b0e8e1c9c58294df11ea4d8460e8c232b3e2dacb058a5098472f1cb058a5a96f3172c5bc8a23144e5bea5e5c3d92fa52de63a3872716f220ae3d6882b2b392de658294df11ea4d84a058c1d0dba2ebcacf8b56960b2e9cacf8b53183a241c3da962327e6555457b86bb196209b4bfd48b7adb6611458288b716d334f4b058aba916f1d1cb7f85b909421c9c30095d30d7622dc9aa4b05945a2474b0589e693ff2b245828c8f07a2323453a872703a627fc62294df11ea4d843a398f318a127fe2e785b92db631a462894c712124c6c925888713fd2c166478b050e8e1c9c6468b49988a537c47a936128162cb636e8c50960b323cb6d984516090d0e08e85790a1e1d1c39385fd2c3e3834446887f11ba239c1a14b0f886e134a582cc692c1629d2564c1ef18452a9e393988c952f0e74c74816529b127fe0bf8aa893fb0d84b0449f98a221d1c2bc941e83ff1cec0ff4535a8e654ba25ac8f50d2e4e2c9fc41ef896a07ba265c361021a0e8ca4041ef8a6a07bc3a384cb077e1c9c4fc87a50e4e132c1df87470a6a07bc4fc83e107e2351c2888c7b11e205a4c758aa693f331fc6a4876f05e614440b48537b06660fcc8845358a6e14d243cc5d90dff1dd4a1082868c63041c19b4535899614d41ed87aa8a6b132c37f83e107be0efc39387a118f61dbc9f085950a6a21e455386311a5d21e61ce98eb26e62a5a3d6c727325914d629a8b788dff07bc26583bf0e4e31fc6b5839d26e634c4c8d957f28ce2404c7445378f4a14da318c1650af238bcc59453783de35a225ac1ef096a132a29acb49300e2da225ac3db1ad110d640281f4884b0594a9241ef83de109426583d907ae1d1c6a28aa516ee1b7c9c84425a86e07bc1d684250d921b3c21a8cad318264146af44358d4e56ca212d43703de0eb426583d907ae1dc421287370cf662ec1fb83fd13fe242441488bd086a12d45e9872706c20434b949803063112d64ff89090e8e0bd478c81072f6214d4c3b85751a5a0a1cbf7989b0ad510d64ff8909117a221c17682ef28822f4c17686fd0e8e1c9c19c8f1929e21fa408397b1014e14dc211863f0cd21d841a28347224244d40c08f52884b10d42128bd3286e07bc086836109960f5c39389ff121220a418c831703da0e7c58783fb28311096a1b81ef075a132c1eb87710f221ce417a8424886b0bbc5e982ed286e07bc1d684cb07ae1dc43c88739084b62ec1fb89ff1e3224240838887155234b4b4282878c4a573a0f7d43718f607bc21a876b0e8e132c1df872707e20fec14383dd13fe241c9c095db31862cb439c878f0b82109424b8ac9160a05a44674497840a5584266829e884b0bcc3a387272b9a3512143c7470e4e2a949b78d4483df0bcc3b587470e4e1aec36886c90d9e2c3c1cc98c304c2211ca3388bf10de20644fc89fd195a357cc998289050e1874a288671085210940f786ff096a12cc28a80dd0922125c3d6887909f110d663d82f30e8e132c21a863107ba63f49c1839517a518c626583bf1796241c9c0863099571b94b69463189960efc552972f17a510d626583f118f650dc3b88739317618c41ee89ff086a24224ffc747325510d645e8887120e4e04c61989f27b232ac24289ff161e34b4c668759086932ae4839381318632ac587589f920e4e04c618669321a241c9c098c305e61d1c5878b772706233c0bc8aa919571e44b42989f1a5918c626583bf179618c44844bcb8e8e63b2318d43718f60bcc39c84cb07e262ec3c883eb07f61d1c485890710de4e04c618bcb0c6231dc5874631917a1c9c3af885f09960fec1f8876b077e2c3c552826902ca4e941508385012a07b4348869b0d3a18c446f98c919552f2e63d94370e72132c3c883eb120e4e04c61885f0cd22f2cc86d5b1161d61063ac86649797132c1f898bb07f61c9c5878cad04d20a840f6961b1abd2cb61798bcb165a14440b49841119d2a860b48aa0b1fb2d24aed8b2cb1db649ca0558e38e361acc1c658dd920e1ed4aaa4d4798e2351c55085c3073a05948d958378a1e60dac6dc361021a0e5418b58b384c60bcc3a387270a1e237c42288cf06fa05e4c7e5837873a)) (q (ReplayFast.packedGroup 6 0x1b7466e428982d214da132d383316e14445b841cb8f5214d40e582651a222a340e28af728d61ce448698bb0f72328c2f884ed198509960e587a90a6a0f143c88d1113a627549ca82890e6e09942be8d030bb20dd45df86ff2d6e635ca198afd120e4e04c6143758d920f143a382f306c21ca41ca98b5105222f418a95592e51099629a81cb272a0a2436484b1177e09941cc8afd31ae5fecc1782052ac235ac357826b005a105c1ba4265839612c45df83c50a6a1ea49ca82890e6e188c4ea89d30ee21e443a382f327062d841ee8d6b25fa2bf42ca82610bb2619c132884a89630f143a382f306c21ca41ca8763117a62d2144c1cb1a2a1c944ea89d30f52344429a83c50f221d1cbcd84b10e720a242ba857d1a06176437f96b7286619aca8888e3088a1542144c1cb0f523444651979b0a6a1d1c179828915fa35ac5b086df04c64e0c60e88ed121a05d4aa742898e4a1d1c13098c30732025c4258847108a1a544378819117a12cc144862d0ebd12c629a83c50e8e0bcc5df8361072a34bc9c18afd1ad62d820e5c7a90f6214d40e5873731762b242c18727096226e4a358a810a2724340e2954e896314d439b98bb0b060f143a38bb318aa1bca132c6d72d6d072e5648535136a2b5c39c98bb04ca160c39385350e8e51ac48488bd0ec6072c64e98d919d1099656b83010a6a1ce4c5d89330da2160c3938747078a0bccc5a88bd0ec60d8c1b298b70a26145442f94730a6a51ac4858907121a21bc9c087b927f20dfc12e869d04ce09942584ad78b061c9c3a3946b1212243445e87b90ec60d849b68a5a936b0e646a247b18e4e1ea4564858315ae14d439c98bb0f6226e461189b493730f143a3943d283a2424a8995b0936b1d1c57d95b11ad619a45ab875f2bfe30723d8cad718461ea44da85350e7262ec1808ac90b061c9c1e2874705e61dbc0e58c9d19d2271c4e18429144a143c4dc89090f62221c0bc853893731e44a198cac8397160c39383c50e8e0bcca1e93911212241c48681c902fe072c0ba8887117a4e043dc85330a720e143b1875f0bda1454289803908e2099c132836309da26e24dac5350e7262ec56485830e4e0f143a382f3316a51ccc5b941f10be22f428a850f0a26097434b869d04ce09943b1940b06ca0d8c4858907121a21bc9c087b92afe2f5c3c484b189622becc398c9c8963160c9c885ed0962072c27889b497af59e4c698b0295af308c5eb85350e6e62ec3d48ac915ae31562c183c50e8e0e545d9cbb3174e2ebc62a890c97af308c29a93950f522b2456b8e0d0da24ec42c187270a6a0f143a3876f0dba50f44858909117a1d8c1b08bd732062e9a56bc5350e8e0bcc9c186f3165e35ac56b4c238f52308c39c82610732507e5648727078a1e443a382f3109662dc36b86dd0a1e32b61c489c519a6272443c4c2384fa308a57bc3c5151a32b45df4933878a1d1c179876f126e24cc51e8af7162a05943d8946a9a5f1ca41cc8d2f2b5262d2a0ec3c5287a241c48693810f7217b427698c315ed4ec6aed8bae9847383461153918dba5c0a29bc76f0e4e144429b5373afda06e29b7d8b9116d4abe1c286970d3a51ea717c49b290938361cc839515ad35ae1ee97f29abf09a415044b189da12c2656ccad2e5d34c62be85ec896334c4258490fa8ce243c42488ab0a2e502c34a85a898ef0f74169453598ee14d41c88d1f1a931d1c39184b49a6305cc2f84c7787220ee41db8c770e5234c26a3c16916113516656965c9a6334c41308ad69a632da44254c7787220edc1dc853518ee0ee41c883c505e61d1cc5a88bd105214d41b09729062a19a40f6940915fa34be0f98d1498ef2eac63b8ad0995b519c487946a98ab1ee49bf45358f22315429a87aa99531b7467b4c7784c21b744254c5587220ee41db8c238de60f143a38bb3120e4e04b2e8ad69767502c5b4c6dd175d14d61c8872716d20f143a382f30a6a1ea4c5f8d5896d31d1c25a48b78dba502a37bc72705e6636a29ac72707220f143a382f30f5262dc28784b51a7a1d1c1c88727096a0bcc1e294730f525b6c29a83b519762c7c13086f719ed14d63a383910e4e22dc25ac2f3078a51cc3be84b50a692cc67d5920902e64682587c36117652c161ca8b3091b31d6437286628fab01d43ea47d78eb211542b447b18c3a1c9c4858909120e22fc46f938128a2586c28a8513070a19cc0ed81f504ce60ea1a1c79106861ec41e282f30e8e1c9cc7a8d588f631e441a18ac90f621f5c1e282f30ed61d1c39388d917ca34f41b0850f09aa23a447388dd26c21a4ca0548d9878a0bcc3a3872728c660dc5e347d795921e441a187b10fae23643d887d7078a0bcc3b587470e4e34f455d8a271446143c2bc98b707322c7cc228cbb144a35dcc40982e944b18742149850944306e40dd89ff87ba599a46ccac905e60f143a3872713fe2884b61850f11b232a2510c7470e4e533428696c293ff0bcc3b585cf0bfa51ac54d8909073a639a3ebc7b10a421f5c69e47b18f6222dcb6d83c505e61d1c3939463174e23661ce93b08f631ec43a388d9157633dcb6d8cbb1446289c1e2876b0dba1244a05890b120e4e04c618b1f28226204352982f299235da46cc3c53229202e1ce87828f631ec440588b7abb62f92405c3c50e8e1c9cb5e96db2baa2e9a3d8c7d702ca1ec40808b868f63) (q (ReplayFast.packedGroup 6 0x176c6ac48f18f4a34f246dc7a70409212e3d08f108f7b1a6430e82050ede52cc37187551e221e84a3a9523114e2ac446d85db1aa117ce3aa95290cc112160b495de840b081428788f0851316f436785f2840b1c9c3a382f30ede081446f98e5109508162428289092a1ef42ca81ef0b061eac786878d1d9e1e2439381010e8e308c1cc8be716420814c249560890b18740808d78851312543de859503de160c3d58f0d0f1a3b3c3c287890d3223c408087470b7a0a2457b8485114e236c4fb8c2307322f441328b0c85131ef40f78583092a16543d58f0d0b7a1a6430e88f102020a246a988eda846236a425c1011b0e1ef40f785830e8e1dbc179810111da212c6bc87370d9222ea476c2f30e4e1dbc3a388dd11e21ef40f782898b061c9c3a388e90ec60d840808be70e720edcc5d88e9111a04043a382f31ab656e414448bb8b061c9c46e88ec8f7b125408087bd0a1e34fa3dec72702021d1c179876f0f7a307449988fb11ea221c46f938b11e215e4506869b0c12184445d8e56941b1a6c78686171cba22ee1ce88ba91e3040424a8d3e8f7b23c439381010e8e0bcc3b784ab094216e460e9591144a15e4c7488fb110e22f446f98610a5e13549ec86211e1a108c238842d06ca0d8c309861710ae3c142698e5d01b61b2c50687bc944b12543938101073a594c1e19857153d151602580470a8926e61e1838491e3125439381010e8e0bcc3b788f1183a1de451289330b8e23ec47a888711be4e2c34d89b91a5215e41ce8f0d0706185cc378e5c944b1c9c3a38101092a23c43b782f32b2226e46948d530af263a461186cb11f62f4439d8887117a2a9a478c5110a1e34a240cc8192aa9125e1e08a50892b23c424b84950bae1e9c9f048f18f4a125a436c6c9090920ae3d38ac88def10a456b4497892e1bdc3d548198cd62eca37bc4952db6172c24b872702021d1c3b78a2d1452361c65e839d31d21b0c47e88fb11ea22fc41488bd27161bdc64e89b517ce2af45c481d307ba20646bc88f1144a2c846bf8261282233e4247984e903328a4393945129e619a46bf88d919560894a0881bb094e31522f9c3b72ced125e24a81010f5207bc2c18c2317ce0edc39c98bb197a125c55e85f307822e246b58b210732025ca088cf90a02129c27680a71f79125e080858318462f9c1db873931761d1c0b284971af21b2440c8c9d119e0e645c493f71641125e08085831846125c5f345f3820212543d481ef0b06308c5f383b70e7262ec5148a2d0e8e0bcc2ec8bd71af21b2467c85f313de61dc1ad8107105517ce65e84ed10da17cca27825d2ff62c8240cccbd108e211440c88bd13de61dc478835b020e2c8419b8261073258aa5ebc101092a1ea40f7858318462f9c1db84978e7262ec65e87270e8e10a435f849710da33e456bc4ed095d289639d887891e31b3439383b50409125647884950e4e32b451285c317ae2a8c56b83c302ca0f7c8de4bd7944a23c424a8727312e2b5e6ac8b71073a63a4a2f89b4944b1e9424a45f3908a22d41c2837d02ea17ca478c511092a1c9c3a382f30ede32b40f788f102d22f5c3d285c3144a38cc56b4cad8f4e125264ec2f30786530a62ac12d08ad125608084951ab5308e393874706c21bdcb6c8762892b1c9c3a382f317ae12524dcc2f30e8e1c9c5eb485f87822cca24ac1010e8e0bcc3b78c1d03de308c2e0885f0f5604043a382f30ede19ec39b86c9072210041dc83b713723aec1b08494984730743d581ef0e8e040417986cf0ede05a462a8c231af131562888af7114e16a439b86991371308e28887270c3a237c4538ba9a94a33e224acba915ba05a424a4c1d82021ea46c3449584c212525ebc1690a221dbcc7488fb11ea5fd446f4bb3aa1a52525c0c3e126e1222e4459494961f5abc0974af78d921cdc2c18727110e22f4451435984220d6256bc5110e4e237c45394a5150928963ab874705e60f842ee9897128a1e8c3508a2515ae187c5c083c11dd52b5e2c185110e4e1d1c179876f2faa237c4dc88e9114e1cec3b194a5161d289639394b32faa23a4c1294949373160c28887272faa23b2478c3c311e126d617994a09267537c65e48ed8f8a23a444188a3b116525242fc5110b06212c65a88a319d9212e3938a25197920aea10833a840b0814ad895612ff6635cbcc866930021abc13487612e1a0d6cb6447b1a702508cbac46ff87ba0302379c7750c4a1b949e246338bd21eaa1a1c6fb05a904061a185e9020250da29bc8e911ce1ed49b09564892f22f424b451582825df210fc169043d12c636198748687145425883428a6b346cbd68b648687040429a8379068614560808d1f073a3522258c7470e4e631a24bc5830c661d8a137c7292e5104063a38101078a072e1798169274e4aba080c1010396342a080c7470e4e1ea456498c70b06072c29a89f313e212c45e687390a2a2c24b3c85c102023534132d5fd040a125c1379709081620aa080c7470e4e2b24c6381cb0b0612c45e68515161259e429a83c502020594551826505ca0f7466e943d272224240e188bd2ad61042132c7470e4e631c1e282f304ca05d49c88cdc82031b4400287470e4e631c0e587710a6a0f143c8810116e20b941348cdd05420a94b5386dd287a07b437288ed12165adc34888bf2bc914563a38727318e09841cc884b06eb) (ReplayFast.packedGroup 6 0x5554632468b8cea138434589070f6a555448a87391821245633a868b121a1ee448387b5121213845a681db09c222f43a094950ce619c439085830ec6221c39c8301283e26549fc468b83b61d043cb98f307962fb233ac1db0e822a4433a84e10e722424483890d0f6a1ee44908b4d123d19d6548891503b61d0439c87930d161b7c5308a550cea5ae2548c91503b61d045488793286a1b745244b79ab3e292a524ca492b3e29ba52aca772b3e2952548c4e10e72241c3da8921169a2aea490d555152124560ed8741020224544848907121a1ed43dc84e1123e1af4b60491f917a076c270873906021c84548891f1242160ca4a87630ce219cc9fc491583b6040439c8a6b03b61d0408087930d165b0433ac1db06021c8447f87b911f622f43a08a61122624542c194950cea1d8a5a6c6bd2d712d0e2bb96329603529467e4af585024ad2465cb43078a2d32448c74d14d119de2ed98988a93098cc3844af910a22ca1c9c8910a91076e68e8cf516f219dc47a93611602355c39c8d8307261384180870703b612bc55c46778e722bd46c144af872610d6adf8c3483b71b7435e876b0c3a354c65c84290922545c47e88f5117e21bc2589361119e212c25784b328b2076c11f84750cee025c21a88ca96f30e4c39c943696030e4c2708b790d7a2b86a138cf4872733d45708ab909c22de435e87211a3a0e4ca6d8d5687272c046c28707072635940e28d1d16f23614580870707263594270955511fe1ee4b0e8cb51a7523de47b939c96f31ce46c14b07823a4e8a580c7391b06347427086bd15ea23f44378d850f4e359465c84e10dee33d257ad55509c12b8639c8d8315c234742708d570d7a1c8428896ef19e92b866c287070e020f842ed8a3baffa1e8a466d3810f6a57bc1c044e189c21cec6ba483f8e9a551a25ac74d0969138639d8d1509c2427a33ac2450b0617b423a93f889c335dc5bc86df0e821384a0589070f6a1c84ae28a0d0e762c541d78c8089c32de436f8a3b1592160c6bb874109c219241808721079e357c3c99537121217b445e94950ec6091423a81490cea0dac466883e94773c1439d8b7b147623d49b08b790e821b7c3c94a3b99da35dca8b873b1476588c57a4a3b8e7635dc5bc87412a8e2c1c38394cd2db6173cb118a3b160214845704b07ac462c1a676cd770e760ebc9574cb1894216da5bcceeb27622de23cac6df04c60f241ce879514191386775873b19da353427083a9278a427c6bb873b0e721c24a0e87ab185650d448387b52a2e2ab465885212db634d2a0fc035007214e2270c3a90e121384a0ec3d926bd13869e2873b213e35dc5598c2d079a35cc27083af162d33b69e2873b1af2111c6bb4651838a357a270c2190db61d0c30f87690d8a097cb1188fd1036231c34f82b90ca2138467653f98bde17b40a480db2f5d4f169e283791dd54fde39d872107b6552caaf95e2a78b1cec64093b18e120f6c72b53a787b6550c35787a2a6e35434a8b52af941a3202775c73b1dd53c1639d8f04a13f1cec5bd8f05ab3e3bae64081ef18553aeec7794a49cbb0f6472bc3a926bd38ce36f81c52e0535de39c873b1aed2386a3b88e09ad7345468e866b1a31357e39685830e8255126a9c5cf2999354624d8d498dba546a697d4a5021a1444baa4d2985de1cd446e4d1ba806545a65ac4a1319d0aee12481e50576089a656c87509cd32ae119947c90231f8c408968698ab0a44b8a4c2582f2464a611c75930b53076a2080a697bf00945ebc07302292f462be94d097674e1c1d081f32b5223ea586c51729812bdebdd94912aa92b5e44f881e953f1c6cc704a5d8eda62b2512c3e73215283639698e893ef11c4c3e42fb8d96613213bc27705f5235612288d48027119c009412980ca04a246dc3b527ed22de3a588b6850f1dd414348cf8e62586a43fc74931e121763b895e890971cc4a284843806e5eca3dec2e51abd1de603a86888d3719ac6bc468d872a0e6456e4661a13e492a31fc2f3184a26d2310c7550cc112561e184948a5f07140b288cf10864eaa24ac3c114ad121645388ad11be519c34d838287271734a66420587262c9a0f7c52f0ef212142878205092a1c9c3d381ef0b2a160c310863f0b921a342ed98e9073a23d49c58c9d153509961da82648d1b1284242850d0b6d18fe9a687a10bb64cac1e18a9a8c431254242850f0a2234922f9c1e5045d14be242850f092a23c410244858e4e1d1c3b782f3090a56443bc849511b607bc2ca85830be6187c34686211e1a4fcc2e488fb0956221c45e852f292a1d8c2388363085a54c442e45f38e4e1dbc46f98e4890b081424a84850c3e17cc46d81ef0b2a160c78687a50b86212c77083c30c7e25142ed8c2314b918fe6118bde8be7121430f8205092a1d1c46d81ef0b2a160c78687a50b86172469e87bd0be65254473887f2b76212c6be89450bb62aea2f9c6cb0e761e9430f86691afa1d5433095270c7d121610287270e8e0bcc3b788dd11d2236c0f785830ec60d8424287a517c912163a382050ede0bcc39388dd111a125446d859503de160c4748763292a19a43e2888311e21e94add852f0846237c45389f7090a283439d88bb0c8a1b2c2f993b70b922aec95383e106924caa506d82515623544371875507c2176c3d149f78c56609455d86e30eaa12141f087a31267)))) (q (q (ReplayFast.packedGroup 6 0x12640ed8ac9169a23ec39085490932076c60f81ef18e92776acf84e109322d3447a944316e252945ab49d98e7227645c349219242306a4ecc49903b61ce4acf89c1986e07bc646492183de31b20fac23b05ba207c40387c1001207d2338c0491955109e21386710c5d15262c18511110e555448288f5288661bcaef44998e4213840ed8213093227044908c61181a555447a938b288623f435e87690c3a1d1c179945d2b222a34ac0989716c2152466149c1981a2484630849909c21af439082f31382098c1e0880a9383270410987011a1619dc5b049c19242318466189c113b22d842978a8c93b3270468581db133a248410987012ae20f7c2eb8c61151a165468183c30afa05948dd49c1933a34424d0d45f294d26763d382128fe705ac24d93ab0fe6508c9c085a90dfa50ea4cac74508921b641b249218e72347c1098701274e084ca7089210426176c384959f07522d8457e8cc3151a5ef405883a52e59248639c84e104260f6cacf954304ba187468f8d0b16c21da435e955511fa61c4661491f83da2bda48ac745289523be3b78ee490331d0c40c46f780ea02fa360c1e104f518c6aa788ee8a6b1444a7144f786562b2435e96b911fa23ec45f8887117a5eeca4a876703da1bd41ad86310a65084e0ed84e1042614d43608cbd1a4255346ad86bd2a2e23f44378cf90dee13dc56448cf87520e32360c6c109c214d41098d211ab62d3447a94431751212e61c81ef191d1b060ed82131a4230e40f78c8f0942084c3848707273216dc1ab8e5d157914d639c82131b0d13de24884e1085212ac35e81db0e42555427b88fd11f622fc43788871096233c25981ed0a6a1b042ba86090c2e14e40be94ae8d8312441098d3f0b96138421484b3012a513410987070e0234fc590856d076a0a7cbd8867588160cda29ac2130e761c1cb35980f0882110ca5685351a7d194633484450c4119360e295388be32ff40808c4a89ef15e421495172a56556a1b2c66b0c990cc69b09434842f31740808c0a8427076c2f8874109c2084c36e98dd0f25084e0ed87410be2138410982170e421af4ae98101077e1c2472b8c46842f17c4270955511ea4d840ed87410f261b7c10986510662084e0ed85f109c21af410b84ab0e820c0439083650cea1e4c36e821315920cacb5c8d5f11f654dc2f688bd01b61d8c3af81490ce219cc1b598fb09ed084e0ed87410be219d43c986dd06ca551c10b82130e0e354c5fe467589c263742f843658e0e084c10b86750d82076c08085f10e82138435e82170956084c390870915920cacb5c8d5f11f623d4ae995370bda221c44788bd26c2036ca0f94950ec61e4c338867306ca0d2c36e989110fa39744d046c183b604042f887412a8e1c8427086bd042e12ac10987090d822b2419596b91abe23ec47a95d32a6e17b444388bd26c20efc06d941f292a1d8c3c986710ce60d9436e887d13825b8c4ce46c18e0e084c10b86759aa6076c08085f10e82551c39084e10d7a5554ae988f5079e4d843c98c750dba567c5aa45f18426076c39c87091cba0c72289d4432a69141ea52850731e50dd60808c068663076c3a087930dba311c0808bfa842f1e4439c82170f550cae2c18ac8842f085c19583311946342ca148cc28663076c27087412a8e555447a936106ea1e4a195c1db0e821ce46ac8d1f197632a4a0d42178426076c39c87091cba085c18ecc8d020230da10bc2130b9e076c3a084e10e760c743068216863b1cec27081db0426144c35e85cf03a617a40c387410e42555447e88fb11ea22fc45e93610f261b742f8831d2f0618ba18ec5e903b61d7418e924125de0cac198931102fe440218ec1db0eba138433986710e761c1c38287030e0219d49098331063a102c85391e3240a00d40a3862d277a48d4b35923a8ceb052c06d94968be3491c9a287630ebe036c0a48671292d144e2e787410c12085e11084412aaa4cf447a85f12f05084e33a85130e72323433a81db0e821ce43608217042619d44839423294a234e39c8cf6842719d42898739191a234cacf821291a71ce40ed85130cea32343a086c18f2e2aec1e9959f170d084e33a8739170e0ea436f8909117a242c43a867503b6084c10b8ac90e82138439c87210d82636455d8d5919ee13543b18491016234f42ba84e7088a14d2360cabb03ba356465d85212db634f233ac1db09c21af43a087210cea574a345cb6b2b3e31a233ac4e131ba076c3a085130f261b7436f8a4907a22fb4acf8b388be34d84c7945898dba1b7c5a345358e0e1c04b63451383b604040ee449d820229aa10bc4e103b61d0424c8217073a127210bc21718c11276a5388f526c25f0c3cb4217842e126639c8d1e842f076c3a084e1122a555447a93610f261b7c5bc42138d16567c0ed86750d16144c48a873916ca57d448588c709c20f4c608853507521d0430e87090e020ebc1c696a515fe1abc13c86c111a60714b86844518222d94afa890d0f7227644ed89dd0e8217bc2f885870afa162468398a3198e03cc27993d5093212741098216922b076c3a084e10e421af4ae983d307a21946acf8b3a8a2719d40ed865103b619d4289868b0e72567c7198b448a2719d40ed85830a2657ea345c67503b6138439c868b2bf6040448387b5122a2d3464649158cea076c34595fb120e1ed408084e10e72) (q (ReplayFast.packedGroup 6 0x1e8469d8ab919ea0e640e38d1d0f4a360c47b95f0838f34ec1b985e9143a286427884f30b2a583c8d891bb078610142038401233645e48d381c727c91eee1bf8d5706e617a467a889309421eea449c37f1aae0dcc2f498cf1a761654b0791cc8de71bcc1bf8d5706e617a467a8e3931561eee65c850109da4722379c37f1aae33d42ed8ab90bae34ec3d083730bd2126410887bb1af61bcc61a8cb90a020f0c27691b88f771d3c22485451192224c3dd4b65889223ec44787ba9033059455c47bb86e64d6468e437f90321e9440c8d8306fe0f6c5d48c8a86ff360c3dd8c8b06fe22ac47f8b652b3a0e945f1954b16391eee1bf88ab11fe10d61ce8b6486ff20645e58c8b07b655740b3936904ee2ae458e84350d8a0e94a228945170a30d46bd822f04be086494d837f0f7623d25d4c39d02d220641ef8c35170a4eb44da4819975220646458bcb82d255725d4c81919163614455890d28d630d2570c39107720edc58e956f17c529761cc956c903329746c2890f120e508caae816710320f6455c481994ba361448789070f6a0dfc3b6936926be30d458e82f517c60e7c7618d1d0a22206252ecd8514ba2e141e78c3494bb0efc6c2944726d20eb458e8d830d8a2b8240cd5c11a511eeea2183e1086a25146bd8a5d19e916c66c2890f28062d9221ac5dd1a762c3467a437f87220eb41d483ab1b062f8c58e86c50e5e1df215bc6db056d0dce6b28ba9086a0dcc6ab85b1191605a41ce837f07030f1461a437f8b62322c3dd88ad1156519c47f838106fe1a4440c47bb86e655746ab45b1975230d42d887a91b061d341b98d570f7633d22d8cba90b6210d2466c6d1076609b4b1e878e8b632e1461a83cf0e9a0dcc6ab85b10dde4dbc67a45b1970a30d425ad435120e1ed4ace95c5119a2f8a1b9ca1f143616c455c8bcb06e616ec6c1959319160e745d484b5186916c61b985bb1b0616e465c86c32b2616c4645839d0efa23d49c58c9d186916c62d88ba98f4e36125bdc4f72a3916c61b983571436287c2dd8d831a3a1e4461a95c10b622c741d596fa8b63588c47a9361143e286cb7e95f907ae2e121b9c373086b1ea46c143738f4e36142d88cf50dba172c69d874b0b9e0dcc64584352ad223361d78b1c886b2f8c3d38d850b62173c67a8ab927d610d21b9cd3b0dba1d2c55c8373120e0e741e5959302ca23325bccb79163916c63d38d850b665b742d896ff0d4a129c69d8d1d0e0e148c65c8cf5298e241c3da95171b061e3c5bd8b1d012e029c7e94b7b9a3a0eec5f1811732612de6b3c8be296cb564c3bf4b55878656323ddc6dd2b3e2f8c1d187ba969b05f47db4b478316416a487c8c118691ec628b890f0f620e14483869728152d16086910295ff1d643434a9188f61172535c74b281515163a7854494c3076c3ba86b1094e620a52ac775310a16da524c1db0eea146c2eb8757310e633a4eec4a703fd18fe3a8863e933b1444a9e48d38c3a1af4a1594a690ff23d43c048738c4a188c3424331866223d2415c74d2dad2066378877c856f0f044da8219293e0ada24cc26909311cee12982088e735a949af838b0e121c4417e86a70d5e09e4be8970d082e00c2390d7d701411a2e7d68173241519ce10483388a930eb43d545458db24ffa27bd63b022d1386361951889331b9ca32442790fe21cc27343738796502a109c2130ef90aee0ed803f007a0cf2109d45f0705076e27082130e42076c24c83010576109c4ce8ac88427076c24c821310561c8427081db09320aec2bc837304261ce43808abb09ee1b8ca3a88b5038a58721b9c37304261c040ed84990f4e2b2415d84e10e761ce41808721084e1514474942319ee52946ac4545a7b2609467b8d590dc63aea213c50f0e8a15e43b486bd169a564447e88fb11fe22fc443888f117a1ee4213941f0a8a150c9ec84d50ce60d1c9fc437383b6126410984e10e721c242ed98230f4e0f84564894506e513de6be899519ed0dce4e08819190e07bc61742bb8932084c0ed84e10e020aec4ce8ac909ee206446981ef06e6222c5c08c8686e7076c2708499133a2b2427b8b4d11f622f4390832b11a61d1c3af866903de23f443a881b10320aec34582130e0215242eb93a7190e29d437186210cc60f34222821106e631422a4c54903b6138424c899d159213dc5a688fb117a1c8419588d30e8e1d7c33481ef10320aec34582ab04261c243808cdd18ea2a8c6aa83cd01624e9c1ed83a90c42153cbde90568a9313840ed8499133a2b2427b8b4d11f61c842a448d383ba13840ed8499133a13dc15d8213159220645c08c2e89ef076c24c873909ee07bc61b44f78e7213dc61b488b8bba4e9a27bc2bb04261c0427b85dd274e0aec10984f709c2076c24c868b133a2b2444587391702322227bc1db09321ce427b89c091171d1c335888b2f5913de469868b0556084c39c87090e024e9c1ed83a915760d5cbde83cd016241621b9c6e101624ee215dc49903b60aec4ee8c168577084c1ed8a490d160aac24c821303b61384390870107524e9caa1970f0f3e1e9c564832b09ee20643348d3927ee198c0e182bb06e6089a524c7391a7927760f78c6893b307bc0ee468b84261e9c24c81db13b21a2c0f78c168d171a2c4ecc2130e0227642eb95711682084c2eb849903b61c040f793a7169527664ec89dd09c2) (ReplayFast.packedGroup 6 0x33d66f186230c4a18a4002820d0cfe1a6c63fceed07f62b72589cd7f0dff18943828de30e360ce49db86a90d66188c31486ff049e1cec63f839d07322b2c59382d318ee1ea452083fd16262c5c7614c7f97121c146f1871b0672188c314873b049e18949db86a90d6654fc1698c7715e629e467a87a907fa31fc34d8ec3838a3992711cdfd1c2e192c7044c778d521acc63b46ff8c4a1c146f1871b06724edc35486b30d4600146c082a5071a3a1416a82d30112037c37f4e1d9c3a37dc1a68e229d0b2e341ce8b509b030b945c44d739d623a141a68e0496375d2472043438c4a3b0c6c08d7f1706378c38d87051dca3abc76283dd06862c6c19d8a9f2b6a39da58dc6251636188c6b98629041a52745f043438c4a1aa435986a305ca0a8415293b706853b96312871b2a7e0e746434ec39afe18945c1871b0c46001458d953f190e19fc34d83991db13aee0f98e6c9cef380c1a68e829aff189431482ab045e188c34d867f1d2208646bf4e5d8cd62e2a72bc66b1921378e34d8de29c670f0470dcc8704322d426f1c71b08021acc1fb83870d52102c6bb82d32f423a4476c8ead1dda0ab45a8837b1c75375e40b8e169af735ec729469b8c4618940e3869b1afd36166c2847708ea3c0a6c2cefb1e2d360e31186272e9535ee720864b1cc935de31286292e31285e312862708b5266673b852b1bad255e4cc8a170432255a6bac3292e89357e6458e6498bb35e462e8be690bf217c5d24cf587320e946494b2599ea05f40b98dd2962f188c3128b25162d093e3118629049d355e721827f1c95354ea4583a107362e926a6cd911c860a0471e4d3b9bee36cc0c78e189a3b386c70f82811b1d344e71e8e470612392a67ad37d1ba92b7635186b305422b747564ced9d4e39e41408da899733a4c73682811b3532ae7388eb1061a378a56ec7050e360ce47608e7d1db20c2413f8adc9953131421e4b25964a19ac58d4c8baed238f2644c3b504111a0e311862500ee01d43414c6d81f64d5a148c6230c520a44127c24f041131760f98b20988f39e43168ef4986b1ac431186a30c4e120426c84409837373c77682b11d59302ebef8c07890e14225bccb791ac92ff6bf38d2097db2fa40868d2297972fa45ed866b17c12ea60ed98c529752de65648d1296cb478490182811f0521ae5648d648037006c00c801d003e274c0e3886b13e225a41958d2e963b1d04393832b0a265bda583c32b0ec52b8628b955095731d5c28d88f6947701a4032859c944b1b74b664a1f8dc61d54c364a1d807e5faa50dcf991f62092c1134a1985ea397247bc04f00a615ca435c9c9138a00c22d8d59f14a116063889486896b0b941514451b1be4bb2226d8230e221c7451d438187a611321bfc05308a10dce0979920838f071c645837f1aae287c50d837307b228949b593fb1b0a2c7469d874b19ea0e0436e8391075a16646c1438186fe355c1c08cb9038e322c1b98a1f143628946c29395288e30d46c184b517090dce55c837f1aae071c6458a1f143616c44358373077e5bec1c883ad0b0112d6ac984b486e736141c08cb906fe355c1b985e911ee2e141e9932f121f16f43d548f786fe355c0e38c8b070232e41b985e904e616cc3d5486b86fe355c2d881c71916287c50d83db2df916c655c81c719160d5c2d845b3875a62ec38483868b63286c1bf8d57143e071c645838119724e649aa96f107220eb41df83db0b0316c46c14381838e322c1b9886b07020f642c08ab887030e0458e85b3012e23da2d9c3810956071c645837f1aae0dcc2f48a1f14366254b7d85b3075a172247bc86b121e23dc55c490f838e0f6464548f790d60dcc0e288c987fa3e12435c1c719160dfc6ab8a1f14365bf41c08b1d038e322c1bf8d5706e6287c50d88c9157228949fd8d8519ea34ec36e944f0e965afc43548c986e6071c645858186ae07141c08b1d012e0dcc25585e919ea14042768fcf2c6248fa1c0c3810b012066368878e8b03071c9b48c8a8703071c6458381186a0dcc9b587a507ae2ae46c295c1170a57e448588752b0e33d21c0cc35077e071c6458d830d860f6c6c295c12ba61cbc1d78be2838f34740e38d8507020dcc40c8cb91192071c6c2837f1aae17a450e8a19121e242c486886f0f7223dc55c85d919ea1404276944f26ea4dfc993814b0b020fdc1fd92ef259e0904bb048f7903232e41b981c526ea33d240cc81906fe355c46481c71b0a017c2de8ab90796243c483938127265cbc5bc4819838e2062464c1c706e617a43d58d1d1a760dfc6ab837311ee16f465c88c9121a1ee49cf8cf491ef0dcc69d960f0bd2165447b931507320e545bc48f786e6347469d850f2c1e17a42ca88c91212241c203888727020edc9228ae117c61cd4c3748c9838e361469d94c719e9206631983728f77043488244358bd213b42809344838f1e946c1837f1aae33d43dd8b850dce0f7cb748c351a7633d40e3837f1aae56dc0b28ab90bb625146bd8b6508691eee0e387bb07c220623ddcc350782071c1bf8d57323a1eec2ed88189127514cbe282b88f7734ec61a82ab128a35ec224821926464a84230802f045d1bce1798b06838f1eec0e38b8506fe355c1b985e90bae176c3d08ab919ea0f1c058900b29ae03148dc80e126ba45d42f591ba838f0dfc6ab83730de62c743dd85d70bb6))) (q (ReplayFast.packedGroup 6 0x2041df86a90d661a8c1e183cd16a20fbc3ec891f85ca5c7c15147d9821e02044618c3907862e943ec84e6920732141e18ab29187043c1df86b332251bfe1b88b328cdb29040f98e6d06c22b0222ec6a90d66013402882da87df1aa43598625276e485416940818c4a18a422e822f1bc60d7461c810f077e1acc311954301020fbc1a583491bfa109473f8871170625445be8955171a19b422e86250c5208bc359810f077e550c61c83ef06920d2c6fe8081084a21c437f8e828cdb090438d87050666101c6ec93af1c82051433694f690e339fc61c810f07820f341588a791b7206c474744259872043c1278d810782323a1f7c45d0c461894359810f077e550c61c8629045e378c7408e3316fa2e0c1f78e5d08490fbe312845d0c5208bc6f18e810d66043c1df9543187238cc040835d0c461cec1da8e851d5d0206312845d0c5208bc6f188c31d02255c38d82bb0e0a0cf40878c3906a6380407d941501020ce435983bf2a86386c1e183b51c662b2c438866907de08cc2028e93197259bcb368dbc9187378c0878c390e0a1c6c19e86250c521174117834b06925ec46fe48719bc6043c312862908ba08bc61c869b0849117608783bf1bc61aa4359871b0c4a1c1422e82d305ae4edc0a78339067a0ed4b3684070f0630e40878de3162e353468e81731b360d2cbd88d8c8f0738ec6d781731cc9117608783bf1bc60b94202845c8d2f3b04ba3834b1bad139e5798623190a378c314820d1d762e9222ec6a90d661c6c3828a9f0672093c169435d800a30e40878de30c4618941ae83b70cfe1a6c54f84259d820d2474843ef9cda39f41a4814f1cd10d7631480050c46083461c810f1bc6189433f869b1d820d24748834315ba1e3478f41f59dbe3932087c623021e189461e867f0c4a043c6198623185a19ac0fa8c3f1dda0fc448f8c7e83eb043c6f1871b0c461a8c31286290e0a00143d48ae70d3619fc6138eed07e20fec1fe8c7f0f1e33d476c8ead1cca082419d828300fa23e46d797a516bd043e087840503e90d0e3128629049208aa133cb1b1c8d087e38d97c883eb099c10f810f1afe378c35486b30c4a18a4313834307ba31dc75882d71d320d7411593b700fa39c422d8407006e3b74726846b029203640fa827d2cda21c21a1c6b30d52087c087845d04ce087c0878d7f1bc6230c1f78eb11d320d74738940d006e101c726814901b21094acf83b506851096311862517c22f6c4bb8eea87df043c10f88c307ae0fbc2128343843e0d0c0878de30e361c141de966d067a56d434b84e7021e0e44311890314f22acc52082f30d7a1cac3c1490382ca2bcc6a6818902e63632212c10f043e0f5c13384e70722188c1da8ba517b6297c17986bd0e561092461c6a90d6618949db83f105a5139e133821f0686043c5f5959f076a324c59384e72cda21c456181651c4e34746c783ef06662c92438c62507ba31dc74c8d9f276e0a04738480b9bf206546da4267821e0fc41338de30d661c6c758838f0fb30d8464846979c4e0b2c70e44e78d521acc22ec3f105ad099e10f810f04ce0fc41ae435f8d7a35e21aec6a90d660b4c0a78eec84cf0de41a1810f06020ef413e821f1afe378c35486b30c4a18a431383f1080e3ac41698e991c9a0d741af822b276e036403e8079195639c416e8817022a00dc40f8e271c0a03cc3f1967d0312048476e853b08b9087e6bf810f0fb20ed459982ef07562d441a18b8d0c462df435e872b0c4a2e0c3a883911bc61ac4313880b0efa647c34b869d04ce23d443888c327165cbc10f8a5716ea50445ac846116de11249ff8eb71d3a139c11b966e8fb3240c0878d7f0c461f64599837107e239c23eccd7f15960d0c5c6862316fa1af4395810f07221f62481cd7f15960d0c5c6862316fa1af4395810f072218a410687d987522d44179878384c21e0a1a1c10f076e0d0a1b8cb7d03e62b2a1a1c629000a188c106834318ba39c21a1c3f1021d053e3128629049a08aa087cd7f1bc60d0c5898ec5021e001467a871b0c46189431486270e0a0ce454f873b04123b24741410fb1c6378c7578e770e1a1aa438c86b30e3618943828efb1c06043c19c833b276e56d40d781b31c4a295463682d516a205a45ba410f829e2ccc1ee83fb1d2a043c06780d51b7e1bec6ce410f9bc63abc0a78b331df6380c1fd8e9504820f7452f8beb0c462f6c35e872b174a043c40f890305b9043e6f18eaf16660fec74a824107ba56d46f0814512ee25cc31188390fb23c143e083711db2118c0f78873021e01e40798ec298db1c6c31186290e0a0aec19c833b2b4231b2782c97317b619b43e04efb829e378c757871b0c4618943148705008e0d3409f8e83045608bc16593b5276e08c41268dbf1d2a0ce476c80cf12e62f6c775c66d29e9053e6f18eaf0c4a18a4180835d029e3a0c115822f05964ed49db80791b7e3a546ef8eeb1c06389404381952cdd3bae07d8ec2829f378c75783010c4618a41a68e031dd63b0c03c814f04165eaa775c3011bc63abc31186250c52189c07d97ab2eae082c764ced900fa192c22d8ec89d8704bc0d28e4b022a5e5a73bc04f00a239da589cb131afe1c6c67a8ec32a7e3b967728beb073a2e92772c3a3072a324a761cb8d07462cca6a9c71b040a54fc565839f166508166a98c93040a2faa63fcde318fd) (q (ReplayFast.packedGroup 6 0x15bc9ab80fb10df101c437817902ee3672437cd8b02f63782337cd8f019600cc07a84b31b0638b40228e2b09be19bc6e98183080e389235fc5f90cf119be7158d831c5a599471884730e1a1c6431186250c4e1104c0897b1095638ec2b78df7028214f4667866f19a112ce61a974e892b01ecba741ad81ea18949f180f515062a4407a8a7f01ce025438687190d661c6c31186250c4e1254b3285f9099a10f4054807b287e001433c81ad0b8a15bc1c785db01021afc3a584b3189a325c6738ce119c60e74361872b0dae5bca259c74b096618946799459121a1ee42f7857d19f512ce31186250966326c64c8c410dae1af446744b38d862a6447e88f510de4d84a9984b295335b04aaa8c4e8d7f188c3128ccf19a2325466b8c490d7e1b5c3a488cf8e560e74b794495acca1fb453f8a6f153238d478788cf08ce034425580450c4618a478f8495156e082c73c8037047e5d3c650943f1bde17a40a39808956f1814aba449594fe125403e974e919f061c0d3842f1c221f3c07b87e32d39125671a87190d6216d4359871b119e1252537c6230c4e110224ac4950e1a1c6455b816902ce15bc0d38a6e956f3c3c24a816902ce3124537853d034e384224acf1f0c4a18a424a8cda952303d431186272f023c6a53fca7f0c46189c54897811e0d2a6653f84cd1e0d2a4631293e309be2a0e31186272f023bf253fc6230c4e12046544a5f9e12137c77f4a178c2233324bbcd831cbd25ce0af81d692af11e450b490381ce075a3f6c6230c4e60423f5c6230c4a33c4675866f8cde21f239dc5f70f1a171224ac64b04563a3207acef5092a03d237fc70d0e32013c029856e8d0b03dc0904683809a571a1b8c461091903d607a8e4f06e23bd439d87aa8b3b0ac4b3744a3898e17221c4c15b02df121c2ce40f586e21bfc07a8de50c4618940ab81c702de075ca1f957501de038450b86851de237047778ef909be25541c4821f19d105be2d08ef70c4a189c0c381ab035a069c2ec84611b8238a476d8e071dde021c07b84071d8e0dec0b787eb0fda1f8c3e8969d085e3bcc2518ef086e33bdc37f85d70c4a03d46f285db0262381c3d08edb06e2393c0c88ab50c4a3bdc37f85d70bb6189c2308eef0f423b6c07a8de50262381c1b88e4f03221a0c3118903153219ac33f8ef89207189431384611dde1a0c07a8de50262381c311853d08923bcc53f815b0b3a19ac2458ef88d072adc54e844915050dc677b87a11db61bfc2eb80f51bca176c35486b302ae103c0eb840d0d0603849ae8eb51df2370416b8ef306e21d745c246ff8dfe240a4aac6230c4a5dc24a8c0fb2829247eb5093ba9207170c77a48c38602205a37fcef50e76393c07a8de5000a202c6d08e2902f61bfa39dc73b1c5121c62638e969017039c9dd87d9804a5a8a39dc1750dff1e34763466d8e0a101c3c7458d8c4a189c54840f581ea5e1224ac5f71ded03d607a86111de903d63368da101ce1bfc39d8e9b092a3ad40a286a90d660ff476d858d2aea075cbae815102be3a1c1698e071de60ab41a48cb701ea2cec59f88350aee59c22c6c3fd0cda368401d873b020e1aa438c86b30e36189431486270b1a014411782d70112068cb0b458d8e763a6c24a8eb507fa3b6c3368da10dfe041c38d87051d0e31dc15683490b1a2ca2336c17d1c9e060c336473b881e5e1237fc4951d6a188c3148301061a0c2c7398ec70532083234dc249058250b234bc2ab05c119b62038ec689cf188c314873b076a5d5a24ace292f0a05e41ff8ec688bb1c6c382829106764852212c08901410fbe16d834305ad0dc6312862905560ad41178e8686bb033406c8dba843f19ac0e34205821e34ea0a7c36115dd043e4058189031636c205ec3d7071d020624a8371040a043c04083ef029e087c336408186e20aac05e808106ba0e446a9410f840a02f40408c39021e0efc359871b06920e3c273420586e202f4040835d1872043c1df8de30d521acc1bc8205084a08441a482d3080a3aba212c49501020d7405e83791bc6043c61c820507de0d0c35483710d660efc16b83bd077e104475781a30696380a1f7c371021e0efc35486b30d2e0b4a1b8c6290102188c05e820d1872043c312822f084a39a41f7837907820dc442f44258c52020431180bd041a30e40878de3069239b437f86251872043c1df86b30e360e3c71943ef8c4a18a411780810c4602f41068c39021e0efc359871b1cd20e3c42f83ef03e62bca05ec0811872043c1df8de30e36189431495f3017a08bc42f845d16a2386c740834b1bfa21c42128e6906121a5e2028e8288bb043c61c80bd0782117404083bf0e3657cc42f835d171a0e5c31183ef294e23ec45e826f1715117605e86251706188c0878c39077e1c6caf98e5d07df32141e08b7c817b043c1df849501021aa435986a30c4a18a431383ef08ba0b94af582d3054602f4115814f007600c403e845b0d2e12540408c39021e378c3128be1176a1a6c7608f010696112470b812d17911a6e04086230c4a2f2a34bc6a9021e0efc35982d3029e02041f78c391bc61a6c34b466d821e0efc04083ef1872378c3118625174a321c6428e570d2d1256311810f1872230c4818081077e378c3ec8a5f14f212541f7866d021e0efc0408c3911861f6453c849507de1aa435986a3123d1f660878c391186) (ReplayFast.packedGroup 6 0xb0e16c8da30a7614f46d68da70bf60e2212ac0a101a60a446c6805b2f2a03346c480fb0d3636542208daf05b2368c3258d8f03120b0c0308415009a032438d86250e0a362c197853d1b4e121c12a845d1b360cf46c9830d069a2e5a197c32f11c90b0e03086230c4a00fc500862d1b250a4606980a11b1e03ec0668d892f2a0e1c14880a101a603ec0668d890d3636546c980612f2a11046d7862d05b2368c32586230c4a0b0c6cf818d155606c46d643879b1e1a6c6ca84411b5e1acc38d8d9d071a0e1c6cf82c3858622846d643878c4a0dec643864b05b2368a050c0db014203ec1c384251d9a05d471646738586599a193c05700b203241a99698814303ec1a180cd01420c9c16c8dc300c203ec2208dcf0c52188cad08db70c5a36e4325840b1b8e373c31186251b7a1d746b74327819a028416c8dc300c203ec2208dcf0c52188cad08db70c5a00ec0648625090e0c9c6d883431b72192c50182551b7a0d346144327819a0284b4a8dcc82db1d3417987b08143013401d8089282a03ec34d84410c52188cad0805501921c6c19380c30556231433982d9014203cc03086b10e3218946fb8dfb1bfa3824711855703b21054b4d8c870b6a05b440742d98c4a189c16c40a1811203ec01d87cb01425e5a339c0fb01120c9c01d84411c2e38ec3e581711be905b603080390c4618940ec862d0f5e05b46a5444189121faa193c0fb0112013401d94150c52188cad080f30aae0c9a1aec41508950c9e07d869b00ae01640648e791d1a38d40ec818901860aac1618ee706a606a6409811e81f7036406d835d15063a8404485571d4d03d61a18d9480c303d4b3280f50c46189cc08806081e35b941de406180c21104339806101e208e40d4844101f635dc6ec817d1b2903c60d48061088203ec6fa80f12e6e0c9cbc8467381e2188c31495a11aee5e4a0d4c06108825cec078cd7701e1018633980611b4e2c6c07d406181f601842f580f50352360c31186272f0238b43e9c1731b49018607a86230c4e2adc03044f98fa6220427c406181ea06a46c180fb13d206a407a8d831b0a11044ab893f01f6052c1ad8b1315322b74030888102e6360c27d8e2c95bb24fc07d814b06b62a64030888115b92c4e6f580f495bb03d46c184fb1b492a6601a803700662a646c5493f9aee24fa4f4c0c9070e5e5404493848ce703d46f581a8888303d40d486230c4e2c4c56e84412f0236ba220c0f503522c4c56e80fb0ce6360c6c286230c4e1104b3584ab099a368c6d38da51b36012c3ae85eb01b627a4bd88d8b006a51e24f4cda30096369c38687190ade363429e89e900b92c4e35986230d46189431482311626090c122823f04723a4c7368e8104120a449e94b13846218943148ec1046e08ac7484add95ba03ec33980f50352360c6c28b13162d2c6e0b98e30962f03ec069803301ea188c0b9966b1b06188c3138441095638b4a3c804b2ec65ec46f34b1382fa03ea56ec0fb01ea06a46c181732eed2b0e006821a92af255c07a4a999b265cec6cd41a9835203ec24ace3502e237ba0d4c495298a06a407d832912a338d40ba8ed28f97013c4a841a98f9606a478f4495892a03d2429c85305b92a0e06c80d31b2d29be0a5813d1c1d25de29e87c2927f012c0248e88919f07dc77e4673829612ce0a48eb8870f036c6e241ad9e2e3b8c78041a9aee6071a07dc0f501f61f2c0d686732cca125407081a903ae186435886a30df612ca0d4c4070e1a1ac438c86250b6a06a40d181ab0ada4fb4249840d0e361acc1c388cf1a4e31ac0b48e34919f5dcc78f489f9a4e306463581691c3919ce07d81ad0f9603d42038611081a103c38280410d661c6c31186a30c52189c44f97812e9e3284152807d0ce5227e38d87050676230c6ef87ed113e37d2461c6b30c461a8c314820b041a55d452f82a4913f3b6435986a3054259b40c18dae8fdb189449f977917c506b607d81ad01ea372431186272f0236246d9817b080e36fa28ac0f70a291f2e3f680f481f703d40d68db50c4e188cc0889771cca29bc71e823f006e013402086250c52395423a88cf2cca396454c8e43150603743e58807113e37e407d941501123534b8c8e41118657423e5ce190f96397c31186272f0211046c884ab010a5ad254cce550c46189c54c80d71b225e0472f4a9994de1a6c4678e410092399472a84751c7a08fc01b8a990f7e20542058e471c82399411f86232cd65ec46bd96611bf12a66b328e5902825ec46fc48cf919e2a6255bc4ab08812a665928d90919f233cbf64a839c8e2a0c7324a6f9cca29bc723966515233964541c75d038d29fe6c88b351c9529beb9b973b064e375472f8a6f099a5fb2537ce4b0306364252fc6290c4e013404480310e321c6c0d1810492ab25546b24a179e16137c78048cf899a397a1fcc19907f2367a3f5c6230c4a532a337c5d10bba075a259c4d914dd07de787853d1c2106b607a81ad03ee37ac72f41f79c32011431186271b2200cc59280cb02f6599472f8e4b1cb2360c4ab8d75246e395472984413022391c26f84ab1cca05343ae87ea835b02ac07a86230c4e06b425996651b06255c33788cf14fe5d3c22097b103ee17a42fc849314be285a0fbd7b1015650fc0fb8a830bb6579a541c90f0bbd29fe07a895710de19ba467c9572cca010438687190dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0e08690d4862b0d8417783148d03011ca744677a6fe4e2451246738dba5bca336c2ef06c22eca32fc28324b5185e28b96ce8c2b428c7c0817722f1183ea90950485b70eac16d4607832a44c22fdd1db061e48222cbd175203644a2251d1df248618b4917445da14a61ec8bd444fa466614c85242c387720b0a220c39f02d25dba213cf3f213205cc84144258292436220ac7571ac1006e00d81c6881311249fa401b8036274c1ffc9a703de26221fcc99303de26ba1a1c34303de268c16c89ae8687261416c89928037006c1a143b387660b0a1c4c6bd0d8a24c21c3c7232dd9006e037806d2b3e0ddc3d286e707ca09cc01e804100e20e2c1c787110f4e1014203859f05ae0e1c2e1801b13b60d94975401b80de01b41bb803b003626044eb992f12c50e1e03580190cee030200dc7a70e5a006a1b2c99312e20d845174343932e28c44ef959f12ea0d8417783d70e4e09ccc3c838b07220eb41d58a33127a1b14b10432f8e4a0d92193d37127b10b6e172983085b31cdc43642c384d21b44ac440e380a2013435b86ad05b50056316801513ed02ee42981cc808701147ff8049227a5a3470a8e13008601dc07182c905960b3405d915d0d7252dc4a281dd14560f4448d40e3808a3ffc02180df1eb6038c8a28075009244f411387e903ca44cc1518281126d010e0228fff009244f4b468e150086030c0148027011e024432e986908b5010e0228fff009244f470a8e1305920b2c166887b22ba1ae4060968d083a123c0218911138e0b0c16c8681044a25144c5803114560f144d482fd2f910b66022804900961154c4b8a1314561b6421342c39222107402194b708b2197c111822500fe50040af81ba857f039423d97a908b50a4615782dc84cf11d4a7a421da7d257ac11341f7ac86076cbf0410f8516552202cc30d21dd015e2e48cb10b85015699b84df2665005e05080171bf2015470580dd081e37fa02ac05500ae5e3c02c40f58d4619b202cc0171c21015605080171bf2015c03084230d621a8c30c8e0b01a236c4bf6861109a5005e00b80550c32015c02a80f51d2e131cb368059015d04161a697f881eb005c06480f502be075c02a8487020a1c3438c8597081e02bc16c81ab0ae503d608280f500aa005c02b871b0c4618a438280fb0b1a043c7878efd03ee0874ad0844106723c7c65082c319fd087600b8105021e03d402b80c9015e1a8c35982a100761c6c382821d0676230a10ec1572f4e075cbae8c772ccd043e2038016820b001402a84a300ad03d62068016815f3a9c0678dc880ab015402cc40f002d015602a801700ae00ec02c8a5f0df5015600b805701921c6c3828055015e00949dd8ca12dbe015c00b8055015e032401293bb000a1a8c35880610846028c26981570c4618a4ad080590c221c3438c871b0e0a170c0eb81ab14a902be0ab871b0c4618a4382805b022a0164ad084030671015600b805700aa016c20480599d4a36ec0688ea080ab5cec00b805701921acc01283ff08124d9200bc05701421c64359871b0c4618a407a8e1901ee005c72a80d101ba36d472180890d36016cb3695a1084a041413e838d021e5d147258d1304ce0e745c740178142386407b8057057e028470c80570c4618a402d8db5019e021c72195a1088238f41a182d900c2028472984151cca015402c80391c8235ec0ec80170f5e21a440796a9015e087207ac0570142018421186230d4618a43828291064e016c6da80cf1c8656842208d5f01ea001474b84c7080a1e3a07ac44105b203d2193c2910142015c15fc0250aae397a148c0a11c32015c359871b1caa034406e8db51c861a6cb3684251c820014725838d0ce639341a9837b17e9043e0508e3d0d3639040ec871b0e0a0c0419c95d110060c9c1f98e4c81eb386408786230c4a18a45588d71036e0afc6bd405b807618a4313868280af03d402b805b01aa032c6dd80a11c860324148815703ae06ac755429181aa376c0bb8e1e80b70a4402d80fb0b1a03d405080610846188c3128441065e0d0c2048df91cb239946bd8e530a7a34cc645973b16490cbe148844100b603ec2c680a106860cbc2078e470c4a39647328d7b0eba30c2197c343081e099a07dc70d0e3203ec2b742c380c2188c4cc852b065637d46e8862d1a6d0a4614880f480b703d402d829181ae028472a80d5081e3a8202dc48700ae0324284405781ea028402b805b0c2a181c72f405b81ae028430b8e5480af03d406b80a10e1a1c6402b856f0ada0b643028e5480af03d405082910586016c19780571bf2183c708432f9cb2183c787405b80c2108c35886a30c1a136a02bc5e901aa032c050805700b6018431186250c3236d47218e5308821a6c20a853d1af6113c6538d3310c210a444b858a858703d406b80a11caa3c1c2fc8f0885231894313846081f711ecbaf40f581ea368c0508d9105b203ea12ac15703ad03d60508d9101ea21bc6c740f59b1a03d40508d91058603ee6d280dd081e365a07ac0f51b4a03746cb80a1081e364207ac0a11b22018420a8d8d00ae016c07d8d89019e365c2208daf1b1e03dc1fc81210fca2194227864b01e903ee0508d91019236b40ab81ab0c06075a050c05b00c2034c06680fb01425e546c484410d3636bc6ca82d91b46105432582911b1a363c07b818904aa0b0c22796912ecd) (ReplayFast.packedGroup 6 0xc2c3bf42b3808200ec00c89b70c8a288c3b4801b129625a457b81f3126a0fcc36989a709ae0e5c131848f11a5007e18b8019136e071c00d801d00de19a41ff8a050cda0b6200cc9c50036252c2e68317003213b43d389fa803301ac00d806f003e0bac03884ab0a0a0064061896900760c4c258828105663cba189c6c704be01ac00d806f003e0bac3708071095614144b48645007a00fc75190c924aa3a7c189830f305a23f43be8a228b9b007c49a42b3803600f401d801d007e3d147c78fa3061a0abc50d401f862e25a43228a230e5e0acc27689fb0e620efc2ea801f0ba217344f294cf13e1007e03580710956141418b80190036030c01d801f0082251422d8055095a3cc22eac3bf062e006c00e801f00de01c405884df056a24642ea89450452116c9514731856613b44fd864514461b0c18b896900760104bb289a70e6202c448c85d507ce3f2c25693208e630c5c00c806b0036030c1ed803b0082414c2568f2c856725a403580710956141400c801b018600f425882b31fce0c3c186904b0802411a159c4b10c8a288c36189690e5e1da403580710956141405889190e620ac415987af11a223d49f947af92d200f46f48e9f061e101476547318c8a288c361806b00e212ac282831712d25d944d383e707460eac97d44b18c8a288c36189690e5e1da4370806b00e212ac28283170032006c061803f1cea409c058891929be23f447a84b111de0acc4d383e724ed1b6635b84d68d370c348ec468380da006c4a986690cd660e44a3467582fa05c47b0466d844e60e215bc263056d19163d2831687f3006c131826112450d0e086858322050c5e0368a2880b30164971830f21bd015602a905e85b319ac508406d838e0d0c18b82d9131219b432283ad140a0fe4037806d06ee00ec01f8969126a07cc1b0925f05063e221fcc06b003601bc1758441286a242445e806d06ee1d044b4893506c20fe2336c343062e1b441dc958904da1d0422089a712d20eee1ca84b486870b6c1a183ba8c8b04044d343bb862e0b6c1dd84410dbe24e44c789ad073234aa18bc317144516ce187830d1f5514a60ed93a0896b0bc49c143f98e4a00fc1fc92510c5a1d821ddc03d007e0eec33a98308883006c4a54059861201621ffc03f0082617a1f9c03b007e09b41d59706876704345544317862e274a1d0c3a503f10c5e4c4801b1296071c0809435134e242416d88290f5a25a216dc03d007e076c1d493a085871cb436194ef279902f601f80410d96191a00dc01b0586071c39182db017a0c5c4c08101133e567c3368962862f262418b82c3074a0b6a18bc01b0586071c05e8101294e23d49b083172b3e28944cd43178586071c00d8741017a18743b582db062e25a21b2c1db0802631218bd38707420d8417798a8817b0b6c00d82c3038e1c8c3a0876b00da010403783b311f622f41f98377017a27444c2896506c20e8418b8762817b0d941f9803f00820ffc32286430e121a9c4e98969076623ec45e801b0586071c391874108821d8c1b080bd12f5110616182db074201bc03683f306ee0ecc47d801b038e1c8c3a0876b0082262418bc82906c20bbcb6a83170a563aca1ffc3b311f622f416181c70e46006c3a086690ec20ffc1b0898887ff25a41f9c01b038e567c1a1c343134d0ece161964905b7071c00d83b3125a0b6c4cf810113010ece16181c70766567c16d89252b3a23ec41487ad124d0ece4d383658036071c1a1c10113110b0e1a183f306ca0b0c49c436587e60d0c1b282c3125a24ac1d983ff12490ece161892d076624bc288801b124e1ea41b08b1c87e70d0c1b2803b007e26f449d82690da612d21a1c34314450ece367803b008212842de84da86870d941d982d9141226cc16c89d107e6259400d806d00d601bc038898506860d8413983d70b6627b43d4851116390fceacf834287670ecc1f989d312d20ffeacf83fe87e70fcc01e803f215e04344e943f387e60eb41db83b3003607cc22043f3875a0edc1d9801b07e611064ae810112b50fce1d683b3134e006c080897d0e4a0fcc220878d007600fc7c981772309110601e803f088214a44e543f380361d043b5803d007e04343ad90b70b7a27c21d9c03d007e275c4dd8731076625bc0f983f3075a26b4086844113ea14a62de90b687e70ecc4b7839f13ae00f401f938e8767006c01e803f076e567c1448337135a27d41cc898f07ee0f140b491ac86cb006c01e803f06ca274c1d98429058614a449c898f0d06567c1db89ad066e0f141cc803b007e010493692f71f720fcc57a46838f6e25ba294c2c313a610a4036803d007e01040378529124e07bc494959f075a0ddc492836121aa498c18792d88a5326244e981ef0a52567c4d3452993a610a4036806f06ee25a401f804106c214a21d9c36513a60b64036806f141226141a1959f07660ddc4b2893106c200f401d8097021a3cf2294c1f324c50fe601d803f0082498c7d7828125550d964ed8a2f0e4e006c3a084ab0ed601b401e803b008201bc4c983f92b3e25c41bb83650d361a0c7d78f3d1b3214a429596c48d3701b4038859f0b926342341c9db145e0fe4acf836500de01b41bb8971007a010434d8683007a010497584ad0c264bb234dc9db145e0fe4acf836500de01b41bb89710d3612b401e810d0c1a435a34dc03d0082)) (q (ReplayFast.packedGroup 6 0x1e9469040979a5e301200fc7a9075a10a433d844306021e945bc809704da1b449b584f70f1e1c24a9f95f3007a0ff41fd9419274a0d0468b801f021a3fa485290cd218207141578a56803f348c6098a9316ce0d840e2801e812f1e9469087a5075a10a42218b21272a32f4086839f012e43ac4888fc088531e942148d2080db1cd417783610e8e01b2214c1c708521e944088737185a1e944088737075a1c24a0e8ab30b762b2419584430e6a0d843a381c50c621d8a408c5bb0656110c08687350f4a1edc17783610e8e35e4364806d8ec623a4442882700da581418c47b78f4a30e2214c5bd0f4a32f4221810d0b761e9421487b726d62de455e81c5038e0cac03688872c251ede22187b70fa31e9459044438f521e945bc87d109560eb45f38a192b3e0bd455e8b891022077422181c5164230741e68357012e23247e548118f4a0ebc5f344438f4a110c590967917cd110e3d487a516f21f441d68abd038a12ac13e809708863e0c2df886e88870eb433d87a909561e94b18943f07fa110c32b8fcd178a10a45ed47d18f4a32f43d2828917cd1f3e03d953a84b3094c12c833c8f331b5cae146f590be0f141e78b2a8dd70ce417b82268247011c091846929cd163e0a0858f291a01ba34ac0db0ec61d7c25895568d271a5434998f884cf1bac37a884283530ea43e8400d8486099a005c23510221f3c059800b001a06a23cbc34b0249168e3a6879711561dac28885a30d2a1a64a058d29120d1e5e4868797121a1e6436e874d17fd24b62a785de870b0bcc0b4838492570534bd74929820e0d6c19d48a38b06228a493c24730c9142e244850a8cb319649db4925994258c47a3492383a2073c03f4919893e1082488c0a701520094b0142fb8d961ddc35c93cb04f20bec0184889806600dc01c8035216e3cdc26690b28fdf14e439a87ee8fe31cbc48847ef8a1e2222282c4810a090616019803502d21fbc3f88184918b0f644624911806e00d41cb99068fe31fc4288888730c11fbe37886ef006600d40b481852eb61fba21ec02f03c2133c21e4901832e04fc1a588132fee4f1a3dfc2b10f7d1ce6116822f00fa00bc22d401980321ce2477c019149123ae00c8a6086ff00641bf48e18032628a43cc01910f1132e00c84ca91bf0064b7e48d380325bea132c01904c9234600c98cc91970064c2c44578032115a462c0192fa513fe00c84fe91870064a1047f780321fda452c0192de1228600c94b8912f00649ab42e780320b9a445c01928dd220600c935290df00649aa486d80325052434c01926a1219600c93c890c300649df4031803200c203fc01900fd216e0a089768f971b7c3e54853850609fc7c7484f91960f3c1e48bf2908753742d242298dce1b8c1144813827e047a379c3c30de5203e2f48b1c886b12ac21a48038eae222a3f9c72d152d1fae0bf98048fb71db44ce4291819e0a4200ac23f00291f4617a8ba88f631d2c3d845818e3a16021e3c3c70fe519c601b86708e4b1c944ca42179592085a3e5c74b11c11afe3978bb28cf3054433c463f82a21afa1aec3c10c7d08ce232835c83ab08cc0ea44158bae10523dfc0cd10b511361f3844c89330f7c24c462f87be18ba3d7c1db1e311d9e0ed87da8673076c19c433f83b60cfa19dc1db06751cf60ed873c8ecb175c55c4761804e5f723adc23b10851cc63568bd48e571cd4ade46c78e5e23aa35dc76d0eb51a0e39496d08cdb00e4a8a4645955e0182317c269195d17561998c548b9b0904b8d43318662537a2d4c39d193914e639a96348a67062c7fe4531846a5d32292c7010e0e15ba26dc51b273112c60a581490ec5112e8b084df22c90cf60ed833c8883154cabe43ff87fe0cac6b2857715390ffe5458a890afa2a3a1fcc4db09b212041f9c0e50a1102d60c48120801f1f4443280b5001e112a1eac62d0a562eea1cdc03301ae1efa1c4c11f109e0f521bec4492cad0d9603b80750d0d0c5e391872d1a190c4e391872f11490b6eb7f97ec83ef056c0fb42d9846e0d341b797f702490aee15882af253d02f681f9033055a416205cc2e52bd60b449f3885480e318442e0406f82820482036c5390dde14c2035c84928ce22ac48085a90d1e1e02020c6d1007f0a7c15281e1041500f61fb95f2803f405c8f382af23e9007606884df0171006e1a58d4e8033006400d82ed06ca0aea00dc989003600fc1ce801e803700fc020801f294e23d49c5806b11f622f401e835b00de006c00e82270e5626d43a386830ec101ae00d894f136a263a01fc03f003e5554020403f80d625ec4d687470036250c03689b1007a0d6c037801d044e007c020872b0d7a18743b488fd11f622fc46388bd11be5eb464398390cd218bc3b28525133d00f603589a7003200fc01e8337076a0e4400f804107f201c400d894b07822622038c9a106f9010603589a7003201040389561140901c6220801f0032076c0388931017a249c4958939073a0ace4da945f26cd01c6159801f073611044c489b528ce2404038877c8567007c00c803f00821aecb49838880e3564c00f406b85b6006201dcfdb21720ad4863401f8c8a288a00cc019062e25a4322801b00d600ec02080710f4e14244e2894b144626dc0e386e10e5e007c1598a050d96274c26b832b091e12844f8851126c653ac45388ab11d2221c47f87670a66) (q (ReplayFast.packedGroup 6 0x10a621492ad0476499a214c23d0482496220dc41b0852090c11a92928853106c94082392561106e11b824504824a2a1b9c30b061e49821aac37f091654b215ec2bd2ccd004611e834b2e4a20d441b87df100a004408f401b82760d2c00d82fbafee0daa04bc7370d925fa4a724019875a19ec00c85bd2d4a1cdc3d486c9003e071c4d6809707b20d549b494ff0c465f4425d857b05f50d564c6896d13e627541b082578a22203a04bc019075a19ec2de96a50d921cdc04b97d10982007c0e387410f5226b4c9a87a503ba24dc12b83572bf6242445e841b0cd2502410397a32aea0d544c787290ec6484c2f592ee86ab22f44438bbf11462f3204bc01f075a071c3a087a9135a19ec00c85bd326a1e9413681dd126e13dc12b95fb121222f420d866929ca1334214840f07f6025a00cd935075a19ec39b87a90d921e9400f801926d6071c0ee8937135a1d044608909117a106c3348355308219942c0871100790d560ee88c1121222f441781c70e8226b43cc837306a9095e52d8a8d0b462a8a00cc3ad0cf61cdc3d486c9003e00641df83d907ee095c2c0c595038e07743a088c11212221c45e89ad0b022a9c2dd898f178d16060e3895b177e340c4c7857d25e5106e1379495177d095e00c83ad07b20efc39b87a90d92007c12b98410cd2106c43581c70e82525474588e688371b2439b98410eee1d6433d86232d4a5f44c069801083600b438f895b0b010d560ee96b7177e0d545b043738b76263cb8181c514b5095e39b83ad0d925fbcc9a801f0f3200641ec83bf0cf61ea4b5297d12fb26034bed9541005a01e42cf812f06e615ac39f940b121a1ee44d683d904ae1d244d74841884e060442049af86ae2a023a4c1c706ae0cac9bf8a7a84af0f644ad40198e6e0eb43d486c92e1e5f44bec98012a8200649af97db0e2201d403c82570b3e1d242b786790aa11d261d686c90e6e5c3c00c97db04ae1ea4c9a801f03861d244d6c86b1a211d263a487990f2624343dc85ef038e5c0c2be8d0293531d642b74257af46104483682570c81269eaeb96cc86ab0bbc1b0821906a900669af838b00321c44357986c8033511c9b48018934740648b98195224d26860bc817b1e69109e7b28426933f445c8ba818f201526764ce8199031a065c7f6499d8b2e062c0c48ff480170abc00546079152181c0c48ffe915345f4303902285b304fc16c48319f3a430c0bb91928df304040e346e18a221a4cae5469f84321124418425f8d8a097c3b4849b0dc21be434f88a911fa530437795c48df31be437696ee82c704ac0b1499b8da21eaa4ccc133036d05b628b9501161905ae0b5816c912709a4366c6230d9a1ae2415d38b26c20bcc1e2882a90bb1b9442e483181621b84a29889310621a74656405d8eba01724cbc1e1040d265607b84730a2a0cac2c74993828e052c0a690968913122428448a38a221c9c45146958bda1a542f7498f83ba0d840e346078316181a4c4c079326d2616802916f031e44423d8c1690f61260630f874f0aee143c4bec44911ba22349fa497ba10a45d40be8f6692d348ac87981712379217e01389688c7318e442f41e783ce08aa4bbc11b28b606240c790108e931d343a4874b1829217e42f8af292eb05dc0b9909a82c7073c0b1497181aa03640678f7f03563cba4b7c96f154229ca4b7c16502ce31c24b4c02505fd259645885ee92c70bbc3a695ca925f0144126807e917722ecc06843b125d17360a485cc92bb078c106493b84c25f2a429c8531275256e1ab8a8c904b060c0c090a68cbf5c1432f827f050a3ea232fc65f1f291e6e058879a812f025c7bd92170306426a04bc82502fe025a4abcba1078a2e624a9cfc321da05f4911494fa61243b4295931692970a144a3c62d1629250e37a8b8e926f07741e78936927f581c63d493d946e059c5754937926e294249dd26f05023ef249cc2811f7d24de0ee83d10786007c6474935926a2ca41e98a58926b0f3c1e88a4290bf2b1c1e78ade8c7318e442f4931807200dc0198f8c86ab1d341aa492f83c6191a475c23b2925232638e82ff025a15ba45dc02d005e0bfa442d11f031e404a42fcae707822b2a31cc3c9078a2b121d8c1db05ea0ec431c47358e6a34ba421d26b25ae0c348704825969a4382408c2f704111f6e3ed88a68fa3031c06287b7804e01d41134733894a23aa341c42300c10c6e1cf8af2803f1edc3d4831b0f4a007c5f3431b94320c6a318c4ed19f1187636d98bc8b771c9c583431b8f4a2af418d87a516f2007c30e8be91a46567caf08167038a2e2c45683cd0b7518763d28b7902ce0714690832b1ad916ee3fc819f016233f2221c167038a51a42d3442984da4e9218cd5a5006107ce876830d24e5007e00f81c6812f426c0c08f4080db0d843a38762803f07cc3d4801f0d921cdc3d280971a1e3084195810d00d9025e0f987a90f4a2de418096450e6e1b24690832b012e14443b682ef06c21d1c45d89ef0d3263da0f9c7a51af2071c3d28c3903e60c640f6844286330c642144443a8320fec9b4431986361db41b082ef0e66187418087a50a221a0c4128bfd06310c6e00f87a51ab507ce00f87a51ab607cc3d28d7883e71ccc30e87b70eda10a428887a903e60cac1b087472d8907ce3e884290f6e07cc39982ef06021e945f6839f06362094a218b008853) (ReplayFast.packedGroup 6 0x2ada1f7c6a907dd240e12089de91df055c481480f8286203a021c04700851d963b288ee8453091c114444d8bb61132298c0490a61003606e800c97d71cbcb1048e18eb22382132c1db04c923460ed88d091971dd4465487983b621e25f4d0391fe2065c8024b859be22e147304be3a3b60a047bb4b27afae2c9a5f0c04b008a418a5edc3f1077259b45e44bd5890e03be0778508979306dc2a981bc96f31c04c5749e99aca085c5bc49e593d22792001c0032ecd2eee1a5834922752ece1578f9697531c343858b27964e4eea4f8c9f123b208f48fa42c985924f3a5c5c6890cfe01d412696ab0185213e4278b8b19220f0461e4b8b909e2e2a5d2c3f1102e06ea5c7c6a10d4e0b4a5c6c0db01b246625c2c1711c6d2e0e86490f11bda42fa573cb8315ce42940ba908a95cf2e0c0bf8ae6970743ac910817123652df68e8910902e2492a5b7cfd323a205cc9254b67a6d255241c74b5f9daa05d471b4b598fd208bc17b833885ff5f8c17f81e905412d460a190da94931e1c3d547f78fee0ef413b8a48969b53fcc8c8114902320441074b3f804e07949b24b01a6d255241c54ab7aeda5a8a509cf7523b247ec8fb894b240d0b9e17397129183284c92740cb9182032a541cab702e605c479e4a5794ae421c580917694af295c58081731e89295e54190a0861f0c3c52b40d781ae03740688f288d3f0f3434f4b3583ca089a599c4a10bc12c9e369828f0d7119d633a9188861f0c3c86183092155230606c88c0964b05dc0bc8fc0937b423c0c18f70936326f44d84b1d861a006a565d2cd1596033c83442bb85764464806819b23710aee58e82bb1ff12c760cc819522ad2b2e56592cc95e705d40b890ee93df05cc7e749a1ae2e06da4c2c0a3053a5f5a14ac295302525de4c28977031606247f84977a02a0654891445d93421172299c9ef12ee14cca2d42bb832e415205ec2bb017a2bcc9614b1ba1fe3f3c0bb91c6962f413c0ba90109627489c895819722ed2b2e8b192ed254a41a4558c13f15951b6635386d8955f2abc5588fc102e646ca558c17515612ace559886295731e74b584675957219d40b98f3a960f46dc87781771f892c060b8817d1ed12bde35186b109a52046408833a86335c3ca7f83189023204419b4af58e6e4af21f7c6b307dd2bce15a928695cf05e48bd4addae2e06ea0f3d3b703ce0ce2187ca57061e0c2c9284acb869a002a563c96f2365251e0238946942f0bdc19e49ef92ee4472114c1df045127964f789e524a208fc95849a1a956422c0b98f489083285c6e744279082109c4d08f5d20f12ae633a907e956f3d8c0be9080956701f4b454ab183023db2557d2211f0605ec8bd4aaba25e48ac0cb917a85770aec05e4aa7a19205e48cc4aa19efe05ec8bb428b85160a5c35c4a9d87c206ea54cc6a30d660a92052c0a501452a5e8738171235d2a3e352958295131a84bdc4a61a47e29848e349c5a49a474c0b8910a8277271409d41558ee60554b584a8382ee3dfa539c9450dce31f2530c17121fd19763b998390c424f4432e4a5f83c2083252cc6e705a9295e92992a9061a4312524c2fd00610b1e163913e8537451c96b8353251907c614d81f094871a94c3545fb8bf6424484b830921312646521899121ce0c3493749f593ea428234dd0950d3647d2521c99106160c2485a49f5a41a0c348ef4991a4ca435c18792da92b3012c0248045205d1fc64c889790fe22562245d4e5091627d2511c035007200cc7a149edad1e59a44f649bb9376288a4a3c04b128d28ce233846d22bd28c6120823b215904ee09d9071027e425a517ca2f031a06248a04a2fa32e06448884a2b846208b420d49ef93ca27ba514c049008e44824ddc0d91375288e4dd80dd01aa3dfa50dc035006e00cc79b4a13a3aa06248b54a119abe353458a4a0980c20a7c6cb8e951d5a252c7354a0588fa534a501ca0325ca455c1a6929c9407280c8a483492271280e1a58353251d267e1a583532521165e4cf85969403090411a91e693f7116431049f78c4e528a451c0df0112228c37d49d7808e275a4fac6870cfe094cc4e49db808e276a4dec0d9137926764a286e72a09165e2cb899d2002066c88649b1936226f24f9c189032246fa4e2c143138927c611d824123b526c606e89b093cb090c11d824113d249a24e5c9e5139527be4f489de93db18a438f410581ee04124f4c2312e4e106a4f2c46d08ea4b2a4efc23d048a49724edc04b009244da4ebc049008a3fba2fdc5fb06160c348ee49d593aa465c0cd911093ab06640ca914093a709144024425932610924e8d11b032246ea09dc145028604ec89249cba5a211c4963499f933a267c0c981911fd526ee4dd80d301b63e8a4ddcf7501ae47fa065c9bb202a032c7ba49c5829204f483949bdaca2593481d49bb81a6033479449b7a1720ad47ed49b5834a15ca41bc143106d26ce13a94bf05a926c6067901c88f3014c23c807e935f079c9db833e92db1d649db495ba69617ac9a74947808a3fda480c281128d230606780d51e49228ec4c80c290b7011c42d4837828e04ec896480f827a052c83b480588ee59623a4c2ad05623f6239bc0f7120116062f485811e39199632f86388b031dd43b885c28af71dcc3ba85e289ef1a8c35884d68467137c21796ad046512ee7c0817b22f10c960ed83250e3d)))) (q (q (ReplayFast.packedGroup 6 0x2b6a3afc7230ebd1ec6396872318c51a7634e8a248b4f0bc42d341bf935a1e9c0df479597d2334a34ec9070f6a58920dfc1bf1a7e31a437c8c1686eb0dd46824313878a1d3418941bf837e26b22c4c10117fd0c4e179839d105506fe42581bf07ba0c4c61c83dd0df2162434e83dd077e1be42c4874b2816242448388870f6a3184396850f2c461dfcaaa96c315da0e4464082ed30951a763a583bf2816241c3da959d17410c4e61b8bf116821e5460641bf8d3a0c4c43f8d87191a074c08082f3078a33ec3d888b71aba241c2e79381245a630c59183b5260206040bf8fcb21ea4cbcb8b85b92fda06fa43fc84b0ea6295c0e387232dea314463a94c70b9e2424483888f117a1ed4a6f8c450b723184c48992309a920ae415887e86271a741898d8718731be464643138d3a0c4c42544858a2e05a42428b0c862730e4abc831298731d4c52bc2f3073a20ac1e2887fa8e621fa34ecc3718721a745f8477d8c1a295a189c31318a258e4a63469d97fe531c48387b5141a30322d3c10d31fd16969db8a42842705a4109868f0b4d084e3be88f5288605a42d385a50d3a1bf41094bb990d62ee265bcac91a2107c636981f109ad10de21b803090ef034443b964e81c7129c25280e3006132c6b8088de95070f64aa5448585e21ca43b7848492a72a0c4a94caf8d26503a656c3d9075a4e6a654cca902ea05e48544ca9a11e05fc8bf4ca7a47e27bc8e34495892a397a64ed7971c95326e01393e905ad326622e878d084d25ee38896b08447088cb5541f383e64b824bac97b12ea3dec0b88f4092a7425c7bb817722e11986330878d104b254c4128f8502fe3d2a558c0cf15610ad615882b52511325e8da92bf2602021c828405980b24c0a64ad1ad21c205dc7db405980b246da593d043010e4aa202cd2e32582455493a80590e6d04168d692d7229a4c0c082929492073eac8688177234108fe481823f24d208ec9584985964e26140544b2789a22c9a619c7750d4a1ab4250981882db1d3c224816c93e730cc4f9922c992732fc2c18cd4935f092c4d78376925f203c41b90a2848711fcb31892e847f090c11f44f780c2108c27b4c91914a16d2645d211214a0c348f04a9995320c9414f4c85806a00cc79f4c7f998a15f465f4b138482090c97149918bf617ac4c845b39e7e16cc7c5418983122c4a602cc0520b2456c0ca91bc980b301480881971ff931ee87f92ed06164c3a341c6d32d061a0c26b49d193a245e491481972259294e63f8a5322b2065482b4a53832e06647fd4a45948a294a2cec59d18f6065c7ff4893912609a4b9e4c7fa01e46ec0cd911a8b3b066463d4087810e06642ce4c7d808e01147fd4193832606648bd4997ae2a265a619c9f3186531ee82d91bf032a4572638d32924ee4bec7e3894b263d31b60a08147029a41ca635c47708e64d2a5adcb5b265502d624980b51c25317695f9051055e4a6a5a3c2ad046a0b7a2c0c5812d4d283e507818d168d283e8df8193202527ce62e89f3223d192e019864b141d0626635818d0312455a635d1b90322446262ec18d0312457262ac34b10252746acc89d0989b416c8ae818f24593126461833a931326242084c4188160ce25b1c14116c530d60758c351d2d30fe33d967900812d8e0a6912492732d8c900901f241e44b455891ee84ff09fc9388939257530f615882ad206130c6618906a986b5524b3a4b5f96be3982619d17d032e44c2618d0690bd64082616c14b027a459a325cf730c963e1a614c07b18512db67068aed073e2e82425c84b038d0a161428b6c985301cc2844c2789421402610c2a504d20faa3bcc0770ef12db60ee95a715790a160ee83c50509265e4cb82d492b7256c926428587a229d213fc27f1f4a0a1492b4283a5ba4a641a6915084ff0a0c13f8f9096c72d8c06c80cd20792d8e90080cf203d2d6e8358193248924d649a86f51735192e3258f7c93a705344e944c5898a160c2bb8b6c898b2d8c2be8b5a89034eec2628027113111ee240847b08411b0635c97d70d81304e11282d4969f0e945674b05a6564c942f5922a957f2c145a7449d893a2afa560c5830ced12be25785ec95274c5491085eb261d29e692593490bd64d32425c84b1a4129b65608a7914da07bc5494a4b820207bc6904a45949629140f78a46893b127453b49b58bba26d43d149d58d661c6ca0946c7a37e43d40bb8fca878307745288a7514b62aec1e086c68c63304c8538f8502ee45f21e5c63119790f261e483cb13a9307660e8bb397660ab41588f2697672ecc7964c1d8e9205dc60acc15055a0ac48014c15a0160abc8c647498e9242f41578fe09827304c84681731e95304e0be81711edd1b2e36597d0980b06640cd911c95572aac6028191031246f2602d11d031a456a5fecbfd240603547c14bfd81b2034c7d3446580c211c42328f0097871ca43938bc297e71ac4a084bed8a2252621e4ca75079229425f4d425272e1dfa395c2ef0e5527561e98b4a89b329ec2768a80893f31d41e28c1e887f10fc26c42c5858a4fba21fc49f087d22a64ea8be8910b05c486b46078c0e22144544b59acda070211fc23f048a106c1a09250816b03dc05a4a8b9aca2b24545432f8e860cba55bd57716b110960a1842482d70f140b5497181ba25c205ac13d01690a4611a82908593023c16449df81ce) (ReplayFast.packedGroup 6 0x1d5cabc8ca10cee170c28d84150ae61a3eac5837e8cef4b7c97f915321d60d2c0868c0c8ca35c4481b4633a36a43b40bb8fc2821f03a408796a68bbf05dc87544c5a48a408415884c48017410c8a3800b2519169e0ab94f88b231644862403f8da600fa2d0cc1f17fe1cd4606454197f213b4600453994f21e3491144f3a47e1e3490e44afac1e4912242cc19294910263a784088687144c4b24307a8da38ba0e4c32b0e6901b61a1806d060e12143d281c919aa349c6828d430f2a141a242c06d0f4a0c1c0e48485178e584468187351a4912165d68cbf192633646658729021a14445d14375a1fe328408b94c5247e471c0128073014627ba183c343060e071a1a1c06d0f5226b2183c1c9178e01b43d281c919a617a42ca81c900da0c1cad685bd0a460d0c68143078bd216540e4806d060e16f42918cad068631641ba8d08860f17a42809611039217a42ca806d26861e349868395060e4dac621867718dd0c1e18391c4862356b466941c98392071a181cbbd190e07bc5cb42f1976e2e7c0f78b9484c309843b7984e839301b43d2874505e20c0c0e48be7177e141c5e641c995a60bc43a2857d00da0c0c2f48595062213b427884f317ce2efc4b58967174e1dac36e8a250a1e1c9cb8185bd1212241c78688dd039232b445e9585195d0c4669888b126c228945f3430782f605e40ba892524790bc603687a500da0c0c5698311038e17a42ef85950afa1d1478a8485003e316c1788307178912162be8a251212241c44388bd284614e44738b0d18110c460e3806d15a617a42ca857d0622007c24285bd0a460d0c69044858bd214041e584af2686319c3c6863286232b4c2be8303144a24244438539144a242445e88e718190c1e2bb8f110fdd0c0e03687a515a617a424285a10bbe145c03685950ca24d342e084ab06062ed44af896117622eac3a587270d290c0e788934d0eda0c1c18887450a820c0c3c693168a83332435d8c56862333f46628c530e962caa183c5170eda007c1ec83ad0e964c5cc879105021a0c44183817f198a1a4cb5d4485890a2b4c2f485950ca21a3c2a085df1982337c6258f151e22169a347cbb517622c8c5ce454195a601b42a085bd0a4619442f48595168a330a291c1170a464e622a0cad30a8201b2328c57718fd15062f485950a8233e4b0781c7198631443b583951d9e169a319c395261915062f485010b2a1e342a081c7127e58443a2876f05e23c343f78cc28a8317a42ca84af18fe4d0a242cbaf07b201b41d6990f15a617a42ca84850bbe33042bb87ba890b0f6403683ad321e17a42ca970f00324dacad29395041a029c213840f2c2209fc57d406d80da2f1c0368be500da18cc1f184850a82194458688a7111e071c1be8bdc8ca315045e6844d2af2071c5ee96250e8a15f422488fb111e4fd45df454187c21b8c3aa89450bb62f3424d81c72a062efa242c06d175d0e1e48a838711d21a3c476406d890a01b469e45198fb65292036c48507c6305cace88fb117a071c397961100d912163198c630a3215043288c8d2af212140e346518ca20f8c6be874f08922f3c68f44af8aee12ba328c3e1126625122a0c3e30a822c34453888f117a19446be837d038d19460e387292cae194448a4541889a356228cc3e30c66318c65c85192b3a23d447d9443161a22f46584519ab3a23ec443853911fe1ee445e888f105223f4463872f07c2061c2ed8945038e1d142be85ed0bde1d8c0368d1909e213cc0e48367089215142a085470092146440987e50fe2512265cc3e32b3a23d4a218b0d11f622f42268cb18e5e071c2be806d183d318e67b872f18c60f8a310c669088a18846434cafa7b2135463cc2452f5d269e24d89a68c6718cc1f146958a261a52631d59d11f622f40e3857d00da2ffa62dcc6718f215dc39a4be989da32ea257c4af0a712f3e29c95c926b1239e394806c86071d2c28b851311ce22c43b5857d0e520c0a5a7cbe918e90c0e2f7876302ea0c0c65746959162239c34a468d873a2d3a18dc68d06352e8e3a0851328fd0eee1dd8c5a96570bc43f74abf957e0e8c1ce8b2a90572bc44158ba295e30e7c1ca83a315e12d761ec8cb0969b05c47f445818da616041524b0b814e2f7c0544af9a40646740b98fa695c34844c2190da95b7602c0ba81811ec12b4e4d687a907c526660dd881719311e563a58ada87c726b43d383e28d871b0c5f5477d87b2173c6584673ac8e5894b068af88c2f1df422e43e3837e28640df936b2aa626b40df936b07c6611430b86730f2a34f2339c6731b0e354467b4673838e589457088f519f2510c58646178c2e19cc585839f179d19ce1d283a315a5185e3398d2487c726b40df936b07b2074c4cc861707c6109c5a681591311185e0e983d926d6649446286171a7e2d7469246178722074c1ec9925118a19cc6318d8719f256bc30b4c63838e568c6a48ae119ed266605380a92cda0094039899898731b9416b4b5d9a7a334cad794268ce7071c5848d591ab633743a287230d8a19ca3cac7951a7d0eee1dd8b5c983322ac4868a249827330c0f78bfe978b2f146918d0f19920e542424be98202307a0dfc9ad0f5206fa591c10117212b6e3a0874d183112163a2848494af485c7db8173235924866a089211a0d22de1388c1290ff06f40dd97b105b625d2415c3950732)) (q (ReplayFast.packedGroup 6 0x9407e96eb13ae042c26693bb000a4f0c126839517e2212c63085a318e90936003824d04fe453c82587ef25b509fe2f58960849b4b748a8904d15624a62085c06d0ba608a43d594c5185226c43b8811700f25bac07e802b005a04e403d89e909ee13ccc2d93c30eb21a1c20d824d04fa042c1ca8adb18a213c44d29492821726c4003810b04fe17ac185c1731f7d09fe80c93db0c9614c48f4424d8d0e01b429d818716da081c08580b7049a25842f5827e857b052ca4741e980160fdc0d981b507f60fc41ec83dd07fa01b42e982290a76061c21384cd098e13443d587710f0a24544f482bd000a0b1c35081e9125a152cac5896105fe5bac003830b02e2438c7ef823321c90c2e88a90091562462a163c395038e0c2c163830da10205d484b430b82fe0c2cc1542bd884e01b42e98b6d193a0af42a597df10be4eea15ec6a1193a01b42e9853b030e042c476892502e225749e18960801701b42e9822900161e343d5400b80da174c00582bd061330a4a6242bd8016590c40b806d0ba608a465081b70f565d14c8794c5022e1044039802501860b944f4971309e62db45988a5702160af40e382c786c22fc215ec169093e356a126cd4715d90616b3682e52ccd042e8b985eb2361002e03685d30452002cb3f84c70982109c51181ab034e0744206840f17aa1eac28493c109121e14231894713ca53940208811061e07241cf8185049a033c16f810b18da3d1c0bd908883930c3c48191830b6618b402c400b80da174c114830d099a12fc268800b0f561e1448a82bd072a072420880e916022db414985fb02ea05fc840830920f5072603685d304521eac3b8840b058e0724b36966726d25a0c42a885d04a2321c1bb807b2e16541c654821f19010b1e00289d516d90af603685d304521eac3b88c9d058e104435080e916020af42e98bc9036e04b42ae856513d21c7cbf18924858f327403685d304521eac3b8853b030e102c0e481b12cda599c9b48269054209444f4886303d323b44af85eb02e246c20e4cbc9036e04ac2b1855d0aca1f541bb871f16020944464885f03d24d92005c30d00da174c0d580e7081a103c580800b00772db405c81c9058e0c3c3f4803b06cf0c2c61242c7849a1fa460a81790e9109360c282b106e642c418490d2830b061418583091fad061680381791fb9002e03682290ba6069c186840d0f561e143b8840f0356061c00591af21ce4bec825914f08a24ae4084810b021a0ac41a5838902d23022005c06d0ba6039c58089e9034e06ac26884cd0a76061c32a827d017209343f4800b2566431481b92b5227e0b1c954884f006a042408580d108da0d9c340400b93ae03740058369109e0614231858708da0aa49824369a09245345589294830b0904427836906c21b2c4bf8979030a260a126c27d13d2592c187884305420374427826b049a275c005824106d21b2c231858705521a52365c2df168e1aee1589028849b089c118958b049a1aea32ac0e7034e06ac26884cd00da174c0c39549302e009c42f86cb041a377cb25830f2d4e152c9e189470caa0aac3f882d10462093434980590d2a31b40064655861e0374421884f0dd21954005869506c20cac606400ba1a20a6c085800a8cab089c32a82310d770164349875d0d290c3603685d30452109c0d581a7039e103420787ab0f121e1433e830d16da17fc14f87e9039230747d08831061626da186c06d084e069c0e781d10356174c29d859109ba25c4186467d80320e2c9af86d90e221c74c58966b0add13768d790e702ee3ef2186c5911206090464284dd316219f415585ff05a25c548c186950b660c3423982dd15ae41d233ec59104823254642884f06c20da44c8896b27c659ac23c867d285e1aec60e832b167513762c88c950db2137415282d70c7216cc3f48c1d039125764ae81e30d9516ce2d9828123052646841911523620424239868092d732144b590e920ea048c872496b82ee04347958fbb09be2fea48ac7db1229259e0bc909492cb2f9c5d78bcd12ca2efa279c4f3154205d40c08f6889e73ef48d7817309e525963a6850692c345cc80c92190466486a4afd219243e14acbdb91729267077c59f492593221a5248aca9709e523b6873908320ea43a484c85eb13291fc616887f104d260f4af547f185a2039cc0b954919351fbe558929687970f2c6b447db8fb605d40bf90868fb745dc0bc90a0845301b41f0991d04511eee4e08d1e8f2b2d2c5b081ef168108a611487a70f4a170c3ca41c9838e2d845b881c916ad1e561f0806d0eae177454e81bd102e228c22e476fa42605f47da476b80960114822473188e61f0a350d1a121a205c490446779fbe05c48044129a98a045cb2181288c5b0c3458a862d21c508a603698970cee2e043d383e10f4a07442078407165e647465085c300da1d5c2ee87a3312e1a840d180bd045208b4117967f167e2c6c39887628d4301b43ab85dd0f461ab435081c111460fe42808b1b0ec757645e9467787fa01b4c4b87570bba1e8c35786ad0f4e1e94206840f080e19dc40b81a3319e0e2cabc85c325be4bfc87592bd209e46cc08682b1194a0d8459d46bba1d24bf494c9319257600d40858c3d0092003234ad0e9061a49c2349d1a1164e4b5a33bc407081a01b42ee87a50f4e1d5c3d186af0716074403685dd17de) (q (ReplayFast.packedGroup 6 0x5c48cc427f8f8210b40249284849b070411f81eb055108fe11f923d08de48ba11fc47308da48c20f5c2dd103e216416f842d009247b200ad863047e005413f824d03d603645c681f182e243220f5c4a313ea07c45ec40158556070413e8015017607344e587ff0f8201240f5969f230e05c485c41eb9c4205c46ee4015b0c60aac25581c104fa4f6c0f5969f002a0aa68f291d90d3619c200ac2dd05be207c024880710b2475c8f9801523d907ae7228e491cce38fc7288e5b14160b7a0dac28f00b602242a882a903d606d2154d7ed0112037c166969f17521c542b442a7acce06f2141c4730de909fe06e80db240242548ec869b240e0f548fd424da34a2214906420387ee10043ea8377037a0944044936504d2599a0f9c043007e002c02e41f1a47a1d7492141c1884a264c3a4411980920ab41a48b47167213ac59b405d902e18c2021c03f0086002c5104043801600fc02183f10375010e02183f707f60f74036800b007e08a43d58609020a17a421381290e161d64abc842700da025c081829f0fd22a3c54489bb054e09f429d81870b8e5e9c08b81f1000e4dec20d805d039a200441082e2820b08a43d586090bd200fc005806d0a76061c1de8105102e042c31681192cda06f429883fb2c9a053c23985c7099a61fc0e687ff1136253c2c5414f8a0e487a08cc03f077a041440b800b1049042e4158af10d19041601f800b020a59b40dc410584521eac304800b00da0ef401f81050eb204a4412410580da15ac1de8427298a045c03d95088207052c5b14097a43e0c2c8d8405d9ef228a4904922527b600cc02e4043801606ec01fc2290c22074420784070f561e243c2803f0086131cb9c965b0aae3a5cba1850b00fa0a84013968e808700fc20383fd03a22c0401f861100da08a400583fd080e1eac3c487850b8212fc26681190ee2103c20681c30a76010c027812d034627a404b86250c921d64082809d05fe02e4b8e871f0a1a22842a6826b0542160424f81df0daa00ec085814f0b06040a0a7c729029e212c62e89631675053e68787410775042e42790e125fa4bdcb9092f8820b27a408c81c3302e009cbe8820d093e042c0f94097809e1dc404b8005013a0bfc05c971d0dd21ae413584b4812f605c01397d113d2070c04b810b093d025e33f9817004e083411f8c9680871844036822900160ff43d58785007e17040e88b59013a12fc26681c1020a010c24580970ad5041642e80c2808708a400583fd0c221eac01f80430aea17040e081d113d22d6404e8005097e1dc40e180c32d061b540e396bb1095010e00583fd038208a403686110f5600fc0e885c116b2027400284bf0ee2070c2b584450186010cb4186d5093e0e546438105029e0cbc0e3414f98be31cc39a8c4e820b071c1958c60808719fc00583fd038208a403684070c221eac3c4803f03a210342e08b59013a001425f84cd02321dc4207853b030e030c155969f020a0b640219319050616841b9404398da010c95f931d0d2a0032093c24d0ec500fe11486110f56101c1fe840f081a002c0369701084204b42e0803f00325a949b5944707160c649af888b14be1abc13c851d11c2501c33f825b124610cc23d86d8807f18442e0842103460ff4005970100da04b440b82290f561e24203840f024e562c1548487007e1e5a093c06d084208a430889e90b82068c40b87ab0f0a1e2420383fd081e002c10184b70982049c17882d12e2a18cc085865f159e2b4456c81ef1599042e1cf827f072a053c0854127ae0204b444b8771274a049c13582ff0c962284b8e891885e3108440b83fd001608a421c84210016205c2038632840710840d18817080e0ff40058633040617fc5b6420380160ff4210881700da08a430884070c661b1c2e081a32e021eac207840d03a2073c23c93a5024e09ac10188a10ad21cfc01d82f0887311e4363442187fa002cb8082290c221eac20381d1039e01b42e0842106324d7c33e851d0e224f042b94421801618440e781d1081a0ff465085c104521eac3c28407081e1fbcac582a931624adc21c8041102207265b681c908411fbe036856b278218cc1018b6c88f31fbc31c4203a74a0a7c36c966b040611e23f7c399073e250a3cbcb6d0c65041608292fd25ae1d7498142d9a29e4a5cc5092db26261d7416c4749a41e05140a490a28deb11b423a933a815b02b4025804520c102b605698088d975a5c812447788de11dc99c4695806a00e487c4655808e01147f94539a42e46b40b890e0886f06e4096854d0e3e5f8c0f940938a7217ac98b403f854a00fc547809304d610dc36c464b838204b4049803082ef46c47df817721d118b63169099028e487a316c14b028643a22d1c95f213114c654b921c8a0f632c8d842f1909e1bd41788b9b1722141c5c944b58062228448c449f97722f9c0e38bbf16d25c0a005c229001611464b28b988843240c64a8b99069641d488a81771ea90e2663888530c710dce4ab8bca863708a43d5430f81ca4f0213fc395073e2b7a005c06d0ba6002c2e0424d838e0f2c49f8741072a12d40808b4083d304fc3cb41b58062228421041b38eba213a085c39f072a0c6c5748aef04ae2baa005c06d0ba608a429d818700160efc1fe83dd07b20fc41fd81b503660fdc0f496430f561dc43c294c5022e27a403c80731852) (ReplayFast.packedGroup 6 0x2f540d5892d080e0ff4207840d039e070c29d81870b3e127c2418c7b00764c1c8d9904f04664c2a075c0eb016e007406c800b0452101c3d5867b07fa103c20681d1039e01b42cf92b72b16120c23e8b790f1e206436780a9041e32b40e440d9803a08a405b840707fa103c20681d10f56070c005806d0a7603640d581a7195a03f424f8c7b007643ac98a92df257a4bfc8a98035028e0424239824101ba058207ec50127821b3c292878e81b301b400580b704521eac00e81d1080e0ff407580d90f1e206435386cf01520e2c3cb40eb801602dc11487ab003a101c1fe840f081a070c0d18cad093e00ec98d40d98e021c1c2b640bb9f82177c8d940b783a60072044cc6b08ea4d3a02ad11d20224674558918e803b007402a830900aa0074005845d01d6301c00580550452022422e8ae72cda0ee43d5408980aa0074005845d01d62b9c114806d08020fc457081bd036e15742b285012cfe122426487ab0ee20ee41d687872776120442f871f07de3c7c3f68cab03663c3a02dd021247248cc22780cf0cd9015600e800b00da174c3098055155e2b9c40b812901f606ec0dc856b0e161d64b3697ed2cbe0afc167968280ab01b42e98ba5001601b42e9845d003a184c2f4853b030e1ea4202840107e25ffc0e0816315c206ecc9281bd025a59b404497ed00b64da41478299101213f427f84b910a2088c0da85670abe116c2098055170a27da02ac45d0112214415588092c965fb425c84ab2cda09f412087030e7a5a7c315805501b24914919844f0855015605d81eb248a11bc919401d8016007402a8aaf15ce205c1fd8185036d0156202801d80160074557801d00aa002c114806d041602dc524815b2e7e1eac08a83f10ee203f42a5899885b346f4166d22b02e63f2205bc20b003a015400582290f560fc43c3878b07720eb405b42c7a3960aa67e88173248902de3b88817020e01b408b94c515f206dc016802b004a01ec03c80730272030c10382ab13d22c14154895b281202dc21f893106ea212c006893f078a262a154d4c500f201ec34397331845082e00e800b08b904ae6b28ac9139a273c398401d80aa002c114801d15ce1eac08b94c5005a00ac012807b00f201cc05193bb0cf62064105812a803b0154114806d003a2f6c3d5401d80aa002c114806d030e10041f882a9195a0ee4b3681bd036e158c40b97ff03822b844f48241160a29845f0801c8553015418d401d98620ac400e82a78bd6094e88181712395007691c90a5248a007401a98148487440c978927f163a459a0d7c47308ce4cfa0b0c34b0d01000e02387fb0ffe1f7c00187c0825759ecac7405580da174c005861b2c862df201fd0fb02e2470a00dd02123e244bc9088ab1240500568978c8b2422429400d922a8017005430682290f560154005803f0c1a01b464c88172c8606e4187856a80ab131c2e04015802a00fc02a800b02560fec4cc412b80aa00543d4878d007e002c114812b193213ccb21809393d2024c121917d02f63e12095c055002a1e3401f800b07b253fc20894fd0cc1015601f800b00aa0fec0c281bc80ab00543d4812b00aa0584ac5837680ab04ac01f80150f1a015400584111442590c00a87850f1a1dc401f800b045201b409681af20ca11441638c9d086d090e04985eb02ea4732095c00b007e288400a812b07ee00fc3c680550f52002c1148817049a27a422882c7012504ae036803f002a1e340058411037a04ac0dd4203906e24bc0a09070825759b4095820280ab0f641298410802b00fc005801507b20154121840501d22c02141c28308ee4d1c238933484870f64121827f8802094e3ea8b0084870f6420883ab2cda06f20f9c04b008a1dac830902520ba282c83341f18486196c1b2410590420b8202ac03f0016015400a405d80ba3d1c0b9908880bb05f40b88f6a80ab0f6402e81ba8087010c79c817320f9010e0be81711ebd005601f800b020a07cc00a83fb05ca0a9a00ac06d008607cc40b812b009e041411487ab0c1200fc0058203002a0a6420883dd035e1fa402a85c6815b071cabc814f31261a8202ac299049a26c40e085e900da14ec0c384ab099a027c0f88a1d04a6256403f8463015a0734400886709ea015401c808304fe1fac867427f8b9a08d485d40ad92b209344d881c112c209ac50080ad006a00e484e426b92ce45ba126c7db0a6102b605698090e623f54295805483e326c40f881cd04fe0934400847510ce13ea0f8d5790b4500560f98015099a171a00ac00b020a08a401f87ab0c12010c027806d025a04ac40b81f3040600541f881af07ba0efc0f885c6849b32a457991b683e3205cb2589b110aa08a43d58609038201b4095812d009e09f42f481870956134404e809f05420bfc43686b504d6228401888e1045e104c48c8453088a5c7403f873d0462096c315866903e207343fe87ff1002215c410824d04fe0b8c964427f8fb62a5a126c7c1085a0124022902c83e308a43d585fb038e61fc18188e31dc900560e0827d0bd201b429d8187037a104406f80892fda016c1479385095612fc44482a7055606d400a847f04862e2c43096ab0c5608c422d8413049a09fc06c8b8d01b607c213fc2a901ba480484a827f23f50aa691e922f214209fe295842a849b070412680bb039a1ff43ff880110ae208413f92c91706))))) (q (q (q (ReplayFast.packedGroup 6 0x585448393812e5e08fe26c8a8a8477147c135817502fe41fa05bc0b700130b8ca49881f100e012c02280090ed61b2c7f240b7816e08fa101c9f1048228c411d8171230104ae2f5988f219503264bb83ff019224e207fcca10f56205c003800b02560fc43c68117298a009407f80730b6a52d435b86ad05ae031c2cb805a82571eac18182f1102e002c2088aaf022e5314b2187890f0a00b4015807b00f21f3c04b843b09e611cc6108207301a24c4c2389e5053a0aac4f485eb142604ac0238203224d04ae4dd812a86130a1c2f340c3945e030a181c0070f5616f429142ff838a268a178c00705c21eaa173c02700562f5c05142e183c60ee49ca811730ba531205ec0732989006e05e801b149d0b760768254812f025c25d818102ea3daa14ec00b07d50a6e5288ab506ba29d214bd50514890a2e27b80fb040a0ffc138ce591c6205cc6d34243946e290451a8101147d085614f863d05490576073815c800f002c00385e083d7002c17283c081d30a5c074857b30322ccc14540ef9bb6390c0b88e1e81b3170c24a4055853a15ec00e8b333031001e0058055000e0166bef8972800f015420683fd081e101c14187a50f3e090c003881700b1001e121800b0ee6001cb1680e1303652d4337827502ae0b4c06c88932e2903660d9800b0535001e12181eb000e085202cc5c32af202ea003ca1f001650fc0779575055618bc61c82d104ea09c44cb810b114219544d481f108ae001c58986931942286c26e80d9001a016210ac00b194208543f4829f0216170c05d429b853e042c147c2db192907ae005957503d5090e00586fb03fa039caba82431266089a121c6fb03fa039c33c82158b86301405e8a44841f24cc10e41fd8c5e0b5c13a981683d7541411681c9801655e410581dc836708544814059841e016206bc00b045a28ac4eb8145148a294c15d88a918da11cc06b894929e905160058c1d0b223e844db83671269015600580550f4a1792095cb6d29ea040c04b4083aea6284202dc1c703ba2af40808a7480ab14ec2e1805503662abc22e8401080a0ef440b81c9303901562e1853b00160a6c1f88401080a0ef4147827d05320a7421487ab0ee61e7c37d80552ffe051424a97d7003a07ac0fe805b0a9e154c6058be1155629844d8808280b707ac0fe81452ffe1bec21480150a0212a453089b1083a2f840d79492802b25a424a81452ffe10a429d84ab2cea29844d880150ac6016c1538a8b02562d6a00acaab002a090c2f58a8a80ab205c08b94c52c862aac01580791852087402a429b8b862b9ca62964318520a6a0e4c27d1556072216dc98f03ba2e841e18a5a807700ec1a481dc80ab006c4b78054857f205c2cb83c08537002cabc8a93158d0a0e00585e481fb03f43284269a1ea05f4916422984524b82093c1270d4108ce40b9643298a01ec0b14229a42605fc86e420b84160a6c8a6834d2529017602e8614844b49e496182811f91088e79180871e9d085610a817b0306420210acf3d02f23d8a107c9bd02f205ec7a6420b85360d2c1a491348407080c0c081751e9d080e7a8817b221907f601c803724f9078ea62811700e6085200dcacb03c6006a0f5c4bd083107a64cf8bbb229505160a2814916a1051690881452149078e9698c310bd6459c9538ab125e1015602a91a883bf4b7c8d4817b1f65072657c824117fa0b64171881f0fc607a40dad12f1eb205cc88e41b387fa06161f88aae82c7146c2b5856d0eb223ca08cc16302323dda0b1c17503023d8a0b0d20f234e05c486c4127861a05fcc1541238ede437208cc17b22e1042638e856e81fb0ab435d40eba5ae0da495940d9829a051487440c9a33605cc7d240c3a3fa3dd48fc91f52402448c8b791e500660d2411b81030245010e0228042816f17ac23684672661020e1719493103e119c2368a330fc6239487b406d901e080a021c2b129e9002e036800b31a601b400585d90086020c1fd840f080a06ec40b8426812714040938389154e1372041c00b00da50440218083080e2a3c2ec8b5d19421e5a041c043000208a4041964319321eaa041c06d001617645ae96e100021404021822901061e3404984f2815b5fcc093408380020c6a021c00b00da010c07394110d6230ca02fc2e70821010e000806d0016176411487ab00be5fb402188170371010e005806d000208a43d5805f2fda1e342ec8b5d037a14041ee8127049900d68e78171220d0006036800b31a6002c03685d90a361824000856d0ad61d6401a94c500f623ca01ac1d300860004036800b2db617649b984268003010c005806d0c1218343d485d916ba074cb6d85e90eea061c027812d102e2fcca08824d084e1a9435b86ad094a129c16d8c3331125b2c018807701920ba43ea81fd03be078c21e81c10ef21cf420d80ad05065c740e689590ff61ffc40087cd0f82020c01a80011fc65acc87b4043801601b42ec81d307e206ec036812d0f52002c2ec8b5d077a0fc420281d3008609a4a0881bd0d5a038c16d82d3044a1692021c1d30802182440b81c100da04b43d4800b0bb22d741de827d07e25fc4202860d2db621fca0881bd0d4a1adc25284a705b6030c15180311376185c33a895300ee07f41a0843b1446046401dc04321250076147829d0d71002e00e8ca1016e08a43d5800b003a03ac65680d900da) (ReplayFast.packedGroup 6 0x1d403982070882089c09a81c125060d94bff824114c226c44b488890112271402181c70eba41aa00ac007003a1eac005840708021e7c20280ed01de205c1ed83ab0eee1bec9dd954916ce009426787092f6a04dc4ae801481df002c37d83db0b2e0eac0f1800b01ae2b82076c007003a002c37d87ab07b60eac2008407161602a40538ae100e60094097859701ad02b62f284db0bcd007600e871b000e1accb73401d815a001c3bb800b01da0074077935f14ce1c2438885a701ae06ca077c407003b001c07693690eee0074a23842726be1c2438882fd29f253f44c4401d800e03b49b480ad07220eb4077810700390326064834b06923d4c887817322410326064834d1f2e47ac0b9918c82330ffc2eb85c2803b002c55d81dd147a296c06b86c5003903be20080ad0016035c4a940ed87fa002c05683f107ee035c07440ad815a001c0768157022a0bf41fe840726bd03b6076801b155d03b6056800701da0f6c1ab8817155503b62a48006815b001c3bb800b023255d40a296a5288e299c113814f0f4a0f6c9b4935f0716081c076879f05fa1a9cab9938d115202b4aa980ee829f0464003814507fa1eac1ab939a81db03b41754145880e0466003835708b9043e534857d14c503be1058b290b662b12074c1191661038e0718197032245c2071d125031a444a064d1291eae05cc88b40b78d16468a056cc1d115102361ab80d680ab1e9449b401d85de2faa00dc357000d00261ab8a5b155a28f455d81dd01ae0bbc35f40078016001c004801d102e006c16e83fb00aa078c0469395298a045c3e7802509e608fca2b8596811b001c004801d0036015400582dd03c6590c04b83fb102e1eac2eb94c5022e0ffc03980250182165a02ac00907f6002c00e82dd102e001c172805505c2345c2cb81ea80ab002417482e5000e007400d800b05ba590c1fd8817012e045c01280bf0b2e0ffc20a805a8083165c0a2401d8012103c00387750012002c00d801d084e2b9c3d285d70f3e55e464e80e9021e604a00ec0070012006c2138ae7003a243cc09401d800e002400d842715ce002c172829307f6102c3d593952f1e093449f876307960e541e4884280371014004c00b0012006c0ae974500360024003877500161f5400e966d01524eecaa480252a161004573939502163274b5386d50f3e27a417f824314da1274362859903f2224200ec0090036001c00580410bae2acc37d862f08020fdc3d2801d0475010600480410036001c20083f715ce5a243d5824d272a02b2020c07b00fa0dda00ec1c72af214e400e814f05622ddc2be8b6a803b19dc80c401b80125d14200840d084d0026003800b0082175c004943f0036039c37d8679080e0ff43d2879d0f3e07f400e98170052009c22c970d045e072200ec0e70cf2002c37d9575041e072200dc007008200242eb8775003616b420383fd0f4a1e7c00e810b1942002c14781b2803b002c14f88932c5e1fa40e4401b800e0104004840707fa1e943ce879f0036042c65080ba80371dd40058a8f053e023444980bb2c5a608455f87e91839002600380410bae1dd4005801b0b5a015437d978f016e10443d2879f077a09f400e82990c5e189c3128461057e188c312867f08ca0184211870513ca00e44d8800b01de00240e081f305be0a743f68c1a8013018401c8009088204ea05bc7a100810156003801b0b5a01042eb87750f4a1e7c3d08411077a02dc07180550d06172202ad643102e0ef400580550b2e531408b83ff00f200ac10e8a45019224e460a8173176505160e38a5b154a2aec53d8a9b15021ca45e840e380821e844a9897500160b6a05bcc290b2a531402ec05d0127071cb088cb680ab031c5ef80c48037001c02085d70eea002c11094550f4a1e743cf87a108220ef413e80e30df6024c00e8055053218bc599807700ea4d7422c80b7102e0b9c2cb8227003503fe0e381dd14a22aec1598a7a816f26c4bff8a610876080c0e3964b038202dc65b40e3a8aa175c3ba800b08ba590c04686a50d6e129c6138a4301fe18bc24c8761296a4edc1a080e300ee197431d93de81ff117440b8a430016031c3f480dd8b2e006a06bc98f14b5024e3ba8c27003a30d2046d4550eea16d4383985a81171e842084041800e1dd4005826b2aea50fc17887ab272a016402080e72c6219e405186d10052009c046808b08760a84bc6878f2d1e16ac185404184d6001c07f82f10f560ff4005939500b21dd404985ab0f12037402081b3038e2db40bb875d160d0106005943f0a060164aba800500822a24af694e5271a10ecc00802d2ae6002c18180d681bb1eac00380ff04d60bc41fe80930f0a1e249ca80dd001650fcaba86890d0e22ec18440dd801609aca1f95750d0e21cc3d5800701fe0bc41fe80930f0a1e242d593950a0601643ba827d151257b410a938d144603740a285652c5d05160a88b0e81bb06cc005830303e2275c0a28a451152294c15d824101ba11cc0a682de8127002c9ca95750cf630fc005943f044210ec2cd800b2aea2044a1f86890d6e1ab4253981b05ae024a185c6870d120c0c32986cc860726a42f342f1880e09aa14eccab2ed65cd40c681712f122a2a135c0070016179c07f87ab19320a749ca850104d50a7628d878d0772136cc6a426b801610449ca824d077e0f2c3b1893f038e)) (q (ReplayFast.packedGroup 6 0x135c39d8034804f017c004800707520ed41db830107e210043d580270bae018421186a90d621acc351862500820fbc169966d276e010a020c1dd0c4a18a4117806d1ae5009e003800908020fc402f86230c4a19fc1d483b500c2108c35486b30b2a01041f782d32cda4edc0138a10808318943138461002e018401c8629000e0c04117806f040a59b4020406f954a01b40fa404389ae1cec021402784e21e0c013895480bf00243118007076a0edc31483012cfe082402f83f108021eac2ed85c30069017e0048629000e0ed4b3f8c290a02189435486b304560fc416994d700be302c07d405f82de1784a2a887105150176bd880d8804f17ac3e99776803b04c41da806108461c6c3518629067a139cbe78898802b5ec42cf80fa8013101c004400d8fca01ba004c015000e0edc013801d00121dd42e1800706660ca4180800d2f6210141f88034801b1dcc0564009800e009c19183b7001a001c0ed8008801b10141f88007004e0ccc1948015001a5ec40038301006b06dcb368042801b10141f88007004e0ccc194800d07520edc00a95b50f561e7c3ce81f7006a59b461a859705ae2a2c52292d3160a0ac46184035800e56d41808042803b001c013833306520edc00a83f1080a00743ba85c51cc238dc75484291dd2021c0b98dcb2c5236aa00ec007076e172420283f1000e009c1998329001a005400e879f0f3a07dc02e85dd135a140401a966d1341017618095b5008659b405480a71d2e0b5c3db80dc80872be4c0e82d9155606d409f873722f63db48c282810021009e202801d0ee6017400a8007076e009c2ed85dd001a017c021801d0ee6017400a8007004e177400683e12cda06dc4d681db2ffe1e7c3ce8c3505ae29840aa807480bf26b42e280a91d2e29849ae82a7095e0c42013c4050112017400e8773001a009c021c79f2d4d009e1f880070752022402e801510e20074b36800d076e0e442e280a9014e175c9ae8029004e009409b859708021e7c16b805f008603fc49f40438086280c0878a648113101400e805d002a59b4006800707520fc43cf82d700da25a203acb05054e131202fc22700be08bc03e89fa80bb001c1db845d00ba170a036c08d2af6077202ec007076e1eac2eb859500b9017e3f48a172a3d00660ed897a801b005400c954900e61ad4b36800d000e0edc0ed83f10f5606dc2ee8ab88013002438f879d0f55006600383b70032003400e85db0b850066006801d0bba0f8435a80070752005422e8329303a1e740fb97b1003100d665382c72c1e0c4200cc9ad0d6e1a9c0db82c907f203242808ca7058e0c442be8540801b1abc35a86a7000e0edc00a81db00325524c448073001a0c8c01a80090e3e1e7400e40358d6a02b43ce97e0801b005400c954900e6001c1db8075003a003401a82f9025d003600383b70032005435786b50d4e622403a801d00be026c61a966d0e425f5c2cb800d006b1e7405b400d80da1334aa4966d0d4e001c1d483b703b60bdc190827b1112191c08c8a8b05561de463e8043006a00340444035806a492205bc6b503b6002438f409b802a5f7caa440898256480203ac0150032552403986b5000e076c04480750f3a2c3a03ac015000e0edc35a86af0d4e0064beb9549311230d435b84d307521c84044805f2fbe018c03a80772cda165c200879d01360bdc17c87f704f6132c20b860e81371abc35a8c3514c21a9caa480632fae076c38f833d03c2228454583ff054e491202fc6af0d4e1ad4beb86b707520fb41ef86c100bd022635386af0d6a02b4c444019800e0064044801d0d6a0c8c19483b703b61e7438f8009303a56d404d80c903b9026e35a800703b61c7c00486b70d5e1a9c02881e50136232c13a88a10bc1026e35a800703b64f7c59a8079022500ee0b98f9a8033101400383a9002a02244ba840112a60064164803a8033001c1db801d08ba1e7435a81db00325abc09b87650b85006e0e3857d15350066065800707520224200867512ea0c042cb809b0556254c12080190035026e4ba808d83ba125c53a40898f42007202fca1704f501064ed80c30312274423981030082038c05b404181921f1a00ec007076e1eaa00dc953048204ec9e3834b297a088c0b9817d20dd0066082883a802b0ed400340098b56170a003c00700121c6c359838d000e0eb400a80090d661c6c07840158756001a004c01d0032078c003801d0082002400d80150112002c02f408995ce0ff49cd4019800e0104004964104da0e3400c83fb01125064a6280792cd10226003804100122334005964107fa0fdc02fc08d024d010600483ad000d0026004801d000e1eac1ed93691602017cbba401b81ce0ff4580401587ee09fa004c01d000e0eac0f180070f560f6c13b801d002a0eac3bb800b0df6101c20084050f3e501402084cd097e13444c28075040e006c04486430011022600383db04ee01cc00583652c7e281408c80d702c1006e00d80148083171405485d700e604d40204043a47a47140b890fc806b17ac01a4015802a0074003804301120f6c580805f80ee018c039809b01ce1f5402f40898086002c0564043802a0074003808907b6010a044d3692ee9010e0038015003a16fc4378282802b0074003877700161bec1d587ab07b609dc20384010f3e101461a940501da03bc40b8ae1002a) (q (ReplayFast.packedGroup 6 0x48b2037c2691f95019ebf68607026a617409b4061827a02d2025cc911781004609e8010808b0bcc4dc401580f6005201cc6e5116d00d63918bc280230644008401d8e9e0e4a00bc46910b5005603e8354800b00d400b801502be001438686a90e325f7cac5859500b20dfc07a89b50f55005e0028f0f002a018401c97a11e3e007465097b10602005c708804713a6103475e4035802a001403084232f423c7c033804515ee180c01a404580c2005400280451b52012c0378005002a38d465080610846188c0bd8ed31aea0cccbb98c471965012e0028f0f002a01846f7852b009601be25686191e0d0116002801513be37bc71a8179000a5fb46e480451e1e00544ef8def028e0184b18827d08de00e4769829505323a9c05788eb1cf1005600280151cbe3c6c002800912a1005600a8067800a17f478d404b8c46189464f4015802a180401ac0051e35005600e80050c4a188c33f8f1f00c2108c57b86452f6200d4313845b002a01dc03d807d080a029406c80e2806b0014311870d0e3215bc4678d34803b1894311867f000a01847878f1f1bde14ac07d4015814e001600e8005002a101c38c870d0c1601a4b4088f700465a8c04e401d800a00d4025801d00a6013c38687190c46189447b8a3b092627ac4f089e30cd63c82025c035000a01a400a88f9001201ba00ac015000900d63068005009a014c2fb87190e1a23dc00e804f0c461894304849313d627844f189bf0cd6210200ac6ff003a014c02786230c4a279c5038a15043e06b2002c015081e0204bd080150096019c002824f015a21c407840158106012c01a80610846188c351862900ce001403a8157013e0224bd0808100e2535420683fd13aa022c44c93d700fa31dcbd8801501aa163407d8493113e5dfc19588ae80e3019c002808300ea202c04484f700e1022e040807500ce012c00280832f42202c078407580ce1e3400280ad10e2028404f97a10106012c03084230c461a8c314808d2e76226410693d7013608c418097b100ea022a046c623011902b604f97a1009600d4bc589551cca0204056409f8106012c01a870d0e32165447c847d2f6215ca044c04b0111022e03080391e423afc4028f1281131ac438c85b68107020c044808b00cd023650480ed0195022e002871b0c4618a4206833b041a377cbd087ed1db237d40bc8e3a8113101c041c06f01031e34033c04b006a1c6402b404b8096103c01a80070112012c38d86230c52019cad08c40809700d4003804b000a00d4bd0878d01061e9404083fd081a1aa40e186b30c4a2a7c169879901aa255407d9703038d020e0258083000a21c43c68066810700d4046804b2f421e34002808311f2056c03b891f00cd020e04180ad1cca2a447234083ae7602b405b404b811a00d404181570096535401a809e80975e84045808d0106055c01a87ab081a0374073804b0cde165206ec6a300c2108c359871b0c520a9427b85c50bb655d444c8339000d012e04180350d525e841fe840d0f5602340308423074e022c0ab86b30c461894314862701ce23bc31f866f0356118416b804b045e1234be3825b01aa60a40038301040203741d280ef1da103763118625162a087c58c40d58c4a18a4117884d1d81022e2038083806a020c2ca85c30bae1eaa041c0350112022cbd08089011a1acc351973b054202dc06a88710d661a8c150862300c2108c04140d5806a02b205bc6b30d460a8403084230c460352056d49b2ef6255204fc5c30bb61eaa045c08b0f5502360448035011a027638d840d0676001a046c06f0113002401ac60d0c121ea401a4087834656d201ac611006a02b4033403581fe5ec42fb80ff015a02dc03080390e1a1c64359871b0e26188c35186250c521c1400b80870ada00d4044867f2b42102c19c93d300ea03743d987df298a01ec20f808c811302b407f85f7006a1acc35182a1190608042fb87190e1a15b403084230c4a189cbd08089013a027c436811106e25f9201ac7190e1a15b438d870514aa1acc1c686250c4e59b410281b908c2124c51c8a9514e200d40b48e2481ff02b403740fb8c4618946b540ad815a13dc2fb86b10e3216dc2e340ad815a5ec42fb83f10f4e06ec37d86b30e360e3c0dd860700b5022638c870d0e361c1452a8088815b17dc05640f181da3b5a077c01700c200e474a820b1d5e090449540ed80c2188c7908dad129639ea071c6b30c461a8c1518ced1629037606e824504723a0206ecec1046e3a4206cc06108461c3438c87130c4618a43828c8913d9035671e8d5f1aae2c52065c0610c46367473789011db102860508e4301aa3642061c5b91a01021e5378086814b018421186b12d42029204dc09b09663962025c04b008a370a05bc06108da11bc78140b5831e0732056ce632f0e37ca054c39d2aaa3202053c9511cbd026e0a6814b1c8d023673180b51c71022648880050b8d021e72c81411bf101d602480471bf901be64e979703f5019eba98a7e80bf17a42e981be80bb56d42134043865a1042020c02300ca044a01ac399074a29da004c4070011009e0d895b4803b01a403388728013009c0048007076e1eac00e85db00b9007600383b70f5610040138009003a175cada80d8804f10140038009076e0ed402f80270f560f842ed840100c2108c35886a3060206dc06c966d0666) (ReplayFast.packedGroup 6 0x2472011c06300d21422010c06500c6061c0b781d7009a013c01180210b2e0fc40b080a30226109a0b0c18700ca018c0b781d7009a013c2cb83f102c21e840b7818700ca01a43d5800707ee0a242f181098082167c084833a82df05dc0b0804d009e05ba0afc9e702be27220bbc60502c30134027860702f205dc026804f07fa16740b0911f02ee014c026819b0b2505e6029804f02ee15ac4f34177830e0134027860700c601941fa416f8bee14ca0b1d35b0f250586029804f2646457429e932c8213014c02787110211057e2248a1482bb1b744d3415587fa5c020a8c04f0371053e3a8861c829b1b7c53540f18bf203c20a3d17d236a05fc0c0908d1ede56d437d8606828b1a64b7c413b88e618d2096c29f15122a3c449412b8fb2606a093c44b1ffd048e8e88601238d04661e2874d039502ce3e6880d158602ca088c7550ccd043e08e80e2820b1e540e341038e5a040a07ac24901e900062fc85f50001040e24d8bec81ff036430d40fd8012474207dc511068503ae02880eb04162502075c0fd081a03aa07ac7e90dd5003e06884df001d03c62fa80d881df1cb4b2a84e081db4ff420440e9ae2e0cea073c3af178d038e3a389fc81bb01d40e340d98f52000206ad61f03b900661e9879a800b001400c40cb800a0c92062c0051365030e00281f6816f001443d40b5800a3e7a057c0050ecd02b600297d681530014bf040a7800a0c7a052c0050669028600286b8811b1624628408182ce5cc2000c7a7000101ce0ee89f9038d000600085b9010201cc6ac4081811a01cc04080a90142241ca1180a71c5e33ec66381ef014902863dd8cfb014230ea054c073006a2aea046c08102ce01cc04688ab121a57ec61d8a2519ed029e2d78c64814b300ca528c1081431d34c79408dae62577c6634073810200042dc8073011a0c5c05080a5038e28942f840a5806a2a8a050c9070f6a4de401e408d80020204039808d0142071c3a098f318263142046c0350119028648387b5038e564cb1295c5073a55e4054826515d9027e528943503b90236046890729d62a32046c1c7144a2a02039c081000216e4039831700e600f403981872c6e4de2041c3af15f902066c380010b72356c00080810106002c55e4083957a286442540818102020c47a944302ce577c6904083ab8a4fccace8b2106be09945f3407380e6071a040c7230e5a348a037c357157500be1e1980680031e9c00085f70b8e020403785e907c6002cc00856b025a02242b897c1005e1a944ee40818b8e00042fb85e9010601bc1f1884b300215acbd88551001621e40468081038d01be041806f00b502761ce8096807b00f40e34097ac4a23d4a218212811b09649bd408b8bd2174c1f1402f805200bc252886880df020c03780898f76071a037c1870106071cac9806f1095020e2e385f70135007637e801c80e71d043919377282d019e5fb8101188900f65a78d5a806b28640054001806a5ec403385c70bd2000401e88c5037e1054425403d838e17dc3d397b100e62af2000c1c70b8e17a43c885f7007a231400083e310f21eec040c0750102292c6228c871a365162040cbf717e230bc5ff95170c3e1b5c47e88bf321253cc57195b1185501d66068a4b18c100f60e397b1007a01ce30388c10df627cc1fb83f1012e1d74074403d8f22071c0838abb151a29ecac9951711f6221c5548a9b0466077402d83310b6100d603385c70bd2071c3d380350bee00f442587bb2b2601bc1f1807500e62094bf681bc80e721e401e81c707220ed433995af11ea020c0808bff17ee30bc571849104c101be3a081dd050a292c5a440358f4e071c00580350bee0774039808101122094037840107a2048c4c78be6811301ccbf680708103002c0ee95c1077e0fdc1f88229131e2e9c5f295d517cd01ce00581dd15762a3453d8a5b01ae01ca03ac3f707e210c4468403d87520bd4294833b04a20fdc01e95432e1e1a9c44c407385de04341d186c280cf171c03385f700e65ec42b5847f02c501ce3d380670bee171c2f483e3013a023404d85e907c60274461884b000a076c2f483e32f6219a43ba808900ea181c4f983f707f60ce404080730b6d02060e383bf2c2a241c9c083fb0e822a3c3dd95af010101ce38797e100e6611c06080c50c6e0b3c16589b28103022c04f80a10102047449040a1aba60e743d8409fa36a61fc0b98fc281135ec41f889f301110276bd88669298a045c039802b004a21a4a5a860700e9026e46983f111bd023648895610ef2611c061408ba23e3d6c0b9913081032fd4572816514b9019e2e380670116173c000808110f219fc1f8941103761a9425284a7025a07fa045c5c7118a17a40df40678f4e171c03385cb011a022c040c00503b6146c46184270b6e0a1c040408b81160ea41da8401080a00140ed851b0eea230c2db8259067a295414386a50d6e1ab432c836505a66224062867500e2307414b408d8b8e019c2e5809b038e00d433485c711be077442587bb050a023204dc1c7006a171c33483bf07e2234c0ee884b0f76023652595c10a6e09bc5d040678bee1e9c033408b87ee0fc462440898cd201d2041c69d18a101d60e38a9b15762a341938a7a80cf171c03a842711a6019c02d408186ca30ca03ac3f10b8e237c02d80670c6101c60388a0f22fa06648114071941e)))) (q (q (ReplayFast.packedGroup 6 0x1fa49db8065002a1f5a04cc407039e002c002c00501d1025615a9035055a4102048c24b048e0ce2047c167028d022e13a80c5016e0b5a043c3fd2c810216c1a956680a3014405740778cce5e7c3314061a5424b14157905a80bf004458b40498e520c52023c0cd00c1001638b8004802b01dc00a4003827a000a021c39d042500ee3b686e08067356464683c719ed00960f4805e802f004471b801716be372c00b8e6103161dd435a86ab0eee0fc42028ee905ae3aa41588a4702d2293200bc7771b961ad435583fd081e101c7748ea905ae3b540cc82b106f6291a008c0110df60044b368017076a002a00bc01700220094019932f0022005c012803300764742019c1ab006500ee0088017004a002c01d8301006606ac8b4840f081a05da019c00b2cda5fb43698032807759b4bf686d32f9a00ce573966705ca010c3de40278932599a012c6fb0021005e00889ff0df5004601d801722f60254008800b155e0ca48d481490666461411e8f6d01a60c040c3802506d620e43ff81cd0bd203f2012c017155e0044005803b012a0ca48d4802507e246f2012c34b223a009c8e84017802206ac0244011812a04ac01d80952b6a44747b6917b155e00941808333065246148d4801700662be41408011237a0b2c3e8403385824fba00bc03b012a2abc012832923520ccc8c283011eda38dcada918f002e472c06181d9223a0d3411e917b01a604f40238033238e0214233846d238647042aa95268067121c30983f2802f44748c7834d047a3db48bd80d3027a011c0198087238e0394a6b82ab03aa203441a87b306da118c2c280c129ae00a4048808f002d021e0ec823d08e602160ae875b05564fbc8ce4025812a02140128116802f011c71b83f30bd2005c8e1982708b614ec46c86530f86028423784c32381021604a80bd018101ee12091a88093474401dc03b030a0ff401dc049080e025401d95b503622dba01dc049080e2aac0be80f7059a00ec1548141080260740428c551f061f7c3fd807b039a10145fe407b8bd200247e9403b8076012420380950802607403d803b0092101c04a817d059a10145fe8af902b603dc555981d18aa1cdc3f383011046002c08a8697004a1bdcb7540858092101401d8049080e02540be8047303a04fc07b8aab059a31543f287e10f9201ec04281730fbe04ec65380870fce208c57c8bfd16ca0b8a043c0e506661754b8a8bfd04fa5e7404c92330956141203dc23d048206042ea8af88093025455780e102ae0124064808700f6002c08a80bb04aa1ea40128605081e02fc045812d15e24c6a064cdab02f63b5203dc301009200ec04582c101e901262068aae80770124206809500760124043807b0602103c045c1df02de05840bd8af525fd017e02f929e80f7101c024405f83d2456c1a692e68093012404a803b155e017cbd8817c80bf046c0dd800900be05540454049812a00ec5578329303a0ccc0c0823d060256d4555817d019205e4083403b812a205c0858aaf00762aac0be804901ee047c03d80790272056c0ac82a9303a032411b88130fce1f943ef883d080a1fec40b8aab0016244cc0e8af917fa3ccca24836f11aa329c2c3857f151607345318601249a2bfc094411fa98a0252085c095001603840ab80bb04aa045430284070f52103c01280bf171e57b4085931a820f02547e481732456021c8ad817b25fe0ca4973813f066649e411e830101ee02ec0838403076a0dac1128835127a1f7c0b2811e807700ec8f84181a3c205cc7c9417d9eb205cc897416f82de3d620bcc0f7069604fc17d8c5482ef4b5439b92f482df05ec8a9410781c252d414640bb81c2055cc8c8115004a0bf4b0c80be812b117404a840701762c940bd8f48812b422c7b68107012a060c05d840708b905867ac8fa71eda3f2439b8fb2801f119c007415f85f20ce200ec69f023a112400e415d843620541cd415581d60ec20a8c6c9020e61da07dc01f0f5226b40e380fb006a2a345518485150103ee0e280fb1a16330c0b3815c81f71d042c1939101f63372093c50f0c3e1d3c4be4113905e1fd2084c45f22d903fe1eb959f05ca02e437d812c81d717dc30686110c1203aa078c723070d008601080f081d7008407f40d980422342000c0210001028e01080d881370084624407f8042026a034c02103510196010892280970084025406380421cca029c02111a5014601088a4809f0084450404d80422202020c02110dd00c60108030804701fc010c0210f4a018a010c041004224744f38a271392002c0118a2d0e96531c483898d14321ed44d596c105e60e741e2947280470134029802300ca27240278127004224740208051143e057c50a898d25460d4c10c94a907d22532032c06900ca028c00583fd323101a6051806507b26494051406580ca26ac51686f913190196051800b00420144026804f0f420194203840f081a1e94c8c82d101d6289c1ce89aa80cb028c026804f314d0106010891d0082074c02680410ba60542020c041004201340278063314e2472031c021123a071c516800b131a040450c89aa80831034032806303ae002c02083b700d20422020c06500c6075c02085dd0f550106032806302aa075a011c0230f52008c010891d0116008448e802300821864bf8404187fa01041f8842715ce131c2df40a38042) (q (ReplayFast.packedGroup 6 0x2d632086a7071d02ce0e3871107b657cc2f487570dce09cca7d959f0012002c203840508020b5c539966d182e2a6c5e381c506c22f8c90240af8eae23c200ec2190db60072056c5172982229c44780f12cae0df431040a9811231d46308447038d01c603889f30df604c422e405b80960bcc03d4015802a016a044c015011100ce00a8032814f005418e406f802a01ba052c01517d1015e00a8056814700549f040a1802a465204dc0151acd026600a8be4812b005455d408d802a34f203dc015186d017e00a8cf680bb00545c3404d802a361a025c0151919011e00a8d58807f00546be4037802a32ea018c015163d005e00a8d1e8027013413b804b071e129425382fd0061004603881870df601744f9400f8df60b14544400da76e1ce411693b32aee4ba411894a9030e31348ae932724f64c8c9629575027e00dc2f493bc8007235c4f94001802a000c04886010c0a17f400085e90022408491f924522f611cc006912f0ac6023491c400d802a000c30280010c0248fc2fe924508e6004481080d122f6174c00b80910a7617a40a0800d01ee1a1428a92390b1e1f942b0855b10ce003c2279801095613ea007c0b524221d74b39924d23c2029406581168007005404886010c0a17f400085d30a7617a400b803f072205d402f8ae7238e472c06895b508e6052c88e800d238615842ad8047057a1fec00187df024204940798363014e46a2006c00f0026003201fc0150ba6000400880910c0218142fe85d10b9614ec2f4809b00f6158cada8095007e06bc12980992022422c26f852d0a4e29f45428a8704ce13ba04cc01502e23fa426f8a7d150a0b0c43b407b802a14ec2e980010bfa181430080910136036c2f48c2d014201ec04c91ca8143004488e8ffd22a6073420283f10ff6450c8ad87cd0f7d01ee2398c2d01b600442f480a1202246cc02384050802000c03d919c8143036c2f48098813700442f48123268641a4530814b019a56d48b18099a9061a1204ac0110a76158cada803f14c2119c04c8171220602547f4409988ce472c80880958296162c007889c812300540008011002a181400085d30a660254ada8090812b408429990112b6a2d32048c19312d20fc4573408d81a2137c27c842e802b1ea400a408b8e8616ea03fc0ed0a8901f6424811d02ca07140ce40758db6098c15583790ed2077403689171236296c17982190ea21cbc1cb95f70fba0a6c15b8847108a04fc120881b118e56ac15c864f029e03e4067853f08d66292035c007038a488a033c1dd00cb29d40f78a8c80c731d40f78d0a80c30bbc394876d0e8e047428b80e3105a508c0a288dc805b04d409b8079005a00ac113807680b70c746c340058b9601fc3d396db000a077402d80dd1096071c525806718a256fc48387b52a2e1ea464640058a36019400285590016018c0304005800a028cb6e40658b962d743d387a9038e0014b6d80dd10960224396806729be23d49b081bb038e1d041df83dd2c4e0412030c0eb291101563bf87810dde1bc4348806b0705013e00581dc807700543d5401f8b86005600a800b0076007c3c881c700ea071c00f803b042e0cac027936d003e5804458404f803e00ec3c8805a807700541d680fb000e014a00ac01f0076567c50c8055002a00ec07d8a19076e567c0ed98bb003e071c02a9615009e24245468a19117a071c00f83b703b61d0419585bb06b663643d781511559005607d8a19135a0edcacf81db3176007c0e39615121a013c3dc9471002a0d5c0294015935a007c00a8656809f26b400f8b5314f61b7c0e2801f038e5c0c651403b838e007c4d6874100760a24027832b00c224fc596816280c3071c00f81010512013c4d68bf715822ffa01dc01f0f2203740e3801f135a0edc3c8832b007a1c9c3a0803b0a22095c176851306b60cec4419854809f1e4406e403994ea02c4628401f8f4a007c42540238ea6543cba8401589da00545ab86df038a071cb818cc2802b061c2f484ab07ae077437c893e800b002c2068407000a074c0e781d1002a1dcc2ee875703b602a419d871d0ae61a3c2b6401583a6070c4d68a19038e037442593910119001600281a3034a103c00a8061034e101c206809505a2002c50c8b4b030e00e4c8e80b7009e008a01cc0951696002c0c38039012a008c1e28b7502d2013e8c883492355008e59e81690046404a01cd7b10135008e8c8919f236a08d40324005839e002c203840d0009005620381a5034e00540118945156e002a011c0150fd201840d281a703a6103c0e781d1004608bc113824b0072002c04883370e2e1c74027800502be5b2454c885511c2266c056404f8fd20cdc31c880b0cbd00e61c594ff0d5e09e4470813280471fa44998277053e199200ac1cf03a200540118865048e002cbd88336802b06940d1840f034e074c0e7840d001601f44ce80050f561dc40f3972b0dca00e43ac845501160054027856880c310340058407039e01840024065819e02cc1cc881d052101860d181a5081e01941688407001628640d3809901b202843d280af00c202de5a5816916e102be1689197182a46b45a5839d170d02868df800b143203641688061169605a459e8b7502022dca04cc40700161c44bd8833a80cb002c203809900ca25b4b6440658132002c20381a72f620cec19b871d048e) (ReplayFast.packedGroup 6 0x7c9a681c500b2492a009c3db004a01a400685e9000d003e0e381dd001a17a4000832b00ca0f6c00d86af2a86296c06b88e711d20e8c413872a801b004c007800d030e00540ee8521038d004e007800d030e004c00a96370039004e0078015001a061c00081dd062600340c381dd001e0a140098001002a005c3968b4b18d2143c3a680012d86574cac286c50d7a2bb446d8c80802f005c131800d001e00541e987f30001005e00780150026003400b8c692bea241c3da8018803b004c00cc0010e5a5714581959d01cd005e007800d030e00541e9814d1212223c06a81c6802b003400a8d5b002634fc0c38072802b21ac00a80170752008200bcbe7002a004c69f850f10d600041d1810d038e15e41d980ef110e32f447d85b90a4653b487583ab164100560068187002634fc0008c8f005e0772009c86b000a003c009803d001a21ac00280130122061c0ee800f1ab600043968cdd2b7e241c3da95c516120eac13683af16f62f32009c00110d600340c381dd001e004ca5288ad11561fe4a33890d2b7e02440b38ad50b522c8464783ab0eee00245c483cd0162067c0e1808e802700340c381dd001e000441f8cf8801f1e9c435400d801a0124006886b0f4e000439681c7001e296c1d1959b11f620a43d681dc801f2af4000959f013e241c3da95c5075e28f2006c86b001628640e387a700e200f4425848517fe071c3d3884b020202a2004c3ab01fd00060078013009a01ec004805f002a0254006875700020f0c1e6804b00ba51140348006801b00340238001010222b4a3387f9013607140b380090eae067c05580b100ba55c431780070062567c52e804a802b002402f8757001a011c005989700f601a402e804b0142098c05a401380021e4401d400f801a011c03d800f07b20f8402581190099003e03d8001001a026c023809502ce0714007804b07ae0f6c02e804d0e9a0e0402f400f8002026c04a81c5001a011c03d8379023201341ef803300b900063d3804d038e029c3d3804d0002003c04a83d100f5003e00083bf0f4e013405d800b00f65efc1e7805c8003002400080eb001e02541ec932e801f1e9c02680bd120e508c006804702ce577c00b400d8012007402f85cb01360054026800f012a003403780130b36136c24780a503ba1d3400c83d700b9003600a800c803b0054026800f012a002428d805f0dba0774002874d07a24ea404d890b121221d441785b70d6e1ab42508c27006e02948e494b12b0e4c9c055819500ba0fec1eb82d500b60d6200ac0150096003c0ee8009000a026c3ab85d72ae2017404a852f00bd005600483db3239003e005800f009a286405381c6801f1d94004c07b0112002401a8094801b00540e34009830e003c02687a701360024025800d038d0026007804d0f4e00240c3801d001e0134046811d0dc6017401281870f4e017c01680b1004e3ffc06387d1005201da013c1870f4200462f083570025003e1e8808d038e003c04c810f105e242405e400f801e071cacf80a6801f02340e3805d014e0f443a995f9121220bc087809900220ea40074011808e004402e83d1011a059c0b5804b2b3e026403081c680230f44023808d02ce1f2a007c187008201bc029400d83ba02541bc808d0afa00540b282f3023a1d4c0068547001e017413186f30162017a007c44507861b9c0078031127621144178b5500be08442248111007d003e1e1811d0c5e126405582110342044c5aa400d87860474446889527021fe4419943b008a24ec0d08b5500ba097401880ab04220b9452c400383ba000c1e6800d2c5a0042001c7a716ee000c5ab400d8f4e251400681dd001e000c5ab943919dd003e6728b772056358a006c4e92766249c117822d0be60a8414f802b2e1e01e43698d1700da04bc006823e8007251400787a3010a1d5c00180b909320b9437d8b10800701b408280b120b658b4001400f8d5e1b9c007802727ba00e4980905b016201741d18b2e8073009c35793dd009e1b9c3d383cd015e2cbc1d1808700d5009e00786e7004e2d2c01c806d20b5009e00786e700da4c0482d80b1073a0172008c01103765ec40088027037a625cb338426804f00440de8075084e599c451871101be06ec4a2800b06760cfc0a9840b135e29cc013954880eb2b74008c011003602fc0088095128a1b9c03a40bf804a139203aca7514a22ad40ee806d00ea086455b92a0804301040108052815f02bc03d40bdac2a071a05dc39100f6002c1d483b50062351402540b796d62dfc5ab812716c102d6183838480e317a40028ad280ab4fc402a40678dda565a02bcaa912521352028c5e9007500261f280252bba0024bdf800680371e9c00d87570f46001c034804880371e9c00d80070f3a1784028804880371e9c3d1801b0093019c0e3401d811a077404a805d00be007401f40258f4e006e4d68025003601242be8577181d009600d80490eaa0774617844d183e05b45ff401b87b61e7402b80b50e221d543ab981f26be09dc1178407080201c4012801b2b6a55f4129924480af1e743878056816b0f6cc8c800a81670f9caa5800a815f0f3402e404980921d5c3d38d2c80931d5c38883db2be62c0c3aa87571a7202cc05781c72c9223ec41488fd118e0e941ed87570e221c0460b8b6b2f5a193c69a8669016a07b40249919178d))) (q (ReplayFast.packedGroup 5 0x1e9c00740118022004c01d800d00020014661989716c2097c57e80b318c2126c1ce816900aa5212008c011002700345464011807626b401a81c70026000439180050022025a009c0050002004c6344011838e0014000839d0022004e0568c508023002c000839d074a31a45418b02801f00346904005801a004400287a701b900160068d0b002200146818001038e1c8c007877d0f4e2a34690811d07a257ec4848907105e1ed407194df177e328c1d485b9008100460068011151a00d40068011151a344400280930b2a340c68581c701ba176c661843519460f844a28d1900161c949a081db02123452008c001001a34440028d03001e004c63083c30021004e00680051a0634440e3801311fe1ee4326401180fa16a2002c0050021004e00680012b3a59240418bbe800b001401d80050bae028a008c00d1a15003e606800d801a17a40e3832b00021cb400a94eb120a553445988e90bda036c007874709c61d7c258836308ea00444e389c310f9004639694a5020622ac47f817f0efd003e0098c17001a004400781c70002005448285e9065653ac45985ed01b623a45c0801706022ffc4c58987185e040c27887430116050c63c875e802f003c0088b81001a071c000801529d623a42f4832b17fe30bc5cc81030c3e1d0c04583050a31005600a8c1f0026305c007801107c2647200ac0130022003c1f081c703de0054226991d18d100560098011001e071c69280631006002a009c011001e0f840e38001001a17a439687690a7600542ca8013002e006466e801b00c6355401286e328ea23ecae280b31611006e2bb898100fe11241a283512e4500662bb850f0e5a1da4a3094eb09c622342a1834b068e3b84c7f81710045005e008800f07c2071c00981ef0a7600342f485950aee00043968769089a176c6288945265a321c4c0834f00fd004e00980158e8a071a009c00d0aee143c000872d002a005c00c88b3002617ba00cc7690f6a019c46e40178ed2220c44387c511f6019a00ac2ed001e0004006800b002a004cb0e9563116a0e4445e8057038d005600780110002220c443944311f628343bd8c1f089a2fc2009c00f001a15dc287801107c200043968b4330de05fcaf888fb11ea223ca2195df183e2ffc2ed8409128a30ba008c0510019003e00685e90076071c4ec80130022000400685e906561cb40078c5129a232d4622400f802200342f4832b001e14d463a40138022003c0ee800d0e8e07bc634811d038a50c2008c00d0bd20cac00783db03ba004c2ca8011004a0f6c000872d0ed255c44a293a7265a0f3405b82ef165d004e1ed991d001e00342f480130656) (q (ReplayFast.packedGroup 2 0x241d78be70f4e0f6c0038bd300062ebc24d8442801f002c0c381dd0e9a0f4400288b90001002e009800b143200440078c508023001400081c70e460272007c015001a003c546800d26d62bf2007c011001e000400281c7144a241ca1187230086005e0068c60802b004400086c5001e1b741d081c6801f) (ReplayFast.packedGroup 1 0x30002071cb1288f52886002c002800d0102330a001c001073a005c00083a507460e440068afd0eee003c0058187000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36767 : (runProg 6 (evenMask 217) (s36767,get4 s36767 0) p36767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h46 h47 h56 h64 h77 h78 h91 h96 h103 h106 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36767 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R Z6917 u77 77),(R u1 Z4 1)⟩,⟨Z901,Z4674,Z7429,Z901⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2488 128),Z6190,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z175,Z3696,(R Z7057 u77 77),Z175⟩,⟨Z1088,(R (R (R Z5008 u56 56) u103 103) u120 120),Z7567,Z1088⟩,⟨(R u68 Z1857 68),(R (R Z5573 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6406,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R Z7160 u47 47),(R u65 Z427 65)⟩,⟨Z1288,Z5159,(R Z7738 u47 47),Z1288⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5756 u106 106),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2930 121),Z6646,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4330 u91 91) u106 106),(R Z7309 u77 77),(R u14 Z666 14)⟩,⟨Z1471,Z5305,Z1471,Z1471⟩,⟨Z2253,Z5868,Z2253,Z2253⟩,⟨(R (R Z3182 u46 46) u64 64),Z6788,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3548,(R Z6942 u46 46),(R u65 Z24 65)⟩,⟨Z942,(R (R Z4713 u56 56) u120 120),(R Z7449 u46 46),Z942⟩,⟨Z1706,(R Z5487 u91 91),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6248 u77 77),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3732,Z7076,(R Z275 u78 78)⟩,⟨Z1124,Z5029,(R Z7602 u47 47),Z1124⟩,⟨(R u117 Z1905 117),(R Z5667 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z6470,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z515,Z4115,Z7189,Z515⟩,⟨Z1319,(R (R Z5189 u56 56) u120 120),(R Z7773 u47 47),Z1319⟩,⟨(R u121 Z2126 121),(R (R (R Z5785 u56 56) u106 106) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R Z6702 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R Z731 u47 47),Z4387,(R Z7343 u77 77),(R Z731 u47 47)⟩,⟨Z1518,(R (R Z5336 u56 56) u120 120),Z1518,Z1518⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨(R u128 Z3247 128),Z6820,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3589,(R Z6979 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4920,(R Z7476 u47 47),(R u4 Z987 4)⟩,⟨(R Z1763 u106 106),(R Z5521 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,Z6298,Z2608,Z2608⟩⟩,⟨⟨(R Z329 u103 103),Z3784,(R Z7103 u46 46),(R Z329 u103 103)⟩,⟨Z1161,(R Z5055 u124 124),Z7650,Z1161⟩,⟨Z1961,(R (R Z5709 u103 103) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2760 53),Z6526,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4196 u91 91),Z7229,(R u4 Z555 4)⟩,⟨Z1340,(R (R (R Z5218 u56 56) u91 91) u120 120),(R Z7824 u47 47),Z1340⟩,⟨(R Z2210 u47 47),(R Z5814 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3000 57),Z6739,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z757 u77 77),(R Z4523 u103 103),(R (R Z7373 u46 46) u77 77),(R Z757 u77 77)⟩,⟨Z1564,(R (R Z5379 u106 106) u124 124),Z1564,Z1564⟩,⟨(R (R Z2396 u78 78) u106 106),Z6070,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3353,(R Z6844 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,Z7017,(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R Z4956 u91 91) u106 106),Z7513,(R u53 Z1032 53)⟩,⟨(R Z1817 u103 103),(R (R (R Z5547 u56 56) u106 106) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2660,(R Z6336 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z365 68),Z3840,Z7128,(R u68 Z365 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5096 u91 91),(R Z7694 u47 47),(R (R Z1207 u32 32) u56 56)⟩,⟨Z1990,(R Z5732 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2822 53),Z6581,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4271 u103 103),(R Z7275 u47 47),(R u68 Z592 68)⟩,⟨Z1398,(R (R (R Z5273 u56 56) u106 106) u120 120),Z1398,Z1398⟩,⟨Z2232,(R Z5840 u124 124),Z2232,Z2232⟩,⟨(R Z3074 u64 64),(R Z6767 u77 77),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4600,(R Z7407 u46 46),(R u65 Z843 65)⟩,⟨(R u96 Z1589 96),Z5411,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2449 u103 103),Z6130,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3424,Z6892,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R Z6922 u77 77),(R u1 Z10 1)⟩,⟨Z913,(R Z4682 u124 124),Z7434,Z913⟩,⟨(R u96 Z1649 96),(R (R Z5465 u91 91) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2492 128),Z6206,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3713,(R Z7063 u77 77),(R u65 Z202 65)⟩,⟨Z1101,(R Z5012 u106 106),(R Z7575 u47 47),Z1101⟩,⟨(R u68 Z1863 68),Z5579,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6422,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u14 Z446 14),Z3883,(R (R Z7167 u46 46) u47 47),(R u14 Z446 14)⟩,⟨Z1299,(R (R Z5168 u56 56) u120 120),(R Z7745 u47 47),Z1299⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5760 u106 106),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2934 121),(R Z6662 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z706,(R (R (R Z4354 u56 56) u91 91) u120 120),(R Z7321 u77 77),Z706⟩,⟨(R Z1496 u77 77),(R (R Z5309 u56 56) u120 120),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2261,Z5954,Z2261,Z2261⟩,⟨(R u128 Z3198 128),Z6795,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z6961,(R u65 Z30 65)⟩,⟨Z966,(R (R Z4718 u56 56) u120 120),Z7456,Z966⟩,⟨Z1729,(R Z5494 u91 91),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6262 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3738,Z7080,(R Z280 u78 78)⟩,⟨Z1128,Z5041,Z7633,Z1128⟩,⟨(R Z1919 u103 103),(R (R Z5676 u56 56) u120 120),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2742 117),(R Z6480 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z523,Z4134,Z7193,Z523⟩,⟨Z1326,(R Z5193 u91 91),Z7785,Z1326⟩,⟨Z2145,Z5795,Z2145,Z2145⟩,⟨(R u57 Z2950 57),Z6719,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z739,(R (R Z4407 u56 56) u120 120),(R (R Z7349 u46 46) u77 77),Z739⟩,⟨(R u96 Z1527 96),Z5362,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2320 u46 46),(R Z6014 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z6826 u47 47),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3595,Z6992,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4926 u103 103),Z7481,(R u68 Z1002 68)⟩,⟨Z1782,(R Z5533 u103 103),Z1782,Z1782⟩,⟨Z2613,Z6308,Z2613,Z2613⟩⟩,⟨⟨Z334,Z3791,Z7112,Z334⟩,⟨Z1167,Z5066,Z7662,Z1167⟩,⟨Z1966,(R (R Z5716 u103 103) u106 106),Z1966,Z1966⟩,⟨(R u117 Z2784 117),Z6542,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4237 u56 56) u120 120),Z7242,(R u4 Z563 4)⟩,⟨Z1346,Z5228,(R (R Z7837 u46 46) u47 47),Z1346⟩,⟨(R Z2215 u47 47),Z5822,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3010 57),(R Z6744 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z4540 u56 56) u103 103) u120 120),(R (R Z7385 u47 47) u77 77),(R u14 Z771 14)⟩,⟨Z1568,Z5389,Z1568,Z1568⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6086 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3373,(R Z6852 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R Z7023 u46 46),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),(R (R Z4963 u91 91) u124 124),Z7520,(R u117 Z1053 117)⟩,⟨(R u4 Z1827 4),(R (R Z5555 u56 56) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6350,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z372 68),Z3859,Z7132,(R u68 Z372 68)⟩,⟨(R u96 Z1222 96),(R Z5105 u106 106),(R Z7702 u47 47),(R u96 Z1222 96)⟩,⟨Z2030,(R (R (R Z5739 u56 56) u103 103) u120 120),Z2030,Z2030⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6588 u46 46),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4298 u56 56) u120 120),(R (R Z7287 u46 46) u47 47),(R u14 Z609 14)⟩,⟨Z1410,Z5278,Z1410,Z1410⟩,⟨Z2236,(R (R Z5849 u56 56) u120 120),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6773 u77 77),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4609 u124 124),Z7413,(R u65 Z854 65)⟩,⟨Z1599,(R Z5416 u124 124),Z1599,Z1599⟩,⟨Z2454,Z6145,Z2454,Z2454⟩,⟨Z3430,(R Z6897 u46 46),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R (R Z6928 u46 46) u77 77),(R u1 Z15 1)⟩,⟨Z917,(R (R Z4694 u56 56) u120 120),(R Z7440 u46 46),Z917⟩,⟨(R u96 Z1653 96),(R (R Z5471 u91 91) u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u128 Z2496 128),(R Z6218 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3721,Z7068,(R u65 Z214 65)⟩,⟨Z1113,(R Z5019 u106 106),(R Z7584 u46 46),Z1113⟩,⟨(R u53 Z1874 53),(R Z5585 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6442,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z469,(R (R Z3959 u56 56) u120 120),(R Z7176 u77 77),Z469⟩,⟨Z1307,Z5176,(R Z7756 u47 47),Z1307⟩,⟨(R u57 Z2089 57),(R (R (R Z5770 u56 56) u106 106) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),(R Z6677 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z711,(R Z4361 u91 91),(R (R Z7329 u47 47) u77 77),Z711⟩,⟨Z1500,(R (R Z5316 u91 91) u103 103),Z1500,Z1500⟩,⟨Z2268,Z5970,Z2268,Z2268⟩,⟨Z3211,Z6801,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,Z6966,(R u65 Z34 65)⟩,⟨Z970,(R Z4726 u124 124),Z7463,Z970⟩,⟨Z1738,(R (R Z5500 u91 91) u124 124),Z1738,Z1738⟩,⟨Z2582,(R Z6274 u77 77),Z2582,Z2582⟩⟩,⟨⟨Z301,Z3758,Z7086,Z301⟩,⟨Z1137,Z5045,Z7641,Z1137⟩,⟨(R Z1948 u46 46),(R (R Z5694 u56 56) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2747 117),Z6498,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z541,Z4166,(R Z7199 u47 47),Z541⟩,⟨Z1330,Z5206,Z7798,Z1330⟩,⟨(R Z2158 u46 46),Z5801,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2954 57),(R Z6728 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z749,Z4418,(R Z7357 u77 77),Z749⟩,⟨Z1533,(R (R Z5370 u103 103) u124 124),Z1533,Z1533⟩,⟨(R Z2344 u77 77),Z6034,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3325,Z6833,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3613,(R Z6998 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4933 u56 56) u120 120),Z7501,(R u68 Z1010 68)⟩,⟨Z1790,(R (R (R Z5538 u56 56) u103 103) u120 120),Z1790,Z1790⟩,⟨Z2639,Z6320,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3801,Z7118,(R u4 Z341 4)⟩,⟨Z1176,(R Z5078 u106 106),Z7676,Z1176⟩,⟨Z1970,(R Z5720 u103 103),Z1970,Z1970⟩,⟨(R u117 Z2788 117),Z6550,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4249,Z7252,(R u68 Z577 68)⟩,⟨Z1355,Z5234,Z1355,Z1355⟩,⟨Z2221,Z5826,Z2221,Z2221⟩,⟨(R u57 Z3014 57),Z6749,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4566 u106 106),(R (R (R Z7392 u46 46) u47 47) u77 77),(R u96 Z792 96)⟩,⟨Z1572,Z5396,Z1572,Z1572⟩,⟨Z2433,Z6102,Z2433,Z2433⟩,⟨Z3386,(R Z6874 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3682,Z7038,(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),Z4970,Z7526,(R u117 Z1062 117)⟩,⟨(R u4 Z1834 4),Z5559,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2680,Z6366,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z379 68),Z3866,Z7139,(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),Z5113,(R Z7723 u46 46),(R u57 Z1242 57)⟩,⟨Z2035,(R (R Z5744 u103 103) u124 124),Z2035,Z2035⟩,⟨(R u57 Z2918 57),Z6606,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4306,(R Z7296 u77 77),(R u14 Z653 14)⟩,⟨(R Z1420 u32 32),(R (R Z5288 u56 56) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2240,Z5855,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6777 u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z879,(R (R Z4634 u56 56) u120 120),(R Z7419 u46 46),Z879⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R (R Z5427 u56 56) u91 91) u120 120),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6156 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3454,Z6905,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z6936,(R u65 Z20 65)⟩,⟨Z935,(R (R (R Z4709 u56 56) u120 120) u124 124),Z7445,Z935⟩,⟨(R u65 Z1692 65),(R (R Z5478 u91 91) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2500 128),(R Z6234 u77 77),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z251,Z3726,Z7072,Z251⟩,⟨Z1119,Z5023,Z7592,Z1119⟩,⟨(R u53 Z1883 53),(R Z5657 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2731 53),Z6458,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4106 u56 56) u120 120),(R Z7182 u77 77),(R (R Z492 u78 78) u106 106)⟩,⟨Z1312,(R (R Z5183 u56 56) u120 120),Z7761,Z1312⟩,⟨(R u57 Z2099 57),(R (R (R Z5779 u56 56) u106 106) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2942 121),(R (R Z6689 u46 46) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z719,(R Z4368 u91 91),(R Z7337 u77 77),Z719⟩,⟨(R u14 Z1508 14),(R (R (R Z5323 u56 56) u91 91) u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5985,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6812,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3583,Z6973,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z4912,(R Z7470 u46 46),(R u4 Z980 4)⟩,⟨Z1750,(R (R (R Z5505 u56 56) u91 91) u120 120),Z1750,Z1750⟩,⟨Z2600,(R (R Z6282 u47 47) u77 77),Z2600,Z2600⟩⟩,⟨⟨Z306,Z3762,Z7095,Z306⟩,⟨Z1155,(R (R (R Z5051 u56 56) u120 120) u124 124),Z7646,Z1155⟩,⟨Z1954,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1954,Z1954⟩,⟨(R u117 Z2752 117),Z6514,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z546,(R Z4178 u124 124),Z7221,Z546⟩,⟨Z1336,(R (R Z5211 u91 91) u103 103),Z7806,Z1336⟩,⟨(R Z2162 u46 46),(R (R Z5807 u56 56) u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2979 121),Z6735,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z753 u77 77),(R (R Z4499 u56 56) u120 120),(R Z7364 u77 77),(R Z753 u77 77)⟩,⟨(R u96 Z1541 96),(R Z5375 u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2376,Z6050,Z2376,Z2376⟩,⟨Z3337,Z6840,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3635,(R Z7005 u46 46),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R Z4937 u91 91),(R Z7508 u46 46),(R u68 Z1016 68)⟩,⟨(R Z1813 u103 103),(R Z5542 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2648,Z6330,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z351 4),Z3830,Z7123,(R u4 Z351 4)⟩,⟨Z1180,(R Z5085 u124 124),Z7689,Z1180⟩,⟨Z1974,(R Z5724 u103 103),Z1974,Z1974⟩,⟨(R u53 Z2818 53),Z6562,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4253 u91 91),Z7260,(R u68 Z586 68)⟩,⟨Z1367,(R Z5267 u103 103),Z1367,Z1367⟩,⟨Z2225,(R (R Z5833 u56 56) u120 120),Z2225,Z2225⟩,⟨(R u121 Z3039 121),(R Z6760 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4581 u106 106),Z7399,(R u1 Z814 1)⟩,⟨(R u96 Z1582 96),(R Z5405 u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2440,Z6118,Z2440,Z2440⟩,⟨Z3415,Z6888,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3689,(R Z7053 u77 77),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z4978,(R Z7535 u46 46),(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),Z5565,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2692 u56 56),(R Z6386 u46 46),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R Z7149 u47 47),(R u1 Z402 1)⟩,⟨(R u121 Z1271 121),(R Z5135 u124 124),Z7734,(R u121 Z1271 121)⟩,⟨(R Z2055 u56 56),(R (R (R Z5749 u56 56) u103 103) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2926 57),Z6622,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4313 u91 91),(R Z7302 u77 77),(R u14 Z658 14)⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨Z2245,(R (R Z5859 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3158,Z6783,Z3158,Z3158⟩⟩,⟨⟨Z888,(R (R Z4657 u56 56) u120 120),Z7425,Z888⟩,⟨(R u96 Z1640 96),(R (R Z5451 u91 91) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2484,Z6174,Z2484,Z2484⟩,⟨Z3467,Z6911,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z6919 u77 77),(R u1 Z5 1)⟩,⟨Z903,Z4676,(R Z7430 u46 46),Z903⟩,⟨(R u96 Z1646 96),(R (R Z5462 u91 91) u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2489,Z6194,Z2489,Z2489⟩⟩,⟨⟨(R u1 Z176 1),Z3707,(R Z7058 u77 77),(R u1 Z176 1)⟩,⟨Z1090,(R (R Z5009 u103 103) u124 124),Z7568,Z1090⟩,⟨(R u68 Z1859 68),(R Z5574 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2715 u120 120),Z6410,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R Z7163 u46 46),(R u65 Z428 65)⟩,⟨Z1289,(R (R Z5161 u56 56) u120 120),Z7739,Z1289⟩,⟨(R Z2078 u103 103),(R (R (R Z5757 u56 56) u106 106) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2931 121),Z6654,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4337 u91 91),(R Z7310 u77 77),(R u14 Z669 14)⟩,⟨Z1472,Z5306,Z1472,Z1472⟩,⟨Z2254,(R (R (R Z5869 u56 56) u120 120) u124 124),Z2254,Z2254⟩,⟨(R Z3183 u46 46),(R Z6789 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R Z6943 u47 47),(R u65 Z25 65)⟩,⟨Z950,(R (R Z4714 u56 56) u120 120),(R Z7450 u47 47),Z950⟩,⟨Z1712,(R (R (R Z5490 u56 56) u91 91) u120 120),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6250 u77 77),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3733,Z7077,(R Z276 u78 78)⟩,⟨Z1125,(R (R Z5032 u56 56) u120 120),(R Z7615 u47 47),Z1125⟩,⟨(R u117 Z1907 117),(R (R (R Z5668 u56 56) u106 106) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z6471,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z517,Z4122,Z7190,Z517⟩,⟨Z1320,(R Z5190 u124 124),(R Z7779 u47 47),Z1320⟩,⟨(R u121 Z2128 121),(R (R Z5787 u106 106) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z6714,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z736,Z4398,(R Z7344 u77 77),Z736⟩,⟨(R u14 Z1519 14),Z5338,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6002,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3263,Z6823,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z6982,Z88⟩,⟨(R u4 Z989 4),Z4921,Z7477,(R u4 Z989 4)⟩,⟨(R Z1764 u106 106),Z5523,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2609,Z6302,Z2609,Z2609⟩⟩,⟨⟨(R Z330 u103 103),Z3786,Z7107,(R Z330 u103 103)⟩,⟨Z1163,Z5056,(R Z7656 u46 46),Z1163⟩,⟨Z1962,(R (R (R (R Z5713 u56 56) u103 103) u106 106) u120 120),Z1962,Z1962⟩,⟨(R u53 Z2761 53),Z6533,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4198,(R Z7234 u46 46),(R u4 Z557 4)⟩,⟨Z1342,(R (R Z5219 u91 91) u124 124),(R Z7833 u46 46),Z1342⟩,⟨(R Z2212 u47 47),(R Z5815 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3001 57),Z6740,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z758,(R (R (R Z4537 u56 56) u103 103) u120 120),(R (R Z7379 u46 46) u77 77),Z758⟩,⟨Z1565,(R Z5380 u106 106),Z1565,Z1565⟩,⟨(R (R Z2397 u78 78) u106 106),Z6074,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3355,(R Z6845 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3644,(R Z7018 u46 46),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z4957 u91 91),Z7514,(R u53 Z1038 53)⟩,⟨Z1818,(R (R Z5548 u106 106) u124 124),Z1818,Z1818⟩,⟨Z2661,(R Z6338 u47 47),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z366 68),Z3841,Z7129,(R u68 Z366 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z5098 u56 56) u91 91) u120 120),Z7695,(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z1998 u47 47),(R Z5733 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2843 117),Z6582,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z595,(R Z4274 u106 106),(R Z7279 u46 46),Z595⟩,⟨Z1403,(R (R Z5274 u106 106) u124 124),Z1403,Z1403⟩,⟨Z2233,(R (R Z5843 u56 56) u120 120),Z2233,Z2233⟩,⟨(R Z3075 u64 64),(R Z6768 u77 77),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R Z7408 u47 47),(R u65 Z845 65)⟩,⟨Z1593,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1593,Z1593⟩,⟨Z2450,Z6134,Z2450,Z2450⟩,⟨Z3425,Z6893,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R Z6923 u77 77),(R u1 Z12 1)⟩,⟨Z914,(R Z4683 u124 124),Z7435,Z914⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5466 u91 91) u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2493,Z6210,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z207 65),Z3716,(R (R Z7064 u46 46) u77 77),(R u65 Z207 65)⟩,⟨Z1105,(R Z5014 u106 106),Z7576,Z1105⟩,⟨(R u68 Z1864 68),(R (R (R Z5581 u56 56) u120 120) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),Z6430,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u14 Z452 14),Z3884,(R Z7168 u46 46),(R u14 Z452 14)⟩,⟨Z1300,Z5170,(R Z7750 u46 46),Z1300⟩,⟨(R Z2082 u120 120),(R (R (R Z5764 u56 56) u106 106) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2935 121),Z6666,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z707,(R (R (R Z4355 u56 56) u91 91) u120 120),(R Z7322 u77 77),Z707⟩,⟨(R Z1497 u77 77),(R Z5311 u124 124),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2264,Z5958,Z2264,Z2264⟩,⟨(R u128 Z3199 128),Z6796,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,Z6962,(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z4719 u56 56) u120 120),(R Z7457 u46 46),(R Z967 u91 91)⟩,⟨Z1734,(R (R (R Z5495 u56 56) u91 91) u120 120),Z1734,Z1734⟩,⟨Z2560,(R Z6266 u77 77),Z2560,Z2560⟩⟩,⟨⟨Z281,Z3739,Z7083,Z281⟩,⟨Z1129,Z5042,Z7635,Z1129⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨(R u117 Z2743 117),(R Z6482 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z526,Z4142,Z7196,Z526⟩,⟨Z1327,Z5194,(R Z7787 u46 46),Z1327⟩,⟨Z2151,Z5796,Z2151,Z2151⟩,⟨(R u57 Z2951 57),Z6721,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z740,(R (R Z4408 u56 56) u120 120),(R (R Z7350 u47 47) u77 77),Z740⟩,⟨(R u96 Z1528 96),(R (R Z5363 u103 103) u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2322,(R Z6016 u46 46),Z2322,Z2322⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z6829,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3596,Z6995,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4927 u106 106),(R (R Z7483 u46 46) u47 47),(R u68 Z1004 68)⟩,⟨Z1787,(R Z5534 u103 103),Z1787,Z1787⟩,⟨Z2623,Z6310,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z335 4),Z3794,Z7113,(R u4 Z335 4)⟩,⟨Z1172,Z5072,Z7665,Z1172⟩,⟨Z1967,(R Z5717 u103 103),Z1967,Z1967⟩,⟨(R u117 Z2785 117),Z6545,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4238 u56 56) u120 120),(R Z7244 u46 46),(R u4 Z564 4)⟩,⟨Z1347,(R (R Z5231 u56 56) u120 120),(R Z7838 u46 46),Z1347⟩,⟨Z2216,Z5823,Z2216,Z2216⟩,⟨(R u57 Z3011 57),(R Z6745 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4558 u106 106),(R (R Z7388 u46 46) u77 77),(R u14 Z773 14)⟩,⟨Z1569,Z5390,Z1569,Z1569⟩,⟨Z2428,(R Z6088 u46 46),Z2428,Z2428⟩,⟨Z3375,(R Z6853 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R Z7027 u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R Z4964 u91 91),Z7522,(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),(R Z5556 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,Z6354,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z373 68),Z3860,(R Z7133 u46 46),(R u68 Z373 68)⟩,⟨(R Z1231 u120 120),Z5107,(R Z7708 u46 46),(R Z1231 u120 120)⟩,⟨Z2031,(R (R Z5740 u103 103) u124 124),Z2031,Z2031⟩,⟨(R u57 Z2914 57),(R Z6589 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z615,(R (R Z4299 u56 56) u120 120),(R Z7290 u47 47),Z615⟩,⟨(R Z1415 u32 32),(R (R Z5281 u56 56) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2237,Z5852,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6774 u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z859,(R Z4612 u124 124),Z7414,Z859⟩,⟨(R Z1605 u91 91),Z5417,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2472,Z6146,Z2472,Z2472⟩,⟨Z3445,(R Z6901 u77 77),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R (R Z6929 u47 47) u77 77),(R u1 Z16 1)⟩,⟨Z922,(R (R Z4695 u56 56) u120 120),(R Z7441 u47 47),Z922⟩,⟨Z1659,(R (R Z5472 u91 91) u106 106),Z1659,Z1659⟩,⟨(R u128 Z2497 128),(R Z6222 u47 47),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R Z225 u77 77),Z3722,Z7069,(R Z225 u77 77)⟩,⟨Z1114,(R Z5020 u106 106),Z7586,Z1114⟩,⟨(R u53 Z1877 53),Z5586,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2726 53),Z6450,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4061 u91 91),(R Z7177 u77 77),(R (R Z488 u78 78) u106 106)⟩,⟨Z1308,Z5177,Z7757,Z1308⟩,⟨(R u57 Z2091 57),(R Z5773 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2939 121),(R Z6678 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z713,(R Z4362 u91 91),(R Z7332 u77 77),Z713⟩,⟨Z1505,(R (R Z5317 u91 91) u106 106),Z1505,Z1505⟩,⟨Z2275,Z5974,Z2275,Z2275⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6802 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3579,(R Z6967 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4730,(R Z7464 u46 46),(R u4 Z973 4)⟩,⟨Z1739,(R Z5502 u91 91),Z1739,Z1739⟩,⟨Z2585,(R (R Z6277 u46 46) u77 77),Z2585,Z2585⟩⟩,⟨⟨Z302,Z3759,Z7087,Z302⟩,⟨Z1143,Z5046,Z7643,Z1143⟩,⟨(R Z1949 u46 46),(R Z5695 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2748 117),Z6501,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4173 u56 56) u120 120),(R Z7212 u47 47),(R Z543 u91 91)⟩,⟨Z1331,Z5207,(R Z7800 u47 47),Z1331⟩,⟨(R Z2159 u46 46),Z5802,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2955 57),(R Z6732 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z750,Z4490,(R (R Z7358 u46 46) u77 77),Z750⟩,⟨Z1535,(R Z5371 u103 103),Z1535,Z1535⟩,⟨(R Z2345 u77 77),(R Z6038 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3327,(R Z6835 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,Z7001,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4934 u124 124),Z7502,(R u68 Z1012 68)⟩,⟨Z1793,(R (R Z5539 u103 103) u124 124),Z1793,Z1793⟩,⟨Z2645,Z6322,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z345 4),Z3803,Z7119,(R u4 Z345 4)⟩,⟨Z1177,Z5080,(R Z7678 u46 46),Z1177⟩,⟨Z1971,(R (R (R Z5721 u56 56) u103 103) u120 120),Z1971,Z1971⟩,⟨(R u117 Z2789 117),(R Z6554 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4250,(R Z7253 u46 46),(R u68 Z580 68)⟩,⟨Z1358,(R (R Z5254 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2222,Z5827,Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z6751,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4574 u56 56) u106 106) u120 120),(R (R Z7393 u46 46) u77 77),(R u96 Z794 96)⟩,⟨Z1573,(R (R Z5399 u56 56) u120 120),Z1573,Z1573⟩,⟨Z2434,(R Z6106 u77 77),Z2434,Z2434⟩,⟨Z3390,(R (R Z6878 u46 46) u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3683,Z7042,(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),Z4972,(R Z7528 u47 47),(R u117 Z1064 117)⟩,⟨(R u4 Z1836 4),Z5560,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2681,Z6370,Z2681,Z2681⟩⟩,⟨⟨Z387,Z3868,(R Z7141 u46 46),Z387⟩,⟨(R u57 Z1248 57),Z5114,(R Z7724 u47 47),(R u57 Z1248 57)⟩,⟨Z2039,(R Z5745 u103 103),Z2039,Z2039⟩,⟨(R u57 Z2920 57),Z6610,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4309,(R Z7297 u77 77),(R u14 Z654 14)⟩,⟨(R u96 Z1431 96),(R Z5289 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2241,Z5856,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6780,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z882,(R (R Z4636 u56 56) u120 120),Z7421,Z882⟩,⟨(R u96 Z1637 96),(R (R Z5428 u91 91) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6158 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3462,Z6907,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z6937,(R u65 Z21 65)⟩,⟨Z938,(R (R (R Z4710 u56 56) u120 120) u124 124),Z7446,Z938⟩,⟨(R u65 Z1694 65),(R Z5479 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2502,(R Z6238 u77 77),Z2502,Z2502⟩⟩,⟨⟨Z258,Z3727,Z7073,Z258⟩,⟨Z1121,(R (R Z5025 u56 56) u120 120),(R Z7594 u47 47),Z1121⟩,⟨(R u53 Z1885 53),(R Z5658 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z6462,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z493,(R (R Z4107 u56 56) u120 120),(R Z7183 u77 77),Z493⟩,⟨Z1313,Z5186,(R (R Z7763 u46 46) u47 47),Z1313⟩,⟨(R u121 Z2121 121),(R Z5781 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z722,(R Z4378 u103 103),(R Z7338 u77 77),Z722⟩,⟨Z1509,(R Z5326 u91 91),Z1509,Z1509⟩,⟨(R (R Z2292 u106 106) u124 124),Z5986,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3237 u47 47),(R Z6814 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3585,Z6976,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z4915,(R Z7471 u47 47),(R u4 Z982 4)⟩,⟨(R Z1760 u106 106),(R (R Z5506 u91 91) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2601,(R Z6286 u77 77),Z2601,Z2601⟩⟩,⟨⟨Z315,Z3763,Z7096,Z315⟩,⟨Z1156,(R (R Z5052 u56 56) u120 120),Z7647,Z1156⟩,⟨Z1955,(R (R Z5703 u56 56) u120 120),Z1955,Z1955⟩,⟨Z2753,(R Z6517 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z548 4),Z4182,(R Z7223 u46 46),(R u4 Z548 4)⟩,⟨Z1337,(R (R Z5212 u91 91) u106 106),Z7810,Z1337⟩,⟨Z2189,(R (R (R Z5811 u56 56) u120 120) u124 124),Z2189,Z2189⟩,⟨(R u121 Z2981 121),Z6736,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z754 u77 77),(R Z4502 u124 124),(R Z7365 u77 77),(R Z754 u77 77)⟩,⟨Z1544,(R Z5376 u106 106),Z1544,Z1544⟩,⟨Z2377,Z6054,Z2377,Z2377⟩,⟨Z3341,Z6841,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3637,(R Z7006 u47 47),(R u4 Z154 4)⟩,⟨Z1018,(R (R Z4948 u56 56) u120 120),(R Z7509 u47 47),Z1018⟩,⟨(R Z1814 u103 103),(R Z5543 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2649,Z6332,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z352 4),Z3833,(R Z7124 u46 46),(R u4 Z352 4)⟩,⟨Z1181,Z5086,Z7691,Z1181⟩,⟨Z1975,(R Z5727 u103 103),Z1975,Z1975⟩,⟨(R u53 Z2819 53),Z6570,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4254 u91 91),(R Z7261 u46 46),(R u68 Z587 68)⟩,⟨Z1394,(R Z5268 u106 106),Z1394,Z1394⟩,⟨Z2226,(R (R Z5834 u56 56) u120 120),Z2226,Z2226⟩,⟨Z3062,(R Z6761 u47 47),Z3062,Z3062⟩⟩,⟨⟨(R u1 Z817 1),(R Z4582 u106 106),Z7400,(R u1 Z817 1)⟩,⟨(R u96 Z1583 96),Z5407,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2443,Z6122,Z2443,Z2443⟩,⟨Z3417,Z6889,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3690,(R Z7054 u77 77),(R u68 Z172 68)⟩,⟨Z1070,(R (R Z4998 u56 56) u120 120),(R Z7536 u47 47),Z1070⟩,⟨(R u68 Z1851 68),(R (R Z5568 u56 56) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2695,(R Z6390 u47 47),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z415 65),Z3876,(R Z7154 u46 46),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5144 u56 56) u103 103) u120 120),Z7735,(R u121 Z1279 121)⟩,⟨(R Z2056 u56 56),(R (R Z5750 u103 103) u124 124),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2927 57),Z6634,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4314 u91 91),(R (R Z7303 u46 46) u77 77),(R u14 Z660 14)⟩,⟨Z1450,(R (R Z5299 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2246,(R (R (R Z5863 u56 56) u120 120) u124 124),Z2246,Z2246⟩,⟨(R (R Z3179 u46 46) u64 64),Z6784,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z890,(R (R Z4658 u56 56) u120 120),Z7426,Z890⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2485,Z6178,Z2485,Z2485⟩,⟨Z3469,Z6912,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R Z6920 u77 77),(R u1 Z6 1)⟩,⟨Z908,(R (R Z4678 u56 56) u120 120),(R Z7431 u47 47),Z908⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5463 u91 91) u103 103),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2490 128),Z6198,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3708,(R Z7059 u77 77),(R u1 Z180 1)⟩,⟨Z1093,(R Z5010 u103 103),Z7570,Z1093⟩,⟨(R u68 Z1860 68),Z5576,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2716 u124 124),Z6414,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z436 u77 77),Z3881,(R Z7164 u47 47),(R Z436 u77 77)⟩,⟨Z1291,Z5165,Z7743,Z1291⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5758 u106 106) u124 124),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2932 121),(R Z6657 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4346 u91 91),(R (R Z7316 u46 46) u77 77),(R (R u14 Z677 14) u46 46)⟩,⟨Z1473,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1473,Z1473⟩,⟨Z2256,(R (R (R Z5870 u56 56) u120 120) u124 124),Z2256,Z2256⟩,⟨(R u128 Z3196 128),(R Z6790 u47 47),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z6952,(R u65 Z28 65)⟩,⟨Z956,(R (R Z4715 u56 56) u120 120),Z7451,Z956⟩,⟨Z1718,(R Z5492 u91 91),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6254 u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z277,Z3735,(R Z7078 u46 46),Z277⟩,⟨Z1126,(R (R Z5038 u56 56) u120 120),(R Z7619 u46 46),Z1126⟩,⟨(R u117 Z1914 117),(R (R Z5669 u106 106) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),Z6474,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z518,Z4126,Z7191,Z518⟩,⟨Z1322,(R Z5191 u124 124),(R Z7783 u46 46),Z1322⟩,⟨Z2138,(R (R Z5792 u56 56) u120 120),Z2138,Z2138⟩,⟨(R u57 Z2948 57),Z6716,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z737,(R (R Z4405 u56 56) u120 120),(R Z7347 u77 77),Z737⟩,⟨(R u14 Z1520 14),Z5339,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6006,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6824,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3593,Z6985,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z4922 u91 91),(R Z7479 u46 46),(R u4 Z990 4)⟩,⟨Z1765,(R (R Z5528 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2610,Z6304,Z2610,Z2610⟩⟩,⟨⟨(R Z332 u103 103),Z3787,Z7108,(R Z332 u103 103)⟩,⟨Z1165,(R Z5058 u91 91),(R Z7657 u47 47),Z1165⟩,⟨Z1963,(R (R (R Z5714 u103 103) u106 106) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2762 53),Z6534,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4199,(R Z7235 u47 47),(R u4 Z560 4)⟩,⟨Z1343,(R Z5220 u91 91),(R Z7834 u47 47),Z1343⟩,⟨Z2213,(R (R Z5819 u56 56) u120 120),Z2213,Z2213⟩,⟨(R u57 Z3002 57),Z6742,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z762 14),(R (R (R Z4538 u56 56) u103 103) u120 120),(R Z7383 u77 77),(R u14 Z762 14)⟩,⟨Z1566,(R Z5381 u106 106),Z1566,Z1566⟩,⟨(R Z2398 u78 78),Z6078,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3357,Z6846,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3645,(R Z7019 u47 47),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),(R Z4959 u91 91),Z7516,(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),(R Z5549 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6342,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z367 68),Z3854,Z7130,(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),(R Z5100 u91 91),Z7699,(R u96 Z1210 96)⟩,⟨(R Z2001 u47 47),(R (R (R Z5734 u56 56) u103 103) u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2845 117),(R Z6585 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z602 14),Z4290,(R Z7280 u47 47),(R u14 Z602 14)⟩,⟨Z1404,(R Z5275 u106 106),Z1404,Z1404⟩,⟨Z2234,(R (R (R Z5847 u56 56) u120 120) u124 124),Z2234,Z2234⟩,⟨Z3076,(R Z6769 u77 77),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4606 u56 56) u120 120),Z7411,(R u65 Z849 65)⟩,⟨Z1594,(R (R Z5413 u56 56) u120 120),Z1594,Z1594⟩,⟨(R Z2451 u103 103),Z6138,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3427,Z6894,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z6926 u77 77),(R u1 Z13 1)⟩,⟨Z915,Z4691,Z7438,Z915⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R (R Z5469 u56 56) u91 91) u106 106) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2494 128),Z6213,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3718,(R (R Z7065 u47 47) u77 77),(R u65 Z208 65)⟩,⟨Z1108,(R (R (R Z5017 u56 56) u106 106) u120 120),Z7578,Z1108⟩,⟨Z1865,(R (R Z5582 u56 56) u120 120),Z1865,Z1865⟩,⟨(R u53 Z2722 53),(R Z6434 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3885,(R Z7173 u77 77),(R u14 Z459 14)⟩,⟨Z1302,Z5171,Z7754,Z1302⟩,⟨Z2083,(R (R Z5765 u106 106) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R Z6673 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z708,(R (R (R Z4356 u56 56) u91 91) u120 120),(R Z7323 u77 77),Z708⟩,⟨(R Z1498 u77 77),Z5312,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2266,Z5962,Z2266,Z2266⟩,⟨(R u128 Z3200 128),Z6798,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z6963,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R (R Z4720 u56 56) u120 120),(R Z7458 u47 47),(R Z968 u91 91)⟩,⟨Z1735,(R Z5498 u91 91),Z1735,Z1735⟩,⟨Z2576,(R Z6270 u77 77),Z2576,Z2576⟩⟩,⟨⟨Z290,Z3741,Z7084,Z290⟩,⟨Z1134,(R (R Z5043 u56 56) u120 120),(R Z7639 u46 46),Z1134⟩,⟨Z1937,(R (R Z5689 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6486,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z532,(R Z4150 u106 106),Z7197,Z532⟩,⟨Z1328,Z5201,(R Z7788 u47 47),Z1328⟩,⟨Z2152,(R (R Z5798 u56 56) u120 120),Z2152,Z2152⟩,⟨(R u57 Z2952 57),Z6722,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z741,(R Z4410 u124 124),(R Z7353 u77 77),Z741⟩,⟨(R u96 Z1530 96),(R Z5364 u103 103),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2323,(R Z6018 u47 47),Z2323,Z2323⟩,⟨Z3317,Z6830,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3599,Z6996,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4929,(R Z7484 u46 46),(R u68 Z1006 68)⟩,⟨Z1788,(R Z5535 u103 103),Z1788,Z1788⟩,⟨Z2634,Z6314,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z339 4),Z3799,(R Z7114 u46 46),(R u4 Z339 4)⟩,⟨Z1174,(R Z5073 u91 91),(R Z7674 u46 46),Z1174⟩,⟨Z1968,(R Z5718 u103 103),Z1968,Z1968⟩,⟨(R u117 Z2786 117),Z6546,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4240 u56 56) u120 120),Z7248,(R u4 Z566 4)⟩,⟨Z1349,(R Z5232 u124 124),(R (R Z7843 u46 46) u47 47),Z1349⟩,⟨Z2219,(R (R Z5824 u56 56) u120 120),Z2219,Z2219⟩,⟨(R u57 Z3012 57),Z6746,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4561 u106 106),(R (R Z7389 u47 47) u77 77),(R Z783 u32 32)⟩,⟨Z1570,(R (R Z5393 u56 56) u120 120),Z1570,Z1570⟩,⟨Z2430,(R Z6090 u47 47),Z2430,Z2430⟩,⟨Z3382,(R Z6859 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3674,(R Z7028 u47 47),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R Z4965 u91 91),Z7523,(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),Z5557,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2669,Z6358,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z377 68),Z3861,(R Z7134 u47 47),(R u68 Z377 68)⟩,⟨Z1235,(R (R Z5111 u56 56) u120 120),(R Z7719 u46 46),Z1235⟩,⟨Z2032,(R Z5742 u103 103),Z2032,Z2032⟩,⟨(R u57 Z2916 57),Z6594,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z619,(R (R Z4300 u56 56) u120 120),(R Z7294 u77 77),Z619⟩,⟨Z1418,(R Z5282 u124 124),Z1418,Z1418⟩,⟨Z2238,(R (R Z5853 u56 56) u120 120),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6775 u46 46) u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z864,Z4626,Z7415,Z864⟩,⟨(R u96 Z1633 96),(R (R Z5420 u91 91) u103 103),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6150,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3446,Z6902,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,Z6934,(R u1 Z17 1)⟩,⟨Z926,(R (R Z4696 u56 56) u120 120),Z7442,Z926⟩,⟨(R u1 Z1663 1),(R Z5476 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R Z6224 u47 47),Z2498,Z2498⟩⟩,⟨⟨Z228,Z3724,Z7070,Z228⟩,⟨Z1116,Z5021,Z7588,Z1116⟩,⟨(R u53 Z1879 53),(R Z5654 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z6454,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4063 u91 91),(R Z7178 u77 77),(R Z490 u106 106)⟩,⟨Z1310,(R (R Z5179 u56 56) u120 120),(R Z7759 u46 46),Z1310⟩,⟨(R u57 Z2093 57),(R (R (R Z5775 u56 56) u106 106) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2940 121),(R Z6679 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z716,(R Z4363 u91 91),(R Z7333 u77 77),Z716⟩,⟨(R u14 Z1506 14),(R Z5319 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5978,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3233 u64 64),(R Z6803 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3581,(R Z6968 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4906 u91 91),(R Z7465 u47 47),(R u4 Z976 4)⟩,⟨Z1741,(R (R (R (R Z5503 u56 56) u91 91) u120 120) u124 124),Z1741,Z1741⟩,⟨Z2598,(R (R Z6278 u46 46) u77 77),Z2598,Z2598⟩⟩,⟨⟨Z303,Z3760,Z7089,Z303⟩,⟨Z1146,(R (R Z5047 u56 56) u120 120),Z7644,Z1146⟩,⟨(R Z1950 u46 46),Z5697,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2750 117),Z6502,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4174 u56 56) u120 120),Z7217,(R Z544 u91 91)⟩,⟨Z1334,(R Z5208 u91 91),Z7803,Z1334⟩,⟨Z2160,(R (R Z5803 u56 56) u120 120),Z2160,Z2160⟩,⟨(R u57 Z2956 57),Z6733,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z751,(R (R Z4497 u56 56) u120 120),(R (R Z7359 u47 47) u77 77),Z751⟩,⟨(R u96 Z1537 96),(R Z5372 u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2346 u77 77),Z6042,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3331,(R Z6836 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3632,Z7003,(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),Z4935,Z7506,(R u68 Z1013 68)⟩,⟨Z1799,(R Z5540 u103 103),Z1799,Z1799⟩,⟨Z2646,Z6326,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z346 4),Z3806,Z7120,(R u4 Z346 4)⟩,⟨Z1178,Z5081,(R (R Z7682 u46 46) u47 47),Z1178⟩,⟨Z1972,(R (R Z5722 u103 103) u124 124),Z1972,Z1972⟩,⟨Z2806,(R Z6556 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),Z4251,Z7255,(R u68 Z581 68)⟩,⟨Z1363,(R Z5260 u103 103),Z1363,Z1363⟩,⟨Z2223,(R (R Z5828 u56 56) u120 120),Z2223,Z2223⟩,⟨(R u121 Z3036 121),Z6754,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4576 u56 56) u106 106) u120 120),(R (R Z7395 u47 47) u77 77),(R u96 Z804 96)⟩,⟨(R Z1574 u32 32),Z5401,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2437,Z6110,Z2437,Z2437⟩,⟨Z3412,Z6886,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3684,Z7043,(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R (R Z4975 u56 56) u120 120),Z7529,(R u117 Z1065 117)⟩,⟨(R u4 Z1837 4),(R (R Z5562 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2689 u56 56),Z6377,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z3873,(R Z7142 u47 47),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5132,(R (R Z7727 u46 46) u47 47),(R u121 Z1268 121)⟩,⟨Z2052,(R (R (R (R Z5747 u56 56) u103 103) u120 120) u124 124),Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R Z6614 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4310,(R Z7298 u77 77),(R u14 Z655 14)⟩,⟨(R u96 Z1432 96),Z5291,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2242,(R (R (R Z5857 u56 56) u120 120) u124 124),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6781,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z885,(R Z4638 u124 124),Z7423,Z885⟩,⟨(R u96 Z1638 96),(R Z5429 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2481,Z6162,Z2481,Z2481⟩,⟨Z3463,Z6908,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z6940,(R u65 Z22 65)⟩,⟨Z940,(R (R (R Z4711 u56 56) u120 120) u124 124),Z7447,Z940⟩,⟨(R u65 Z1698 65),(R Z5481 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6242 u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z264,Z3729,Z7074,Z264⟩,⟨Z1122,(R Z5026 u124 124),Z7599,Z1122⟩,⟨(R u53 Z1887 53),(R (R (R Z5659 u56 56) u103 103) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2735 53),Z6466,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z512,(R (R Z4108 u56 56) u120 120),(R (R Z7184 u46 46) u77 77),Z512⟩,⟨Z1316,(R (R (R Z5187 u56 56) u120 120) u124 124),(R Z7766 u47 47),Z1316⟩,⟨(R u121 Z2123 121),(R (R (R (R Z5783 u56 56) u106 106) u120 120) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R (R Z6692 u46 46) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4379 u103 103),(R (R Z7339 u46 46) u77 77),(R Z728 u47 47)⟩,⟨(R u14 Z1510 14),(R Z5329 u103 103),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2293 u124 124),Z5990,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 Z3243 128),Z6818,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3586,Z6977,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4917 u56 56) u120 120),Z7474,(R u4 Z984 4)⟩,⟨Z1761,(R (R Z5507 u91 91) u124 124),Z1761,Z1761⟩,⟨Z2602,Z6294,Z2602,Z2602⟩⟩,⟨⟨Z321,Z3778,Z7098,Z321⟩,⟨Z1158,(R (R Z5053 u56 56) u120 120),(R Z7648 u46 46),Z1158⟩,⟨Z1957,(R (R Z5704 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u53 Z2758 53),(R Z6518 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4186,(R Z7224 u47 47),(R u4 Z551 4)⟩,⟨Z1338,(R Z5214 u91 91),(R (R Z7812 u46 46) u47 47),Z1338⟩,⟨Z2198,(R (R Z5812 u56 56) u120 120),Z2198,Z2198⟩,⟨(R (R Z2998 u106 106) u124 124),Z6737,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z755 u77 77),Z4506,(R (R Z7366 u46 46) u77 77),(R Z755 u77 77)⟩,⟨(R Z1551 u78 78),(R Z5377 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2382,Z6058,Z2382,Z2382⟩,⟨Z3351,Z6842,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3639,Z7009,(R u4 Z155 4)⟩,⟨Z1023,Z4950,Z7510,Z1023⟩,⟨Z1815,(R Z5544 u106 106),Z1815,Z1815⟩,⟨Z2658,(R Z6333 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R Z7125 u47 47),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),Z5087,Z7692,(R Z1203 u32 32)⟩,⟨Z1976,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1976,Z1976⟩,⟨(R u53 Z2820 53),Z6574,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4258,(R Z7262 u47 47),(R u68 Z589 68)⟩,⟨Z1396,(R Z5269 u106 106),Z1396,Z1396⟩,⟨Z2228,(R Z5835 u124 124),Z2228,Z2228⟩,⟨Z3072,(R Z6764 u77 77),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z825 1),(R Z4583 u106 106),Z7401,(R u1 Z825 1)⟩,⟨(R u96 Z1587 96),(R (R Z5408 u56 56) u120 120),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2446,Z6124,Z2446,Z2446⟩,⟨Z3420,Z6890,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3691,(R Z7055 u77 77),(R u68 Z173 68)⟩,⟨Z1076,(R Z5004 u103 103),(R Z7542 u46 46),Z1076⟩,⟨(R u68 Z1853 68),Z5570,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2696,Z6394,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z421 65),Z3877,Z7158,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5153 u56 56) u106 106) u120 120),Z7736,(R u121 Z1280 121)⟩,⟨Z2067,(R (R Z5751 u103 103) u124 124),Z2067,Z2067⟩,⟨(R u57 Z2928 57),(R Z6638 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4322 u91 91),(R (R Z7304 u47 47) u77 77),(R u14 Z663 14)⟩,⟨Z1469,Z5302,Z1469,Z1469⟩,⟨Z2248,(R (R Z5864 u56 56) u120 120),Z2248,Z2248⟩,⟨(R Z3180 u64 64),Z6786,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z897,(R (R Z4659 u56 56) u120 120),Z7427,Z897⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5456 u91 91) u103 103),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u128 Z2486 128),Z6182,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3470,(R Z6913 u46 46),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R Z6921 u77 77),(R u1 Z7 1)⟩,⟨Z911,(R (R Z4680 u56 56) u120 120),Z7432,Z911⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5464 u91 91) u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2491,Z6202,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z186 1),Z3710,(R Z7062 u77 77),(R u1 Z186 1)⟩,⟨Z1100,(R Z5011 u103 103),(R Z7574 u46 46),Z1100⟩,⟨(R u68 Z1862 68),(R (R Z5577 u56 56) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6418,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z440,Z3882,Z7165,Z440⟩,⟨Z1294,Z5166,(R Z7744 u46 46),Z1294⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5759 u106 106),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2933 121),(R Z6658 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z705,(R (R (R Z4353 u56 56) u91 91) u120 120),(R Z7320 u77 77),Z705⟩,⟨Z1495,(R (R Z5308 u56 56) u120 120),Z1495,Z1495⟩,⟨Z2259,(R (R Z5871 u56 56) u120 120),Z2259,Z2259⟩,⟨(R u128 Z3197 128),Z6791,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,Z6953,(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R (R Z4716 u56 56) u120 120),Z7455,(R Z964 u91 91)⟩,⟨Z1726,(R Z5493 u91 91),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6258 u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3737,(R Z7079 u47 47),(R Z279 u78 78)⟩,⟨Z1127,Z5040,(R Z7623 u46 46),Z1127⟩,⟨(R u117 Z1917 117),Z5675,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R Z6478 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z519,(R Z4130 u91 91),Z7192,Z519⟩,⟨Z1325,Z5192,(R Z7784 u47 47),Z1325⟩,⟨Z2140,(R Z5793 u124 124),Z2140,Z2140⟩,⟨(R u57 Z2949 57),Z6718,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z738,(R (R Z4406 u56 56) u120 120),(R Z7348 u77 77),Z738⟩,⟨(R Z1522 u32 32),(R (R Z5359 u56 56) u120 120),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6010,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6825 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3594,Z6986,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z4923,(R Z7480 u47 47),(R u68 Z999 68)⟩,⟨Z1776,(R (R Z5532 u103 103) u106 106),Z1776,Z1776⟩,⟨Z2611,Z6306,Z2611,Z2611⟩⟩,⟨⟨(R Z333 u103 103),Z3789,Z7109,(R Z333 u103 103)⟩,⟨Z1166,Z5059,Z7661,Z1166⟩,⟨Z1965,(R (R Z5715 u103 103) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z6538,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4234,Z7238,(R u4 Z561 4)⟩,⟨Z1344,(R Z5224 u103 103),Z7835,Z1344⟩,⟨(R Z2214 u47 47),Z5821,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3003 57),Z6743,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z765,(R (R (R Z4539 u56 56) u103 103) u120 120),(R (R Z7384 u46 46) u77 77),Z765⟩,⟨Z1567,(R (R Z5386 u56 56) u120 120),Z1567,Z1567⟩,⟨(R (R Z2399 u78 78) u106 106),Z6082,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,Z7020,(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4962 u56 56) u91 91) u120 120),(R Z7518 u46 46),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),(R Z5550 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6344,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z371 68),Z3858,Z7131,(R u68 Z371 68)⟩,⟨(R u96 Z1219 96),(R Z5101 u91 91),(R Z7701 u46 46),(R u96 Z1219 96)⟩,⟨(R Z2003 u47 47),(R Z5736 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2847 117),(R Z6586 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4297 u56 56) u120 120),(R Z7283 u46 46),(R u14 Z603 14)⟩,⟨Z1409,(R Z5276 u106 106),Z1409,Z1409⟩,⟨Z2235,(R (R Z5848 u56 56) u120 120),Z2235,Z2235⟩,⟨(R Z3078 u64 64),(R Z6770 u77 77),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4608 u56 56) u120 120),Z7412,(R u65 Z851 65)⟩,⟨Z1595,(R (R Z5414 u56 56) u120 120),Z1595,Z1595⟩,⟨(R Z2452 u103 103),Z6142,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3428,Z6895,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R Z6927 u77 77),(R u1 Z14 1)⟩,⟨Z916,(R (R Z4693 u56 56) u120 120),Z7439,Z916⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2495,Z6214,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z213 65),Z3719,(R Z7066 u77 77),(R u65 Z213 65)⟩,⟨Z1110,(R (R Z5018 u106 106) u124 124),Z7582,Z1110⟩,⟨Z1871,(R (R Z5583 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z6438 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z464,Z3886,(R Z7175 u77 77),Z464⟩,⟨Z1305,(R (R Z5174 u56 56) u120 120),(R Z7755 u46 46),Z1305⟩,⟨(R u57 Z2086 57),(R Z5767 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),(R Z6674 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z710,(R (R Z4358 u91 91) u124 124),(R (R Z7328 u46 46) u77 77),Z710⟩,⟨(R Z1499 u77 77),(R Z5313 u91 91),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2267,(R Z5966 u77 77),Z2267,Z2267⟩,⟨Z3209,Z6800,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,Z6964,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z4722 u124 124),Z7462,(R Z969 u91 91)⟩,⟨Z1736,(R (R (R Z5499 u56 56) u91 91) u120 120),Z1736,Z1736⟩,⟨Z2581,(R Z6273 u77 77),Z2581,Z2581⟩⟩,⟨⟨Z291,Z3756,Z7085,Z291⟩,⟨Z1135,(R Z5044 u124 124),(R Z7640 u47 47),Z1135⟩,⟨(R Z1945 u46 46),Z5691,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2745 117),Z6494,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z540 u91 91),Z4158,(R Z7198 u46 46),(R Z540 u91 91)⟩,⟨Z1329,(R (R Z5204 u56 56) u120 120),(R (R Z7791 u46 46) u47 47),Z1329⟩,⟨(R Z2157 u46 46),Z5800,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2953 57),Z6725,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z748,Z4414,(R Z7356 u77 77),Z748⟩,⟨Z1531,(R (R (R Z5369 u56 56) u103 103) u120 120),Z1531,Z1531⟩,⟨Z2342,Z6022,Z2342,Z2342⟩,⟨Z3319,Z6831,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3611,(R Z6997 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z4930,(R Z7486 u47 47),(R u68 Z1008 68)⟩,⟨Z1789,(R Z5536 u103 103),Z1789,Z1789⟩,⟨Z2635,Z6318,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z340 4),Z3800,(R Z7115 u47 47),(R u4 Z340 4)⟩,⟨Z1175,Z5074,(R Z7675 u47 47),Z1175⟩,⟨Z1969,(R Z5719 u103 103),Z1969,Z1969⟩,⟨(R u117 Z2787 117),Z6549,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4242 u124 124),Z7251,(R u68 Z574 68)⟩,⟨Z1352,Z5233,(R Z7844 u46 46),Z1352⟩,⟨Z2220,(R Z5825 u124 124),Z2220,Z2220⟩,⟨(R u57 Z3013 57),(R Z6748 u77 77),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 Z790 96),(R Z4563 u106 106),(R Z7390 u77 77),(R u96 Z790 96)⟩,⟨Z1571,Z5395,Z1571,Z1571⟩,⟨Z2431,Z6094,Z2431,Z2431⟩,⟨Z3385,(R Z6870 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3675,(R Z7037 u77 77),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R Z4968 u103 103),Z7525,(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),Z5558,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2670,Z6362,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z378 68),Z3863,Z7135,(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),(R Z5112 u124 124),(R Z7720 u47 47),(R u57 Z1239 57)⟩,⟨Z2034,(R (R (R Z5743 u56 56) u103 103) u120 120),Z2034,Z2034⟩,⟨(R u57 Z2917 57),Z6602,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z625,(R Z4302 u124 124),(R Z7295 u77 77),Z625⟩,⟨(R Z1419 u32 32),Z5284,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2239,(R Z5854 u124 124),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6776 u47 47) u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z871,Z4628,Z7418,Z871⟩,⟨(R u96 Z1635 96),(R Z5424 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6154 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3451,Z6904,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z6935,(R u1 Z18 1)⟩,⟨Z928,Z4708,Z7444,Z928⟩,⟨(R u65 Z1689 65),(R (R (R Z5477 u56 56) u91 91) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2499 128),Z6226,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u14 Z248 14),Z3725,Z7071,(R u14 Z248 14)⟩,⟨Z1118,Z5022,Z7591,Z1118⟩,⟨(R u53 Z1881 53),(R Z5656 u103 103),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2729 53),Z6456,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4105 u56 56) u120 120),(R Z7179 u77 77),(R (R Z491 u78 78) u106 106)⟩,⟨Z1311,Z5182,(R Z7760 u47 47),Z1311⟩,⟨(R u57 Z2095 57),(R (R Z5776 u106 106) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),Z6682,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z717,(R Z4366 u91 91),(R Z7334 u77 77),Z717⟩,⟨Z1507,(R Z5322 u91 91),Z1507,Z1507⟩,⟨(R Z2290 u106 106),Z5982,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6809,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3582,Z6972,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z4907,Z7468,(R u4 Z978 4)⟩,⟨Z1744,(R (R (R Z5504 u56 56) u91 91) u120 120),Z1744,Z1744⟩,⟨Z2599,(R (R Z6280 u46 46) u77 77),Z2599,Z2599⟩⟩,⟨⟨Z304,Z3761,(R Z7091 u46 46),Z304⟩,⟨Z1151,(R Z5048 u124 124),Z7645,Z1151⟩,⟨Z1952,(R (R Z5698 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2751 117),Z6506,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4175 u56 56) u120 120),Z7220,(R Z545 u91 91)⟩,⟨Z1335,(R Z5210 u91 91),(R Z7805 u47 47),Z1335⟩,⟨(R Z2161 u46 46),(R Z5804 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2977 121),Z6734,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4498 u56 56) u120 120),(R Z7360 u77 77),(R Z752 u77 77)⟩,⟨(R u96 Z1539 96),(R Z5374 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2347 u77 77),Z6046,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3333,Z6839,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3633,Z7004,(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z4936,Z7507,(R u68 Z1015 68)⟩,⟨Z1805,(R Z5541 u103 103),Z1805,Z1805⟩,⟨Z2647,Z6329,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z347 4),Z3823,Z7122,(R u4 Z347 4)⟩,⟨Z1179,(R (R Z5084 u56 56) u120 120),Z7688,Z1179⟩,⟨Z1973,(R Z5723 u103 103),Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R Z6558 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4252,Z7259,(R u68 Z583 68)⟩,⟨Z1364,(R (R (R Z5264 u56 56) u103 103) u120 120),Z1364,Z1364⟩,⟨Z2224,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2224,Z2224⟩,⟨(R u121 Z3037 121),Z6755,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4578 u106 106) u124 124),Z7398,(R Z806 u78 78)⟩,⟨(R u96 Z1581 96),(R (R Z5404 u56 56) u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2439,Z6114,Z2439,Z2439⟩,⟨Z3413,Z6887,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3686,Z7048,(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),Z4977,Z7533,(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),Z5564,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u56 56),Z6382,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z3874,Z7145,(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5134 u56 56) u120 120),Z7733,(R u121 Z1270 121)⟩,⟨(R Z2053 u56 56),(R (R (R Z5748 u56 56) u103 103) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2922 57),(R Z6618 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4311,(R Z7301 u77 77),(R u14 Z657 14)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5294 u56 56) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2243,(R (R Z5858 u56 56) u120 120),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6782,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z887,Z4648,Z7424,Z887⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2483 128),(R Z6170 u77 77),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3465,Z6910,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z6941,(R u65 Z23 65)⟩,⟨Z941,(R (R (R Z4712 u56 56) u120 120) u124 124),Z7448,Z941⟩,⟨(R u65 Z1700 65),(R (R (R Z5484 u56 56) u91 91) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6246 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z270,Z3730,Z7075,Z270⟩,⟨Z1123,Z5028,(R Z7601 u46 46),Z1123⟩,⟨(R u117 Z1903 117),(R Z5666 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z6469,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z514,Z4113,(R (R Z7185 u47 47) u77 77),Z514⟩,⟨Z1317,(R (R Z5188 u56 56) u120 120),Z7770,Z1317⟩,⟨(R u121 Z2125 121),(R (R (R Z5784 u56 56) u106 106) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),(R Z6694 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4382 u106 106),(R (R Z7340 u47 47) u77 77),(R Z729 u47 47)⟩,⟨(R u14 Z1517 14),Z5332,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5994,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u128 Z3245 128),Z6819,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3587,(R Z6978 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4918 u124 124),(R Z7475 u46 46),(R u4 Z986 4)⟩,⟨(R Z1762 u106 106),(R Z5508 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,Z6296,Z2607,Z2607⟩⟩,⟨⟨Z328,Z3780,Z7101,Z328⟩,⟨Z1160,(R Z5054 u124 124),(R Z7649 u47 47),Z1160⟩,⟨Z1959,(R (R Z5708 u103 103) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2759 53),(R Z6522 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4195 u91 91),Z7228,(R u4 Z554 4)⟩,⟨Z1339,(R Z5215 u91 91),(R Z7823 u46 46),Z1339⟩,⟨Z2204,(R (R Z5813 u56 56) u120 120),Z2204,Z2204⟩,⟨Z2999,Z6738,Z2999,Z2999⟩⟩,⟨⟨Z756,(R Z4520 u103 103),(R (R Z7367 u47 47) u77 77),Z756⟩,⟨Z1553,(R (R (R Z5378 u56 56) u106 106) u120 120),Z1553,Z1553⟩,⟨Z2388,Z6062,Z2388,Z2388⟩,⟨Z3352,Z6843,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R Z7013 u47 47),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),Z4951,Z7512,(R u53 Z1027 53)⟩,⟨(R Z1816 u103 103),(R Z5545 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2659,(R Z6334 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z361 68),Z3837,Z7126,(R u68 Z361 68)⟩,⟨(R Z1205 u56 56),(R Z5088 u91 91),(R Z7693 u46 46),(R Z1205 u56 56)⟩,⟨Z1984,(R (R Z5729 u103 103) u124 124),Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z6578,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4269 u103 103),Z7265,(R u68 Z590 68)⟩,⟨Z1397,(R Z5270 u106 106),Z1397,Z1397⟩,⟨Z2230,(R (R Z5839 u56 56) u120 120),Z2230,Z2230⟩,⟨(R Z3073 u64 64),(R Z6766 u77 77),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4586 u106 106),Z7405,(R u65 Z840 65)⟩,⟨(R u96 Z1588 96),Z5410,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2448 u103 103),Z6126,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3422,Z6891,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3692,(R Z7056 u77 77),(R u68 Z174 68)⟩,⟨Z1087,(R Z5006 u103 103),(R Z7557 u46 46),Z1087⟩,⟨(R u68 Z1854 68),Z5571,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6402,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3878,(R Z7159 u46 46),(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),(R Z5155 u106 106),(R Z7737 u46 46),(R Z1282 u91 91)⟩,⟨Z2071,(R Z5755 u106 106),Z2071,Z2071⟩,⟨(R u57 Z2929 57),(R Z6642 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4329 u91 91) u106 106),(R Z7305 u77 77),(R u14 Z664 14)⟩,⟨Z1470,(R (R Z5303 u56 56) u120 120),Z1470,Z1470⟩,⟨Z2250,(R (R Z5865 u56 56) u120 120),Z2250,Z2250⟩,⟨(R (R Z3181 u46 46) u64 64),Z6787,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z899,(R (R Z4660 u56 56) u120 120),Z7428,Z899⟩,⟨(R u96 Z1644 96),(R (R (R (R Z5460 u56 56) u91 91) u103 103) u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2487,Z6186,Z2487,Z2487⟩,⟨Z3471,(R Z6914 u47 47),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36767 ok36767)
