import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s25916 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 136353804124246) (lf 155659) (lf 155659)) (node (lf 103915728511141) (lf 6051252713483388846100) (lf 103915728511141) (lf 103915728511141)) (lf 14564368595) (lf 208915598884980)) (node (node (lf 11879587985) (lf 1022405086409916438) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 1153012774138593302) (lf 33538661720085) (lf 33538661720085)) (lf 14967070875) (lf 3195163)) (node (node (lf 1269909) (lf 1022439173955239998) (lf 1269909) (lf 1269909)) (node (lf 1135011022429913260) (lf 8191147090228696973344) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1117020816129196200) (lf 3391835)) (node (node (lf 94569275629730) (lf 7231952416195958210572) (lf 94569275629730) (lf 94569275629730)) (node (lf 15638012103) (lf 7231970450385677025328) (lf 15638012103) (lf 15638012103)) (lf 1024117) (lf 117659287601196))) (node (node (node (lf 1384593) (lf 126457662455886) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 6494001592850987663380) (lf 26941189316623) (lf 26941189316623)) (lf 52232775720983) (lf 140204310257855)) (node (node (lf 14161240211) (lf 1022413883174158368) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 1153049058022850582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1576329145188270158) (lf 3457327)) (node (node (lf 14966595739) (lf 7010402336126691033100) (lf 14966595739) (lf 14966595739)) (node (lf 13624729795) (lf 8560172043696106668064) (lf 13624729795) (lf 13624729795)) (lf 1663147) (lf 3457387)) (node (node (lf 126455515504802) (lf 5682263785514463297550) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698504331) (lf 1153043562209460272) (lf 14698504331) (lf 14698504331)) (lf 8523800679) (lf 139649654702126))) (node (node (node (lf 11476885643) (lf 1022405085738827788) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1153022669609173012) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 135804116066455) (lf 3260675)) (node (node (lf 14429642899) (lf 1022439172210409508) (lf 14429642899) (lf 14429642899)) (node (lf 101716906541208) (lf 8560117997202043240474) (lf 101716906541208) (lf 101716906541208)) (lf 195720855224388) (lf 3244349)) (node (node (lf 14966841487) (lf 5682272791614206427148) (lf 14966841487) (lf 14966841487)) (node (lf 47834058006599) (lf 7231952429390097743908) (lf 47834058006599) (lf 47834058006599)) (lf 16040911055) (lf 3473785)) (node (node (lf 11879653541) (lf 7305631307199385174030) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 1153049060572987452) (lf 52232104501263) (lf 52232104501263)) (lf 13872496543863466164280) (lf 117659824472116))) (node (node (node (lf 148439304364042) (lf 140752723230734) (lf 148439304364042) (lf 148439304364042)) (node (lf 97318457376912) (lf 1153049057888632852) (lf 97318457376912) (lf 97318457376912)) (lf 119311441764505) (lf 3211535)) (node (node (lf 1269907) (lf 1044959919931719728) (lf 1269907) (lf 1269907)) (node (lf 33539064504365) (lf 7231862355198526914592) (lf 33539064504365) (lf 33539064504365)) (lf 9076843046387410583718) (lf 3490125)) (node (node (lf 10699336765825203077155) (lf 7231844329804901122060) (lf 10699336765825203077155) (lf 10699336765825203077155)) (node (lf 1035945575462789314) (lf 6936804525309719674918) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2007219) (lf 95669054717996)) (node (node (lf 12550791339) (lf 1153022669206519822) (lf 12550791339) (lf 12550791339)) (lf 1728595) (lf 136904835801273) (lf 119859250413626)))) (node (node (node (node (lf 548883) (lf 1884262) (lf 548883) (lf 548883)) (node (lf 130304812916909) (lf 6936696429023057936404) (lf 130304812916909) (lf 130304812916909)) (lf 14295916693) (lf 141304224719037)) (node (node (lf 1812111379) (lf 1022405086678351898) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 1153018271696814102) (lf 101716973740181) (lf 101716973740181)) (lf 1794261) (lf 3211553)) (node (node (lf 1319061) (lf 140752723673156) (lf 1319061) (lf 1319061)) (node (lf 8523341871) (lf 7231952427191074488352) (lf 8523341871) (lf 8523341871)) (lf 1630370142699995178) (lf 3318163)) (node (node (lf 2751782947) (lf 7231970430594467725324) (lf 2751782947) (lf 2751782947)) (node (lf 1044953874296258756) (lf 8560136023695180660784) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 958517) (lf 98967723868206))) (node (node (node (lf 1646761) (lf 9150621005030519259220) (lf 1646761) (lf 1646761)) (node (lf 97318524510375) (lf 1153012774004375572) (lf 97318524510375) (lf 97318524510375)) (lf 103367511432038939215151126) (lf 9445881521099733975230)) (node (node (lf 151738241949714) (lf 1130507970812559392) (lf 151738241949714) (lf 151738241949714)) (node (lf 3825524759) (lf 8191075029336124031002) (lf 3825524759) (lf 3825524759)) (lf 140202699612367) (lf 3375413)) (node (node (lf 12819112079) (lf 5903624713299868942348) (lf 12819112079) (lf 12819112079)) (node (lf 1613893) (lf 8560262115688654241824) (lf 1613893) (lf 1613893)) (lf 15906480301) (lf 3457393)) (node (node (lf 3825541159) (lf 7231790287708884205582) (lf 3825541159) (lf 3825541159)) (node (lf 5167947789) (lf 1153024871048380472) (lf 5167947789) (lf 5167947789)) (lf 974951) (lf 112162266251316))) (node (node (node (lf 147337511018506) (lf 1022425976460066828) (lf 147337511018506) (lf 147337511018506)) (node (lf 8781505959783715618958) (lf 8560145015501272629268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9076770979996205891734) (lf 3178761)) (node (node (lf 12416393367) (lf 1022418281623388198) (lf 12416393367) (lf 12416393367)) (node (lf 136351858360472) (lf 1153025968546758682) (lf 136351858360472) (lf 136351858360472)) (lf 57731273252903) (lf 3244351)) (node (node (lf 999903581619568782) (lf 7305586270103599759372) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 12027736550504451858498) (lf 7231979450987862016036) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16040714415) (lf 3391869)) (node (node (lf 15637815465) (lf 6789140487533087719438) (lf 15637815465) (lf 15637815465)) (node (lf 122609439662223) (lf 8560289153779092930622) (lf 122609439662223) (lf 122609439662223)) (lf 136905775456473) (lf 139650057355316))) (node (node (node (lf 13892722831) (lf 1022407285298987028) (lf 13892722831) (lf 13892722831)) (node (lf 3959857203) (lf 8559982887014198624278) (lf 3959857203) (lf 3959857203)) (lf 136903762026649) (lf 3178773)) (node (node (lf 12550627475) (lf 1022420481854636088) (lf 12550627475) (lf 12550627475)) (node (lf 1423171021246464044) (lf 6494001599448057430048) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 8121032807) (lf 3342673)) (node (node (lf 11476983971) (lf 7969732107153134878732) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 8191210143922015158310) (lf 4899528773) (lf 4899528773)) (lf 2023603) (lf 102266124582956)) (node (node (lf 6862972516324592599178) (lf 7969885230639977381902) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14430150867) (lf 9187586568371679461560) (lf 116561923440716)))) (node (node (node (node (lf 1597579) (lf 138553901154406) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 8191075026037589147668) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 134704738771141) (lf 14093884496544902529118)) (node (node (lf 10134659219) (lf 1022424877887946778) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1153022669743390742) (lf 101716973625493) (lf 101716973625493)) (lf 2072789) (lf 3326241)) (node (node (lf 12684796045) (lf 140752723837016) (lf 12684796045) (lf 12684796045)) (node (lf 17114325179) (lf 8560136014899087638560) (lf 17114325179) (lf 17114325179)) (lf 1941707) (lf 3424613)) (node (node (lf 96218610196643) (lf 1153025967607234572) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893214411) (lf 7969876242132420296752) (lf 13893214411) (lf 13893214411)) (lf 16712114357) (lf 117659421818926))) (node (node (node (lf 1812045835) (lf 138553095848026) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 7231916391796985692180) (lf 131403519221927) (lf 131403519221927)) (lf 122610110881991) (lf 141304291885304)) (node (node (lf 14295408787) (lf 1044959918857977888) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 1153011674895384602) (lf 1515577) (lf 1515577)) (lf 14967038159) (lf 3227961)) (node (node (lf 12819062935) (lf 6936642381429482881036) (lf 12819062935) (lf 12819062935)) (node (lf 11953868503918762827842) (lf 6936723459416915230756) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 909391) (lf 3424627)) (node (node (lf 7046766629) (lf 6493929531958414721038) (lf 7046766629) (lf 7046766629)) (node (lf 15906480325) (lf 1153043562746331192) (lf 15906480325) (lf 15906480325)) (lf 16712130775) (lf 1474612))) (node (node (node (lf 9731940491) (lf 140754333827084) (lf 9731940491) (lf 9731940491)) (node (lf 3288719401) (lf 1153029266679037972) (lf 3288719401) (lf 3288719401)) (lf 48934106603593) (lf 3326217)) (node (node (lf 14563877013) (lf 1044959919260631078) (lf 14563877013) (lf 14563877013)) (node (lf 33539064422427) (lf 8560262112390119358490) (lf 33539064422427) (lf 33539064422427)) (lf 131407277777063) (lf 3260741)) (node (node (lf 2359329) (lf 7231817308207136849932) (lf 2359329) (lf 2359329)) (node (lf 127007486189767) (lf 1153040262869221412) (lf 127007486189767) (lf 127007486189767)) (lf 974965) (lf 3506557)) (node (node (lf 3154485291) (lf 8560036925811680657422) (lf 3154485291) (lf 3154485291)) (node (lf 1071970524325265550) (lf 8560262135479863541828) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141303956283609) (lf 126456320278586))) (node (node (node (lf 113811198697611) (lf 1022420479438716948) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170899) (lf 7231844335302459260950) (lf 12148170899) (lf 12148170899)) (lf 9150562459341049888920) (lf 3293461)) (node (node (lf 12550627475) (lf 140752723574840) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 8560036935707285307424) (lf 12685107381) (lf 12685107381)) (lf 860201) (lf 3424599)) (node (node (lf 1351717) (lf 6494001588452941152268) (lf 1351717) (lf 1351717)) (node (lf 598085) (lf 1153040263003439142) (lf 598085) (lf 598085)) (lf 1859795) (lf 117659287601196)) (node (node (lf 33538393350157) (lf 1153049057485979662) (lf 33538393350157) (lf 33538393350157)) (lf 14430134467) (lf 1040507) (lf 116562057658446)))) (node (node (node (node (lf 106663500726410) (lf 139651667968076) (lf 106663500726410) (lf 106663500726410)) (node (lf 8707709974640019669132) (lf 6789140490831622602772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9002984002601856041108) (lf 141304358953151)) (node (node (lf 10403111059) (lf 140752723329050) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 8560172038198548529174) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 52232909938767) (lf 3309861)) (node (node (lf 846764701211852940) (lf 5460875833932270125068) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4765294659) (lf 7969849211738563002400) (lf 4765294659) (lf 4765294659)) (lf 1958091) (lf 3408231)) (node (node (lf 95668787273890) (lf 8560262104693537964044) (lf 95668787273890) (lf 95668787273890)) (node (lf 13893198019) (lf 1153030368069730352) (lf 13893198019) (lf 13893198019)) (lf 8523817079) (lf 112161863598126))) (node (node (node (lf 13624254603) (lf 124805308178464) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 6936804515414115024916) (lf 96218744414351) (lf 96218744414351)) (lf 119311441649815) (lf 17249059064)) (node (node (lf 954862087250813074) (lf 1022418281489170468) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279119913) (lf 7231916395095520575514) (lf 66524279119913) (lf 66524279119913)) (lf 1892579) (lf 3440955)) (node (node (lf 14966841499) (lf 7969660049559096819724) (lf 14966841499) (lf 14966841499)) (node (lf 116561655931074) (lf 7010555471708161441828) (lf 116561655931074) (lf 116561655931074)) (lf 8523735119) (lf 3375481)) (node (node (lf 11342766245) (lf 7305604285601620901902) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1153030368875036732) (lf 1695823) (lf 1695823)) (lf 1144050661371723990) (lf 8486421107193269551156))) (node (node (node (lf 13758734477) (lf 1022421578547707918) (lf 13758734477) (lf 13758734477)) (node (lf 97318524526737) (lf 8560262109091584475156) (lf 97318524526737) (lf 97318524526737)) (lf 1549304248486510664) (lf 3260685)) (node (node (lf 7969822190145161576596) (lf 1022420481317765168) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150619963546) (lf 6493992592248802672672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 131407143297191) (lf 3227975)) (node (node (lf 1319065) (lf 6051252709085342334988) (lf 1319065) (lf 1319065)) (node (lf 127008023044291) (lf 6936768496512700645414) (lf 127008023044291) (lf 127008023044291)) (lf 2023669) (lf 3441023)) (node (node (lf 11611234467) (lf 7969786151448175050766) (lf 11611234467) (lf 11611234467)) (node (lf 647245) (lf 1153049061244076102) (lf 647245) (lf 647245)) (lf 136905641107641) (lf 8043708259921224646714))) (node (node (node (lf 10805715087) (lf 1022435872601735188) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 6936714444521079078934) (lf 1482805) (lf 1482805)) (lf 12765696389844703002698) (lf 3227927)) (node (node (lf 10805797013) (lf 1044959920737026108) (lf 10805797013) (lf 10805797013)) (node (lf 16980091067) (lf 7010555469509138186272) (lf 16980091067) (lf 16980091067)) (lf 136904835915945) (lf 3227993)) (node (node (lf 10773132750418941878306) (lf 7305703363693911605260) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 860233) (lf 7231952435987167510576) (lf 860233) (lf 860233)) (lf 8389599349) (lf 139649520484396)) (node (node (lf 103915728511147) (lf 1153003977911222292) (lf 103915728511147) (lf 103915728511147)) (lf 8043744303020015894674) (lf 2089211) (lf 138552290541646))))) (node (node (node (node (node (lf 286731) (lf 138552827412566) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 6125039689778361270292) (lf 97318390243469) (lf 97318390243469)) (lf 119311307530437) (lf 1711436586065756220)) (node (node (lf 792721505079378060) (lf 1022424877619511318) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 93091568025198314593337380) (lf 6789194535126662774806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14698569931) (lf 3244315)) (node (node (lf 1269901) (lf 1022425980218163268) (lf 1269901) (lf 1269901)) (node (lf 1564735) (lf 8560081971703559094304) (lf 1564735) (lf 1564735)) (lf 1117020816129196200) (lf 3440987)) (node (node (lf 98967322140834) (lf 8191183108030599725068) (lf 98967322140834) (lf 98967322140834)) (node (lf 14564270277) (lf 7305757426680649449520) (lf 14564270277) (lf 14564270277)) (lf 8389566549) (lf 119858310889516))) (node (node (node (lf 1646737) (lf 139651802185806) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 6936723450620822208532) (lf 34637904994319) (lf 34637904994319)) (lf 48934106488855) (lf 140203773386943)) (node (node (lf 7748434236364146507923) (lf 1022418281220735008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 6125039693076896153626) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 122610245099727) (lf 3211569)) (node (node (lf 10805764239) (lf 7305550241306580729868) (lf 10805764239) (lf 10805764239)) (node (lf 14161600707) (lf 1153029267484344352) (lf 14161600707) (lf 14161600707)) (lf 9224444023323630321834) (lf 3285391)) (node (node (lf 1384489) (lf 5903624714399380570126) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 1153049059767681072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800663) (lf 102266661453876))) (node (node (node (lf 13624369291) (lf 1022408384273760268) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 7010609506107596963860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798002144061571270) (lf 3416479)) (node (node (lf 117657945956498) (lf 1044959919126413348) (lf 117657945956498) (lf 117657945956498)) (node (lf 136351858458792) (lf 1153022670011826202) (lf 136351858458792) (lf 136351858458792)) (lf 195720855224356) (lf 3277117)) (node (node (lf 855771900466610318) (lf 5903633720499123699724) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 56630687948871) (lf 8560118002699601379364) (lf 56630687948871) (lf 56630687948871)) (lf 16040911023) (lf 3187075)) (node (node (lf 12416524453) (lf 8560009904213916385294) (lf 12416524453) (lf 12416524453)) (node (lf 122609439695047) (lf 1153030369009254462) (lf 122609439695047) (lf 122609439695047)) (lf 13872496543863466033208) (lf 119858847760436))) (node (node (node (lf 148439304617999) (lf 140754333843470) (lf 148439304617999) (lf 148439304617999)) (node (lf 97318323159184) (lf 5903651740395191353366) (lf 97318323159184) (lf 97318323159184)) (lf 136903762043081) (lf 3244303)) (node (node (lf 1269899) (lf 140752723509296) (lf 1269899) (lf 1269899)) (node (lf 68723570860085) (lf 8191093047033168429088) (lf 68723570860085) (lf 68723570860085)) (lf 9076870067985174806694) (lf 3211601)) (node (node (lf 11208532131) (lf 8560009903114404757516) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865450695) (lf 8560118003799113007142) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 2056439) (lf 98967589650476)) (node (node (lf 11745452171) (lf 1153024868229808142) (lf 11745452171) (lf 11745452171)) (lf 5839167571) (lf 9445854497302812360920) (lf 9298140900131284402234)))) (node (node (node (node (lf 1161964990027153418) (lf 2031736) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 130304007577741) (lf 7010483405318030360596) (lf 130304007577741) (lf 130304007577741)) (lf 14564368581) (lf 17249050813)) (node (node (lf 3422724115) (lf 1022407285701640218) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 6936804516513626652694) (lf 103915996995749) (lf 103915996995749)) (lf 1794253) (lf 3244321)) (node (node (lf 12684894349) (lf 1022439174492110918) (lf 12684894349) (lf 12684894349)) (node (lf 1432213954964701230) (lf 8191183119025716002848) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 1958125) (lf 3342687)) (node (node (lf 3154452519) (lf 8560136003903971360780) (lf 3154452519) (lf 3154452519)) (node (lf 1663051) (lf 1153024870511509552) (lf 1663051) (lf 1663051)) (lf 7852433461) (lf 102266258800686))) (node (node (node (lf 109962438312080) (lf 119861129461846) (lf 109962438312080) (lf 109962438312080)) (node (lf 97318524510351) (lf 6789194534027151147028) (lf 97318524510351) (lf 97318524510351)) (lf 122610110882003) (lf 9445881521099197104318)) (node (node (lf 1243039680132456466) (lf 1022424878290599968) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 4228276247) (lf 8560009910810986151962) (lf 4228276247) (lf 4228276247)) (lf 14967070927) (lf 3473717)) (node (node (lf 14966595727) (lf 6051198665889813790732) (lf 14966595727) (lf 14966595727)) (node (lf 46734412128323) (lf 8560289137286418513952) (lf 46734412128323) (lf 46734412128323)) (lf 138554371571884) (lf 3482023)) (node (node (lf 7046766631) (lf 7969660050658608447502) (lf 7046766631) (lf 7046766631)) (node (lf 1495237412451287052) (lf 8560145035292481929272) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974935) (lf 113261777895476))) (node (node (node (lf 147339658502154) (lf 1022439170599796748) (lf 147339658502154) (lf 147339658502154)) (node (lf 8781505959233624260750) (lf 1153025968144105492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076798002144061472918) (lf 3211529)) (node (node (lf 14563877015) (lf 1022420480646676518) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 1153029267081691162) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 13208400242012188368966) (lf 3309887)) (node (node (lf 999903581619536014) (lf 8559964867118130970636) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 12027736550504854519879) (lf 8560145024297365651492) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 909417) (lf 3416479)) (node (node (lf 15637881001) (lf 7969732108252646506510) (lf 15637881001) (lf 15637881001)) (node (lf 131405532684431) (lf 1153043563148984382) (lf 131405532684431) (lf 131405532684431)) (lf 136905775456441) (lf 112162668904506))) (node (node (node (lf 113811198713999) (lf 1022408384810631188) (lf 113811198713999) (lf 113811198713999)) (node (lf 483379) (lf 1153006177068728342) (lf 483379) (lf 483379)) (lf 1117012018962530504) (lf 3195157)) (node (node (lf 14698111123) (lf 1022424879901212728) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656064114740) (lf 6789149504627947126816) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 8121032807) (lf 3424597)) (node (node (lf 12013854883) (lf 8191093036038052151308) (lf 12013854883) (lf 12013854883)) (node (lf 598087) (lf 8560145025396877279270) (lf 598087) (lf 598087)) (lf 2056419) (lf 7600896322462261133356)) (node (node (lf 1417261) (lf 1153030365788028942) (lf 1417261) (lf 1417261)) (lf 14295916739) (lf 9445854497302006923448) (lf 1671244)))) (node (node (node (node (lf 1335443) (lf 138555109113976) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 8560009907512451268628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311307415701) (lf 14093884496544902529086)) (node (node (lf 10403094675) (lf 1022425977399590938) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 8560136009401529499670) (lf 134702591025317) (lf 134702591025317)) (lf 2072781) (lf 3506467)) (node (node (lf 1220749) (lf 1044959923018727518) (lf 1220749) (lf 1220749)) (node (lf 17114325167) (lf 1153024869437767712) (lf 17114325167) (lf 17114325167)) (lf 1941675) (lf 3457381)) (node (node (lf 127004935774371) (lf 1153029266142167052) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980291) (lf 8560172052492199690288) (lf 13758980291) (lf 13758980291)) (lf 16980549813) (lf 1425454))) (node (node (node (lf 1812062219) (lf 139652607492186) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 7969786154746709934100) (lf 105015240155279) (lf 105015240155279)) (lf 135804653084887) (lf 141304291885304)) (node (node (lf 117110136283283) (lf 140754333990944) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639465) (lf 8560036932408750424090) (lf 3825639465) (lf 3825639465)) (lf 17114587351) (lf 3277113)) (node (node (lf 14966546583) (lf 7010429357724455305228) (lf 14966546583) (lf 14966546583)) (node (lf 117111478853827) (lf 7969741127546529169444) (lf 117111478853827) (lf 117111478853827)) (lf 909359) (lf 3473779)) (node (node (lf 3825606697) (lf 7231799294908138962958) (lf 3825606697) (lf 3825606697)) (node (lf 13758931085) (lf 1153049060304551992) (lf 13758931085) (lf 13758931085)) (lf 17114783975) (lf 126455917625396))) (node (node (node (lf 11610988683) (lf 1022401787338113038) (lf 11610988683) (lf 11610988683)) (node (lf 3288703017) (lf 7969885233938512265236) (lf 3288703017) (lf 3288703017)) (lf 66526426882133) (lf 3178765)) (node (node (lf 12416458905) (lf 140752723427366) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 1153043560733065242) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 135805324288199) (lf 3342661)) (node (node (lf 2359329) (lf 8191048000041778364428) (lf 2359329) (lf 2359329)) (node (lf 127008023060679) (lf 1153043561404153892) (lf 127008023060679) (lf 127008023060679)) (lf 958547) (lf 3359103)) (node (node (lf 3959791659) (lf 6936768483318561112078) (lf 3959791659) (lf 3959791659)) (node (lf 1071978770998050958) (lf 1153043563551637572) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 141303956283577) (lf 136351925076026))) (node (node (node (lf 13892968591) (lf 1022421578950361108) (lf 13892968591) (lf 13892968591)) (node (lf 12550824099) (lf 8560009908611962896406) (lf 12550824099) (lf 12550824099)) (lf 1117012018962432152) (lf 3326229)) (node (node (lf 14698111123) (lf 1022424880169648188) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021045) (lf 1153012774809681952) (lf 139100906021045) (lf 139100906021045)) (lf 8121032777) (lf 3490135)) (node (node (lf 24741763391523) (lf 6789194529629104635916) (lf 24741763391523) (lf 24741763391523)) (node (lf 5973286981) (lf 1153049059096592422) (lf 5973286981) (lf 5973286981)) (lf 1859763) (lf 1409068)) (node (node (lf 33538124849165) (lf 5903633724897170210836) (lf 33538124849165) (lf 33538124849165)) (lf 14430134419) (lf 1007707) (lf 117661569302606)))) (node (node (node (node (lf 598057) (lf 9150621000632472748108) (lf 598057) (lf 598057)) (node (lf 8707709976289488437388) (lf 7969732111551181389844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1761367) (lf 141304358887647)) (node (node (lf 12013723795) (lf 140754333941786) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1153029266813255702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825364451415) (lf 3457325)) (node (node (lf 10805797015) (lf 5682236762817187397644) (lf 10805797015) (lf 10805797015)) (node (lf 13356277955) (lf 8560145022098342395936) (lf 13356277955) (lf 13356277955)) (lf 1958059) (lf 3424615)) (node (node (lf 1035923583082487970) (lf 1153040261258608652) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14698537163) (lf 8191327243009885143088) (lf 14698537163) (lf 14698537163)) (lf 8121147495) (lf 113261375242286))) (node (node (node (lf 10403045515) (lf 1022395190134030348) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 7231952420594004721684) (lf 105015105904783) (lf 105015105904783)) (lf 135804250415255) (lf 17249042680)) (node (node (lf 1237015) (lf 1022420480512458788) (lf 1237015) (lf 1237015)) (node (lf 1405189058262892584) (lf 7969786158045244817434) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 1859779) (lf 3473723)) (node (node (lf 12819030159) (lf 8191020978444014092300) (lf 12819030159) (lf 12819030159)) (node (lf 116561924366530) (lf 8560081973902582349860) (lf 116561924366530) (lf 116561924366530)) (lf 8523735087) (lf 3408249)) (node (node (lf 11879653543) (lf 8191048001141289992206) (lf 11879653543) (lf 11879653543)) (node (lf 6375989319) (lf 8560262131081817030716) (lf 6375989319) (lf 6375989319)) (lf 2039929) (lf 113261777895476))) (node (node (node (lf 918828891648401546) (lf 1022425976594284558) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 797232803100295312) (lf 1153040261795479572) (lf 797232803100295312) (lf 797232803100295312)) (lf 1549304248486494280) (lf 3293453)) (node (node (lf 1269787) (lf 1130506872374657072) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 6789140497428692369440) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 135805189808295) (lf 3260743)) (node (node (lf 1319057) (lf 6125039685380314759180) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 7969786164642314584102) (lf 127008023109831) (lf 127008023109831)) (lf 2056437) (lf 3473791)) (node (node (lf 12550774955) (lf 8191147080333092323342) (lf 12550774955) (lf 12550774955)) (node (lf 647241) (lf 1153043564893814872) (lf 647241) (lf 647241)) (lf 141303956185305) (lf 113262180548666))) (node (node (node (lf 11879456911) (lf 1044959918052671508) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 1153011674626949142) (lf 33538930286629) (lf 33538930286629)) (lf 12765696389844703002650) (lf 3277079)) (node (node (lf 10805797005) (lf 140752723607612) (lf 10805797005) (lf 10805797005)) (node (lf 12685058221) (lf 7231916398394055458848) (lf 12685058221) (lf 12685058221)) (lf 136355080093896) (lf 3277145)) (node (node (lf 99517413499043) (lf 7969786150348663422988) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159881) (lf 8560118009296671146032) (lf 7047159881) (lf 7047159881)) (lf 991349) (lf 9298077842039919706156)) (node (node (lf 97318390292621) (lf 6493947549655459119124) (lf 97318390292621) (lf 97318390292621)) (lf 1744981) (lf 2056411) (lf 1736788))))) (node (node (node (node (node (lf 548875) (lf 1785946) (lf 548875) (lf 548875)) (node (lf 130304007577765) (lf 6493974571253223391252) (lf 130304007577765) (lf 130304007577765)) (lf 119311307530389) (lf 1711436586065756220)) (node (node (lf 1204243) (lf 1022439171270885398) (lf 1204243) (lf 1204243)) (node (lf 103916265447603) (lf 6936768487716607623190) (lf 103916265447603) (lf 103916265447603)) (lf 122610245066907) (lf 3277083)) (node (node (lf 1548443) (lf 1022435875822960708) (lf 1548443) (lf 1548443)) (node (lf 4228341807) (lf 1153018272367902752) (lf 4228341807) (lf 4228341807)) (lf 136355079848104) (lf 3473755)) (node (node (lf 98967590576290) (lf 8560117989505461846028) (lf 98967590576290) (lf 98967590576290)) (node (lf 15638012101) (lf 7969840213335401267248) (lf 15638012101) (lf 15638012101)) (lf 8389566517) (lf 126455380754476))) (node (node (node (lf 1384601) (lf 9298194954321929224270) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 7969741118750436147220) (lf 34637770711055) (lf 34637770711055)) (lf 52232641372183) (lf 9445881521099734106334)) (node (node (lf 1220629) (lf 1022420480244023328) (lf 1220629) (lf 1220629)) (node (lf 4228325415) (lf 6493974574551758274586) (lf 4228325415) (lf 4228325415)) (lf 140202699612375) (lf 3244337)) (node (node (lf 12819112087) (lf 1152999579327774732) (lf 12819112087) (lf 12819112087)) (node (lf 14161633475) (lf 8560181050895361425440) (lf 14161633475) (lf 14161633475)) (lf 16980484301) (lf 3408241)) (node (node (lf 2751782949) (lf 6936642382528994508814) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 7010609525898806263864) (lf 1679437) (lf 1679437)) (lf 1040503) (lf 7600896326860307644468))) (node (node (node (lf 7453250302387237781643) (lf 1022420478901846028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 8560136008302017871892) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 8191327264458147414166) (lf 3514795)) (node (node (lf 10268893333) (lf 140752723410980) (lf 10268893333) (lf 10268893333)) (node (lf 136351858458776) (lf 1153024869035114522) (lf 136351858458776) (lf 136351858458776)) (lf 195720854929444) (lf 3309885)) (node (node (lf 999887088542466190) (lf 6051207673089068548108) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12027664488512367419458) (lf 8560136017098110894116) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 17114718415) (lf 3219847)) (node (node (lf 15637749925) (lf 1153009475066789902) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 8191327250706466537534) (lf 113813078204559) (lf 113813078204559)) (lf 141303956299993) (lf 126455917625396))) (node (node (node (lf 1216014783430647818) (lf 1022401787740766228) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 1466419) (lf 6051225692985136201750) (lf 1466419) (lf 1466419)) (lf 136903762043033) (lf 3260687)) (node (node (lf 1532059) (lf 140749300523056) (lf 1532059) (lf 1532059)) (node (lf 68723570860077) (lf 8560027928508030550048) (lf 68723570860077) (lf 68723570860077)) (lf 1908841) (lf 3244369)) (node (node (lf 11476967587) (lf 1153009474932572172) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442498) (lf 1153022670817132582) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2023651) (lf 7527082324569524437036)) (node (node (lf 12550758563) (lf 8560145012202737745934) (lf 12550758563) (lf 12550758563)) (lf 6107603027) (lf 9445854497302812360888) (lf 139650460008506)))) (node (node (node (node (lf 1204363) (lf 2064508) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 7231844334202947633172) (lf 130304812884133) (lf 130304812884133)) (lf 16443449557) (lf 9445872513900345131196)) (node (node (lf 5570207763) (lf 1022420479841370138) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 7231952421693516349462) (lf 99517816152213) (lf 99517816152213)) (lf 2072795) (lf 3277089)) (node (node (lf 1319053) (lf 140752723689542) (lf 1319053) (lf 1319053)) (node (lf 12819325103) (lf 8560118000500578123808) (lf 12819325103) (lf 12819325103)) (lf 1941731) (lf 3514795)) (node (node (lf 3154436131) (lf 1153024868095590412) (lf 3154436131) (lf 3154436131)) (node (lf 6107537483) (lf 7231979457584931782704) (lf 6107537483) (lf 6107537483)) (lf 16980582645) (lf 112161863598126))) (node (node (node (lf 1138699) (lf 138552827412566) (lf 1138699) (lf 1138699)) (node (lf 105015240155303) (lf 6936768486617095995412) (lf 105015240155303) (lf 105015240155303)) (lf 119311441748167) (lf 9408965512754617893054)) (node (node (lf 151738242203669) (lf 1022425977802244128) (lf 151738242203669) (lf 151738242203669)) (node (lf 4228177943) (lf 1153009475872096282) (lf 4228177943) (lf 4228177943)) (lf 17114587355) (lf 3424567)) (node (node (lf 14966841505) (lf 6493920523659648335884) (lf 14966841505) (lf 14966841505)) (node (lf 5704851525) (lf 1153043561135718432) (lf 5704851525) (lf 5704851525)) (lf 909415) (lf 3359091)) (node (node (lf 3288670245) (lf 8559955861018387841038) (lf 3288670245) (lf 3288670245)) (node (lf 13758980293) (lf 1153025970560024632) (lf 13758980293) (lf 13758980293)) (lf 17114800375) (lf 116560312827956))) (node (node (node (lf 1207006484530044938) (lf 1044959917515800588) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1450033) (lf 7305793440084505690132) (lf 1450033) (lf 1450033)) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 10805780629) (lf 1022424878693253158) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 8191246166121964421146) (lf 1531963) (lf 1531963)) (lf 13208400242012188368934) (lf 3350935)) (node (node (lf 999903581216882830) (lf 1153003977374351372) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 113812943986883) (lf 1153030367264423972) (lf 113812943986883) (lf 113812943986883)) (lf 860209) (lf 3441021)) (node (node (lf 8560118009301034123428) (lf 8560027918612425900046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978770998051014) (lf 1153049060707205182) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 136905775325369) (lf 113262180548666))) (node (node (node (lf 11745222795) (lf 1022413882368851988) (lf 11745222795) (lf 11745222795)) (node (lf 12550840499) (lf 6125039690877872898070) (lf 12550840499) (lf 12550840499)) (lf 977398781112287384) (lf 3227925)) (node (node (lf 12550627467) (lf 1022435875017654328) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227950124) (lf 7010510433512864399392) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 7047274537) (lf 3490133)) (node (node (lf 12013887651) (lf 8560027917512914272268) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 1153030367398641702) (lf 5973286983) (lf 5973286983)) (lf 2056403) (lf 112161729380396)) (node (node (lf 33538393350181) (lf 1153040261392826382) (lf 33538393350181) (lf 33538393350181)) (lf 14295916691) (lf 9445854496202495295672) (lf 138552156323916)))) (node (node (node (node (lf 1597587) (lf 126457528238156) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 1153009475469443092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14295802005) (lf 14093884496544902398014)) (node (node (lf 12013707411) (lf 1022435873004388378) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 1153024868766679062) (lf 134702591025301) (lf 134702591025301)) (lf 138553096569036) (lf 3195173)) (node (node (lf 1548437) (lf 140753059471464) (lf 1548437) (lf 1548437)) (node (lf 139650796044462) (lf 7231979448788838760480) (lf 139650796044462) (lf 139650796044462)) (lf 1958115) (lf 3506533)) (node (node (lf 127005338443943) (lf 7969885229540465754124) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698520779) (lf 1153029268558086192) (lf 14698520779) (lf 14698520779)) (lf 16443416757) (lf 138550143057966))) (node (node (node (lf 9597722763) (lf 138553901154406) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 8560081965106489327636) (lf 131404458762415) (lf 131404458762415)) (lf 122610110881943) (lf 141304291885304)) (node (node (lf 12147957909) (lf 1022408385884373028) (lf 12147957909) (lf 12147957909)) (node (lf 8120639541) (lf 6936768489915630878746) (lf 8120639541) (lf 8120639541)) (lf 17114587343) (lf 3309881)) (node (node (lf 12819062927) (lf 7231790286609372577804) (lf 12819062927) (lf 12819062927)) (node (lf 954875284611965122) (lf 6789194542823244169252) (lf 954875284611965122) (lf 954875284611965122)) (lf 8523735143) (lf 3506547)) (node (node (lf 7046832169) (lf 1153003977508569102) (lf 7046832169) (lf 7046832169)) (node (lf 15906480269) (lf 1153025970828460092) (lf 15906480269) (lf 15906480269)) (lf 17114783959) (lf 138550545711156))) (node (node (node (lf 13758472331) (lf 1022405085873045518) (lf 13758472331) (lf 13758472331)) (node (lf 1369121227842879528) (lf 8560181044298291658772) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1549287205854937160) (lf 3195149)) (node (node (lf 14563942553) (lf 140754334040102) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 1153049058291286042) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 135805324288167) (lf 3162439)) (node (node (lf 2359329) (lf 8559982881516640485388) (lf 2359329) (lf 2359329)) (node (lf 118211393151171) (lf 1153049058962374692) (lf 118211393151171) (lf 118211393151171)) (lf 974931) (lf 3383707)) (node (node (lf 3959808043) (lf 7231916388498450808846) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998018190) (lf 1153049061109858372) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 136905641238745) (lf 138550948364346))) (node (node (node (lf 927837190414786698) (lf 1022424877485293588) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12550824083) (lf 1153009475603660822) (lf 12550824083) (lf 12550824083)) (lf 1117012018828214424) (lf 3162391)) (node (node (lf 14698111115) (lf 1022435875286089788) (lf 14698111115) (lf 14698111115)) (node (lf 12685107373) (lf 6789194540624220913696) (lf 12685107373) (lf 12685107373)) (lf 8121032745) (lf 3178841)) (node (node (lf 3557105701) (lf 6936768482219049484300) (lf 3557105701) (lf 3557105701)) (node (lf 7047028805) (lf 6936804530807277813808) (lf 7047028805) (lf 7047028805)) (lf 1728691) (lf 136350985551916)) (node (node (lf 11068316686594672508964) (lf 7305586274501646270484) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 14698569923) (lf 1007675) (lf 1687630)))) (node (node (node (node (lf 17717329960) (lf 117661569302606) (lf 17717329960) (lf 17717329960)) (node (lf 1433647) (lf 8560027921910960783380) (lf 1433647) (lf 1433647)) (lf 48934106587159) (lf 141304358887615)) (node (node (lf 14161207443) (lf 1022407286104293408) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1153030366324899862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825364451407) (lf 3408175)) (node (node (lf 10805797007) (lf 6493893502061884063756) (lf 10805797007) (lf 10805797007)) (node (lf 13624713411) (lf 1153025968949411872) (lf 13624713411) (lf 13624713411)) (lf 1859787) (lf 3359083)) (node (node (lf 126455112851618) (lf 1153043559793541132) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893197963) (lf 8560262124484747264048) (lf 13893197963) (lf 13893197963)) (lf 8121147479) (lf 8486430111093989425198))) (node (node (node (lf 11476787339) (lf 1022398488668962828) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 7305739396888977145876) (lf 105015105872015) (lf 105015105872015)) (lf 118211661586583) (lf 3162371)) (node (node (lf 152837887811602) (lf 1022424878559035428) (lf 152837887811602) (lf 152837887811602)) (node (lf 136901614280873) (lf 8560081968405024210970) (lf 136901614280873) (lf 136901614280873)) (lf 1859747) (lf 3522875)) (node (node (lf 14966513807) (lf 8559955859918876213260) (lf 14966513807) (lf 14966513807)) (node (lf 116561924391109) (lf 1153018272636338212) (lf 116561924391109) (lf 116561924391109)) (lf 7449731119) (lf 3424633)) (node (node (lf 12416524455) (lf 1153006176531857422) (lf 12416524455) (lf 12416524455)) (node (lf 5302181903) (lf 1153040264479834172) (lf 5302181903) (lf 5302181903)) (lf 66527500640313) (lf 9298086853637220974644))) (node (node (node (lf 1171471) (lf 1022435872199081998) (lf 1171471) (lf 1171471)) (node (lf 97318457409704) (lf 8560289130689348747284) (lf 97318457409704) (lf 97318457409704)) (lf 119311441764553) (lf 3326221)) (node (node (lf 1270046982567772170) (lf 855780694478536752) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227823600260169882) (lf 6936714450018637217824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9076870068535266394310) (lf 3342663)) (node (node (lf 1335331) (lf 6493974566855176880140) (lf 1335331) (lf 1335331)) (node (lf 963883583378350274) (lf 8560081975002093977638) (lf 963883583378350274) (lf 963883583378350274)) (lf 2007267) (lf 3506559)) (node (node (lf 11611234443) (lf 1153018271159943182) (lf 11611234443) (lf 11611234443)) (node (lf 630857) (lf 1153049062854688862) (lf 630857) (lf 630857)) (lf 141303956185273) (lf 116560715481146))) (node (node (node (lf 10805715085) (lf 140752723279892) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 6789149499130388987926) (lf 33538930286613) (lf 33538930286613)) (lf 12765696388194831515674) (lf 3326231)) (node (node (lf 1319067) (lf 140754334220348) (lf 1319067) (lf 1319067)) (node (lf 16980091061) (lf 7305703374689027883040) (lf 16980091061) (lf 16980091061)) (lf 136355080093864) (lf 3342681)) (node (node (lf 99517413531813) (lf 8560081960708442816524) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 1153022671488221232) (lf 13490512069) (lf 13490512069)) (lf 8121131093) (lf 113261241024556)) (node (node (lf 103915460059301) (lf 8559982885914686996500) (lf 103915460059301) (lf 103915460059301)) (lf 48933972254741) (lf 2056379) (lf 1753174))))) (node (node (node (node (node (lf 286739) (lf 126458467762266) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 6789122476433113088020) (lf 103915728511117) (lf 103915728511117)) (lf 14295916741) (lf 1711436586065756220)) (node (node (lf 1543675923) (lf 140752723296278) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 7231916392896497319958) (lf 101716973740197) (lf 101716973740197)) (lf 9224371956382669815962) (lf 3178785)) (node (node (lf 10805747853) (lf 1044959921273897028) (lf 10805747853) (lf 10805747853)) (node (lf 8523341883) (lf 6936804522011184791584) (lf 8523341883) (lf 8523341883)) (lf 909387) (lf 3490139)) (node (node (lf 98967590600869) (lf 1153022669072302092) (lf 98967590600869) (lf 98967590600869)) (node (lf 15638143177) (lf 8191201142220318539824) (lf 15638143177) (lf 15638143177)) (lf 958549) (lf 139649520484396))) (node (node (node (lf 1646745) (lf 139652204838996) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 8560036929110215540756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 103367511432038939215151174) (lf 9445881521099734106302)) (node (node (lf 151736094466066) (lf 1022421579755667488) (lf 151736094466066) (lf 151736094466066)) (node (lf 4228325399) (lf 6789122479731647971354) (lf 4228325399) (lf 4228325399)) (lf 14967070935) (lf 3260721)) (node (node (lf 14966595735) (lf 5682263784414951669772) (lf 14966595735) (lf 14966595735)) (node (lf 8338874188302428700867) (lf 1153030366995988512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16980484269) (lf 3441009)) (node (node (lf 3288670247) (lf 7010429358823966933006) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 8560136028093227171896) (lf 42336231399437) (lf 42336231399437)) (lf 7986798679) (lf 102266661453876))) (node (node (node (lf 1155085) (lf 1022424876948422668) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 1153024868632461332) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9076798002144061571222) (lf 3383707)) (node (node (lf 10805780631) (lf 1022413883576811558) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424494424216) (lf 8560145018799807512602) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1892455) (lf 3162431)) (node (node (lf 999903581619568790) (lf 6493929530858903093260) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12027736546106405347394) (lf 1153024869706203172) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 17114718383) (lf 3375485)) (node (node (lf 12416589993) (lf 6493992582353198022670) (lf 12416589993) (lf 12416589993)) (node (lf 131406606491847) (lf 1153040264614051902) (lf 131406606491847) (lf 131406606491847)) (lf 141303956299961) (lf 138550545711156))) (node (node (node (lf 11745239183) (lf 1022405086275698708) (lf 11745239183) (lf 11745239183)) (node (lf 434227) (lf 6789095455934860443670) (lf 434227) (lf 434227)) (lf 136903762026697) (lf 3326223)) (node (node (lf 1794203) (lf 140754334122032) (lf 1794203) (lf 1794203)) (node (lf 68723570810925) (lf 1153011675298037792) (lf 68723570810925) (lf 68723570810925)) (lf 860263) (lf 3260753)) (node (node (lf 12013838499) (lf 6789140486433576091660) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1153024869840420902) (lf 1646665) (lf 1646665)) (lf 2023635) (lf 7600869300864496861228)) (node (node (lf 12550758539) (lf 1153029266276384782) (lf 12550758539) (lf 12550758539)) (lf 6107619411) (lf 9445854497302812229816) (lf 113263388508236)))) (node (node (node (node (lf 1335435) (lf 2080894) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 7305631310497920057364) (lf 130303739076749) (lf 130303739076749)) (lf 14564368533) (lf 2089087)) (node (node (lf 1812127763) (lf 1022421579353014298) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 8560117995003019984918) (lf 103916265447589) (lf 103916265447589)) (lf 1745101) (lf 3293473)) (node (node (lf 1548449) (lf 1044959922616074328) (lf 1548449) (lf 1548449)) (node (lf 140200551866543) (lf 1153022670414479392) (lf 140200551866543) (lf 140200551866543)) (lf 2056429) (lf 3375461)) (node (node (lf 6912598055) (lf 7231979437793722482700) (lf 6912598055) (lf 6912598055)) (node (lf 6107553867) (lf 1153025970023153712) (lf 6107553867) (lf 6107553867)) (lf 16712114389) (lf 113261375242286))) (node (node (node (lf 1006739467) (lf 139652339056726) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 7010555462912068419604) (lf 97318524477583) (lf 97318524477583)) (lf 119311441748119) (lf 141304359002361)) (node (node (lf 12147925139) (lf 1022435873407041568) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544570687526) (lf 6493992588950267789338) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 140202699579599) (lf 3473719)) (node (node (lf 10403111055) (lf 6789068428839538032652) (lf 10403111055) (lf 10403111055)) (node (lf 5704884293) (lf 1153049058693939232) (lf 5704884293) (lf 5704884293)) (lf 1040495) (lf 3391859)) (node (node (lf 3825541157) (lf 1153002877996924942) (lf 3825541157) (lf 3825541157)) (node (lf 13758980237) (lf 8560172056890246201400) (lf 13758980237) (lf 13758980237)) (lf 16712130791) (lf 117659824472116))) (node (node (node (lf 147339658756109) (lf 140752723214348) (lf 147339658756109) (lf 147339658756109)) (node (lf 3288719405) (lf 8560172037099036901396) (lf 3288719405) (lf 3288719405)) (lf 1777753) (lf 3260681)) (node (node (lf 12416393365) (lf 1022439172344627238) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 1153030366593335322) (lf 34638710399003) (lf 34638710399003)) (lf 13208400242012120989734) (lf 3547567)) (node (node (lf 1318945) (lf 6493947545257412608012) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 8560262117887677497380) (lf 127007083520195) (lf 127007083520195)) (lf 202317522337840) (lf 3473789)) (node (node (lf 1400875) (lf 1153011674090078222) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 8560181070686570725444) (lf 999912930287337614) (lf 999912930287337614)) (lf 141303956283625) (lf 1523770))) (node (node (node (lf 13892706443) (lf 1022418280415428628) (lf 13892706443) (lf 13892706443)) (node (lf 12148170915) (lf 6493974572352735019030) (lf 12148170915) (lf 12148170915)) (lf 1117012018962530456) (lf 3277077)) (node (node (lf 14698111115) (lf 1044959920468590648) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656064065580) (lf 8191102054232423186464) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 991337) (lf 3408215)) (node (node (lf 8338730055520019054755) (lf 1153011673955860492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 8560262118987189125158) (lf 7047028807) (lf 7047028807)) (lf 2056371) (lf 116559775957036)) (node (node (lf 26941055082509) (lf 1153043559927758862) (lf 26941055082509) (lf 26941055082509)) (lf 14698602707) (lf 1024123) (lf 139651667968076)))) (node (node (node (node (lf 1597603) (lf 138552156323916) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 6493992585651732906004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16443416725) (lf 141304358953183)) (node (node (lf 14161191059) (lf 1044959918455324698) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 1153025968278323222) (lf 134702322458773) (lf 134702322458773)) (lf 1826911) (lf 3260709)) (node (node (lf 1548429) (lf 140754334580840) (lf 1548429) (lf 1548429)) (node (lf 1597507) (lf 7305766425083811184672) (lf 1597507) (lf 1597507)) (lf 2056431) (lf 3359079)) (node (node (lf 127005338427555) (lf 1153030365653811212) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 8560181059691454447664) (lf 13758980235) (lf 13758980235)) (lf 2023543) (lf 139649654702126))) (node (node (node (lf 10403029131) (lf 139653412798566) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 1153018271562596372) (lf 131403519221903) (lf 131403519221903)) (lf 135804250415303) (lf 17249059068)) (node (node (lf 14295670933) (lf 1022413883442593828) (lf 14295670933) (lf 14295670933)) (node (lf 8120639529) (lf 7010555466210603302938) (lf 8120639529) (lf 8120639529)) (lf 1144036915530088654) (lf 3359035)) (node (node (lf 14966546575) (lf 7305577262904345001996) (lf 14966546575) (lf 14966546575)) (node (lf 112163609419970) (lf 6936768495413189017636) (lf 112163609419970) (lf 112163609419970)) (lf 7449927727) (lf 3252619)) (node (node (lf 7046897705) (lf 6493947546356924235790) (lf 7046897705) (lf 7046897705)) (node (lf 1062962225558880396) (lf 1153029269363392572) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577781975) (lf 112162266251316))) (node (node (node (lf 11611021453) (lf 1022420479036063758) (lf 11611021453) (lf 11611021453)) (node (lf 97318524526761) (lf 1153030366190682132) (lf 97318524526761) (lf 97318524526761)) (lf 12691900403601495457864) (lf 3244301)) (node (node (lf 14564139161) (lf 1022418282294476848) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 6125057710773940551712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 128108608413863) (lf 3211591)) (node (node (lf 2359329) (lf 1153006176397639692) (lf 2359329) (lf 2359329)) (node (lf 127007486173379) (lf 6789194543922755797030) (lf 127007486173379) (lf 127007486173379)) (lf 13651140118578578735154) (lf 3408255)) (node (node (lf 11745468587) (lf 7305703364793423233038) (lf 11745468587) (lf 11745468587)) (node (lf 8781650092016033906830) (lf 1153043563685855302) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641238713) (lf 112162668904506))) (node (node (node (lf 9731956877) (lf 1022425976996937748) (lf 9731956877) (lf 9731956877)) (node (lf 837768498751226002) (lf 6789140491931134230550) (lf 837768498751226002) (lf 837768498751226002)) (lf 1794139) (lf 3211543)) (node (node (lf 14698373275) (lf 1022439173821022268) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 6936768493214165762080) (lf 139100906021037) (lf 139100906021037)) (lf 136904835915977) (lf 3211609)) (node (node (lf 3557138469) (lf 7231916387398939181068) (lf 3557138469) (lf 3557138469)) (node (lf 729161) (lf 7010591507102250238000) (lf 729161) (lf 729161)) (lf 9224480056518695862450) (lf 138550008840236)) (node (node (lf 97318390292645) (lf 8559964871516177481748) (lf 97318390292645) (lf 97318390292645)) (lf 14698569875) (lf 2072827) (lf 126457662455886)))) (node (node (node (node (lf 1253521) (lf 119860592590926) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 1153011674492731412) (lf 34637904994343) (lf 34637904994343)) (lf 52232775721031) (lf 141304358756543)) (node (node (lf 12013756563) (lf 1022408385615937568) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1153043560464629782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 69825364418639) (lf 3440943)) (node (node (lf 12819112091) (lf 6936615359831718608908) (lf 12819112091) (lf 12819112091)) (node (lf 14161584323) (lf 7305793446681575456800) (lf 14161584323) (lf 14161584323)) (lf 1859755) (lf 3391851)) (node (node (lf 126455515512999) (lf 1153049057351761932) (lf 126455515512999) (lf 126455515512999)) (node (lf 14698504387) (lf 1153040263674527792) (lf 14698504387) (lf 14698504387)) (lf 991351) (lf 138550143057966))) (node (node (node (lf 13624270987) (lf 1022401787203895308) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 8560117993903508357140) (lf 131403384938639) (lf 131403384938639)) (lf 122609976533143) (lf 3195139)) (node (node (lf 14429659287) (lf 1022435873675477028) (lf 14429659287) (lf 14429659287)) (node (lf 136901614280857) (lf 1153018271965249562) (lf 136901614280857) (lf 136901614280857)) (lf 7046996005) (lf 3195197)) (node (node (lf 14966841495) (lf 1153002877862707212) (lf 14966841495) (lf 14966841495)) (node (lf 1630279) (lf 6936804524210208047140) (lf 1630279) (lf 1630279)) (lf 17114718439) (lf 3449251)) (node (node (lf 15637749927) (lf 6493974567954688507918) (lf 15637749927) (lf 15637749927)) (node (lf 6375989263) (lf 1153043563014766652) (lf 6375989263) (lf 6375989263)) (lf 13872496543863466164312) (lf 116560312827956))) (node (node (node (lf 148437156880394) (lf 1022439170734014478) (lf 148437156880394) (lf 148437156880394)) (node (lf 97318457409680) (lf 1153043560330412052) (lf 97318457409680) (lf 97318457409680)) (lf 136903762043093) (lf 3162383)) (node (node (lf 1270064574753816586) (lf 1022424879364341808) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548349) (lf 7010501426313609642016) (lf 1548349) (lf 1548349)) (lf 9076870068535266394278) (lf 3457357)) (node (node (lf 2617548835) (lf 6789122472035066576908) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278210) (lf 1153018272770555942) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2007251) (lf 3539327)) (node (node (lf 11745452195) (lf 8560117990604973473806) (lf 11745452195) (lf 11745452195)) (lf 184723188580424) (lf 141303956054201) (lf 117660227125306))) (node (node (node (lf 11879456909) (lf 140754333892628) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 8560036930209727168534) (lf 31339638464533) (lf 31339638464533)) (lf 14967070931) (lf 3162395)) (node (node (lf 10403094669) (lf 1022435875420307518) (lf 10403094669) (lf 10403094669)) (node (lf 16980091053) (lf 7969786161343779700768) (lf 16980091053) (lf 16980091053)) (lf 128108541313192) (lf 3359067)) (node (node (lf 810742502202319010) (lf 1153018271025725452) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270279) (lf 7010609521500759752752) (lf 14564270279) (lf 14564270279)) (lf 8121131061) (lf 9298086849239174463532)) (node (node (lf 95119232770189) (lf 1153006176934510612) (lf 95119232770189) (lf 95119232770189)) (lf 12544308436063486623812) (lf 2072701) (lf 126458199326806))))))
set_option maxRecDepth 524288 in
private def p25916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5be25e816e864f12ec19344e38972138a270c4b909c1137e25c84de89bb12e426e42d58bfa0b5216bc5fd05ad0b662fe82d885b717f416d4bf38bde2fca306c5f70c191f8e2f787e283db07c40f6896e8c7b18f40054cfb807e148a67cc01d014e19ac3254cf797462e7c2de8b7c99eb1e54127877699e70d8425d83230aed33c62bb80a319d533be28f81e703ca15dc676c3f107e60062675c51f0a3a01146394ce996b22dd41548a8499cf0c841af4ce58aba15942f147e38be617d43f141f582ee07d2671c58f08d2179a2f6c5b10b1e117c2f345eb8bd615642f64ce1873a01bc0224cdf8bc6179466ec0d70581336e2c784070aed33661c883d2888b119422246078bde181a66bc5370b52063c2664cd58e36089a354c70f0d52130c14184e505621792598c5810c091aae59f8a7905522cc234dc6ab0e561a6a669cb47148e09fc5d44cd1871e2f92302c5ef0c092fc60ea8bf0999f07e429146b789361842303c6070d6d32ee1fe8cba999b09dc2bb4ccb8bea075418282d28d771a8435d4c05980a155a664c1a511a132d665a801c998f007465a804e8e27117c22146e98e561c4a32fc7430cbe0182326c7370c9a0072348c6e902a61b343484c9f803a327c0bc46038b020a7c14e817105be130c3018cc58e221cfc3a64cc38cbe1d0c660c68702a132fe064802a994708b40cd47a38dea19d63a186748e97034c651472f8e961cbc2ab47638f461da417187628f470b9417387a2997b0ff4327c64f003932b60a98cad0cf132ee65b8cb981521bde37b866b8e8a19aa65bc37308b532d6654864a99671a2c0ab4c3d810e02f240ec81d10461264417481d8936127440e449f903e127c4154655987a1952356c73f0d591cc639f87310aad1be639b86f899631d0c32f4caf82a61be4656c7370d1532ae18387d499531d1432a4ca7876e1252652c0d5194702040154ca18caa1d1433b4c9f8d2a192a327c64f01521c8c3374c4988b6007462486fa993b035c0154c9b8b06180264cc0e517d70bd45f54c9784ea09cc63c471d8bf2151c38e47218bf216cc29f86268c8f17d418386468de31c8431346cf8e7e1bc235ec6cf0d7931662fa830718b132565ff8746992700a413144cb8686132a648c385005519fe3a1867e991f1a34646cc4900391ac639b86b08d6b1c2435a4c8b87ce10a2644c5fd061e18aa643c4d70a011c862b482d48a131c842844c7b8b6a18923a4c5fd0aea09cc13a8c7b090d190e321874898d717cc1c68c6a990b07842914c4b80e60f4a380c5290e011d4e0ed82f50e03016410b46ff8eaa1bfa323c5a50c2911ee2f787530eae191c32187470e0211ea2a9c01d18960aea23dc47b0aa61802237c2f504b911ae235802708dd320e1f583ed0031097e2fe83110c59097612f802104b9112e2fe80f718e106460c8824a888b112c2b384448c2714ec2f885a50612184a640c39d073200622d0c5f10b4214d43094bfd897215041ad85b709c51c7618786268e0f12e425e819a8c8b14243a387550e39155632287068aa312742f885510c021d1c32386ff0ea615522a8c49d071e14e42f885510aa618445fe847898ff1d2c3804c7d874231ee1cf801898f30e5c1c9801898ef18445fecbfd0e0131d617b8527042531ce25d84bd003131c61f784a7090d31be2d1849f0c211b7e39586de8e4b153c3a4874b0e4931b62948c1e98d71d5c32187010ea6191c3a386010aa611e2634c52f18cf17c43094c6582d60682631c07303c20c341234c6183c2091a629cc530ea51c6e34f873f0e35317e0ea8226858b0b142844c5d80fe098262dc0590431316613582d28c2317c43084c5781ae0b2a62ac6ff18a71d543a346a18e561a82628c1990a860672627c091017131360cc85431811312e3598c498e46193a623c31b06bd08c62688231033531160dc8c4382c6060a151c3fd01590a6614c8561054531060dd822d033130fe3358c3d8e8a1a2261dc097012a15da61cc031009130de13682d4986b30d457a81b7160530d60d981b5161912160508403090a0fe2594c37706f22ca260bc4d70702305a619c4b909b2148a618c163030130be14e82990b2207142804c2d853a165419c4c2b86420e441ae4c2983ae07640cd4c27837606e41094c2586f20dc45904b1f963e2c941b48b20963f0dbc1ba8b1e87870f0c611c32106b930861e18bde983f17f40ed852295af2b5c57881a515c92b5e0d581b115ad30760d381b515e1306e0da81b115b130660de802a982f067400b8360982b0e040154c138a9a2cba608cb010c3e2c12607c4b90bf216cc2bb4c0d85920b042c882a098170b2401385028d2b1d1434a4c098372058c0ce4c0780fa02044b946d58e861b52303c6470e8e181a602c7310e7e1ae2601c01f08d930062a483d697d30fbc2fd8be9090e0e7c1af4bff8eaa1ada5fec6430ead0fde1fb848697f70d5400c4bf984da0a825fbc147046605122aac5f10a720e3c308855508f12fd61c185e2894717ec1f784a30736121a5f9c58505ce180a5f8c26905a52fbe1c2850297db17c437f86470e8e18025f5c1db05b12fa61cd83ef090d1c7e2848757058b1d2c38f42c3858a00941614be78af2180a5f2c5f307ca11e25f1c31b06fa163c19c4be18eaa1d4a1fbc3f507ee00625efc32106c913f600f802504c513ee27d802909f9) (q (ReplayFast.packedGroup 6 0x2e26f2c3871bc93876365867c87ab0ff418c8330879f0f3c1ea46d38a7e18b232ec3310da6197270dc5031c3300942394e1797320f044ee4e15803e11ca6cac0251b29384e0e3826099b3151466c4e118a8e0c4c3154e0f8a5235fa706c6d30ce5382e06a84729c13042451b4e078a9a2f72702c36f0c99380e01482609c03144429082129bff06bc6464dfd839637ee1c385e10a0937e6239846d0b1e16bc2bb4df7810e02a46ef80609beb102c19a4df387660cd26f3c271058d36e603b8db89bbf19b43314b179bce2c5c1b88ddf162937c604f85769bdf021c0544dd9810e37626f6c16703050a5e0e2801318760a5c0c14deb8372066234cc01b02f21a64338865b1bbb029c00080488007000c0038ddc9bd310e40614de786f22c6a6f2c5e10a05378e01084fe9bc3106c2364ddf86ee102c58c4b1d8bc20b1a58bc37716322c5c1b38b1d08e937760248d970151376e04480a8962f2c5c1bb8b189bb330f433b866b0151375e000804a962f0dc458a836b162e0d9c6e78379163600941b384690a09375634c86709b8f00bc6e34dd3995219826e8c0a71b4602f26e7c31b0671373601780649b97006c0f882549b8f01846e38660963b176c58e4dc9811e037c05e86790d05104620883389b8f32a40254daf873612ac2434bfb99da36bc22180c117f537160e081828e4b1c943004da1990236826e1c595016e0a741508dc1838606026dfcdb1011e198c33c80bc9b7b1d8c3da8dbb8eee0b843ea4db9806a016a6dbc59519061062602cc050e4536d632587389b6733142604db1806601825c8c37706e22e426d7cced088d36b600f82c89b57009c164473586fa1cd26d4c15f02f1369e10181809b4b0a0445f8cbb117936460ed8d910ac20b6a6d1c66b0ced36862a085229b3f164c179826d0c1a144c16d4d9d84fe257a38ec30f0e39366e0d88c8c9b330b5c16c85690a36189a6cbc6590cdd365600f82609b27078416e43ab871a0eaa6c8c52705ee18326bbc1e11aee342a6c7c1db05ea0b526c6c5270c1934ee2278d3a9b1716542bb4d898a8216dc1ad84dc9b0f05dc2c484c29b0b099c3984d5985c61c8a378cd590de218326c1c1d7042d36060eb82469aff075c2914d7d865e13126bdc2f11ad130de1368cef186d35e605b8d549aaf14fc271471d83c21c746ab85691aef041416e46a58d4a1ac415d4d758b6e15da6b9c5ad0c5135c601a80189adf16bc2714d6d88a610a26b5c5a90e6135a613682d688f711ec30a47378a7a1cda6b3c595016e10621d8c3b10a4535963608d638cda029a647cc8f02a1358632686629abf148410b4d5d80fa0eda6adc1bd033d1bc628585130de135662ac85610c4e146c16a4d578a8e07843784d558b2a0a726a9c0d305913546136829c9a2b0bd468a420d841a148a6a7c66b0c91353600f847487ff0f8c1ff4d4b83b60b526a4c26d0aed351e3ab86430c0135162c086009a8707946a0c1e7190534fe0bd82129a7b0f9469e4bed8b6614fc312450797da11e4283860118a6184269ec5831a122fb423c87570a0e184269dc4e50bc534e6272833f09b934de62986049a6b150c26e475182ce05fa376c6ed0ea134ce18d835c9a6314fc2d9837f070e1372697c53f0b66138c26e8d2d837e1412695c1bf033134a606782c09a4f05ac0cc4d2598fe11e2691c3310da60072690c37f0702178a68fc4cb0b7e1c3638687389a3b1cbc3ab4d1b865e1baa3a5c58d0e960e1c2f34d198c861cea68bc1cb09fd34560ed82da9a270bc416d4d1189fa343e0e382c09a1b091c12481df0339342e0f082d48dd71bac3964c5598aa1812684c6430e5118fe31f86609a0f19d43204d058a8e340e2d686249a03151c3154c9b87fe1bb438a4be58af22f9462a86008a4b14943064c5b8a8a31ea5f8c43108e52f961f38755871a11e23a5c58d0bc91d160e484fe8dd70ffc37587028e870cbc260473f8b5a1cf62a286248e6f074428443cf8a320f3a39ac31b06c11cce22985be8e5b0e345f246a98b121aa2301c5ef0c051cae0e181828e5317bc64d43f78bf60fda265c5a709951bc62fc86f08e4717d45f84717838e1d2a388c0c9058112162948c5a8323077c0c8442b8856121230ac5f10c29192e3aa864a8e1b1d5438b400b8e46002a368c7230da11a5e39186968cb31c8c32c46a78e461a9a332c7230cc91b9e39186e68db71c8c36d46798e6e19e2336c7370cd91b6639b86d88de71c3437946ed8e1a1bb2370c70d0dc1142639585088e171cac39447098e7e1cf2375c73f0dd51bf639f87108d9b1b3438546d38d9a1b4a36ec6cd0df91b2e36686dc8d8f1c2436546c58e121b1234cc7090d3118fe3a2863e8d7f1d1435f46818e8a1a0231ec7430c791a4e3a186c68aaf1cd42ab46518e66155a325c72d0aad05863498160803b194400e46498c960072320c6490039002e320800a8c7f18fc0054cff865e161c1d58047043205c426242d38bea0b4a300c5ef0c012f9e2f78be688f317cc23c447d8be611f23a9c5290ea52fae2fe8bea993317f464c4c898a8e322263dc5f918f508c60dd8230989b06e46264c7583b631d2631c54918c531be29c8c6e98e317ec6384c378bfa30da67ec1b91861305e0df8c168c5317e431446278bf2189a315c5f90c5518962fc86248c5b17e431642dd8bfa0b72243c5fb090d) (ReplayFast.packedGroup 6 0x98415188f9111a21c447988cb06ea022465142a389760cec69082a3112e21ec74a890e85470a8c432883f112a0ff441dc0ad0cde196475a42a386ea087441d82a3107a21ac0d5885d996a0122151c089054619a4053483b8ae215cc0168033006220ec0918cc8854719fc658808901ba0b3c15188ff0252017c42e42a39d760a8a690c89110ea241c48288cd01120dec651c1ab19f121e628f810d0cb70864757821685db0bfc45285270aba1834361851f097212f425d81eb0bfe124c248833b115621e432b865b19521b1469081010226222410c821703823abc13c829105da228c16788a71946227c0d48d650bb622c41ba86489acb22bc1b9864c9a4321e432b866d09760cec28f85730aba219c6b281030432085c7578279053a177c74280ac90f312ec19d88ab03d621e46908d6590ce12ec19d88ab111204640448d65113a3a8c45185dd097e22c2751c8a50502147c25c84bd03d606bc053866f0d2e302c613889e9acb219c25d833b115622941018eb71142227c0d38d651d1a3a8c4514d6590ce222404484bb067622ac2b9855d04f20a742ee88b106ea33e243cc1eb022621e2690c10310f33ad4420482982060434444481b84fa029a361c52705fe124c25d84910676147c25c81eb0bfe21e427d8d2104323abc414810105221b0c47c888d11e621144748375187206dc65a46c38a4e0bfc28f8d21043221e475785ff09261244414810104f212ec19d81eb10362244423803105de012432c86c2903717fc0f582ff10f212e429384fb0a3e348410c81c11d5e124c248882902020a4440d8eb1112d20a613c84b909f612ec19d81eb10523ae46b2881b108d359625d833b1aca206c43a4d659d5201240008d649d7321344838ea91d6b0ea40274ea99d72196a414c4b909f623e425d833b11e6206e25c84ef10520cbc273881a9a4312e42ae82ff10f213ec24984bb09220cec2b981eb0bfe040c029811304060a8475e8ea91a4223b475a808518e5348669088ee9d7b12ec19d88750aba15cc1508ea910de3a943d64ea98ae215cc0e382cb019233260518c7291870de41b88906916b22d466488c298170a046d448ed91f222ec25f88f290f3149c2ae82ff092612ec248833b0a3e15cc25c81eb0bfe085c109810300a6044c75b88791d160714605829c90f321e475588c711da23bc43d81c31d7923b6476886f10ea3a341ba82790d83193436082ee91db3af40148025038631cc23a88eb010a3aa44764ebd897a060c13c8c73010a359275dc6711d731b141774eb78a3e12e425e8c27984e0672755c8f911b223a4446887111e606d4746808906ea09e467c48798ae612f42ae82b1053a060c0148025034631cc23a808510f223e443888f311ea3aa61ba8cbc90f30ac475b88791d563aa243cc2ef0d821ac433682bb014e16f443c4eb7920e21ec487827d014e0dcc6a74eb59d4a35966b282ee9d6732342de86b38d660aea758c8f90ae612f42ae827905360bbc6d386c3109a196461c4eaf897a3712756c0d1081e11d2755c4b909f63a5c25c84fb04fa23e447985bd07fa20a2754c8ed11ea09f443c4ea78256092a752cea510e209ec4344ea584fa09fc45d4ea384fa1eb245ac1b1035622d264fc15f193d37763358ddc9d4301ec74fc23304c13a761488e8c9d3700d403a48c7918e23840d388d0918f06d40d588c69d3319ec05e4e9790f615344364e95811232ea749c02700520b2a414c4b909ce20a2748c0bd0f4611523d6c7ad065e1ea2747c0310092195632a81529d1b12f43954e8b897a3a260e281829d0f24241fe89109d0b22ac1fe88ae9d0712ec20583389a4322e425f88ea81eb15942ae8d2081e703d40798c72893f183c40e849e9d03228c44e827f10cd39fe0e582c0806f00dc63940ef8972009c01284fe81d703bc07580188b3314bc2cc8c668fbf126c3ef4c878702321a73ec50b0a26091a73dc36d06320ff41a484571cf31b6c37d4e7782d609da6f4c0cb1bd139d61f483ed018539ce06584391ce30dfc2384c87837e321a737c4db033939b61cd83d29cd705543448e698cd6029a733c1bd0339399604880c50185398e26b84db0bc5313e0628c4e9cc3058c0bf4d2b89c634ac26e4e5f8a5208622e9c5c70ba615da72ec0f71cb70fdc3a4c0f703ce0b721fbc5750e91079e29081e503ce0fda72cc5a518cd395e00981829cab12e42db8d8a9ca70ecc20c4d8b87d2362a728cd370c21393e2a284b504bd34663008d190b7d393600981989a3f1294316475f8a6213ac68f44cb89d6170438684ca8e93121c1d087488d6f168c35b444b889603dc29082dc8d7b1af43af8c668d4709540248ca90d45392e2db84dc8e2b142432847058dd21c12370c6e10e292fd619e838517e939260e281869c8f0e1419e4e4584ce192a721c385066d39060e982d29a8315d47148d4105b538fe2b4829a9c7b09c4057829c9c77086c10b817b03ba006271cc58505c6181261bc5fd186d349e27c8d2709c538de04d809d0b9317542e485769c6b09fc0bc4e33818638c604e809b0aed38be1a286678d96199a716c3fd1c57021c0554d6f8a1614641db43b589fe35bc28243af876a0ebc29146918d220f7a714c27303ca0b6a713c6b50ce138361b48319015238341984e259a9e02b221bc4d3086e0d82711c01b1c4332bc22a4e1f8522))) (q (ReplayFast.packedGroup 6 0x321c0d180130e562e240d58b59033a16bc0cc81b1166e39bc2dd88d911b609e476883f301422ad40358c31170901ae1ea8a85003601ac1be8b8107fa38b433986dd08b501ae0d18085002a00ac1ae83b900d6274c7848db08e57321c2dd83d5150a006c0d18013002a236446d85cb0702175c2f08f0f18762e145ac8a2d034a2cdc75d8b8107fa1cac76382791c5a19a43398cb10dba3c0c22b4e6f990e39bc788c5dd17153c3e26b819c9cdf321c15f81a300263c1a643c1a3190e39bc5168d531e1e2bda781c3d5150a005446c88db08361084781835d170e134c1dc8ca30aee274c0508db1156939be0d1801311b2236c0678c3b058e3b547378b589e1f321c7878b850346003400988d911b63c446768f1316b2067426b85b7171215dc0d8827103062cda789cf0f170a3c4420d801b002a06ac5c48ebb17020ff47104f1187aa2a140d181570d0e1a2433a866b1e22009c1be82c7170209e47164c87990e0b0a788c3d5150a02147888b87084202f2788c01506ba0ee40d180131946274c0aa86871962018c10e818b03322d62643c55f0ab2236446d8ed1166e06940d88b59190e2e22787c1a31e1b035c16442cb81ae0b2a0bac1751c593c2e75d8b809e070e041b04ee981ae38361c384729863177c5c544d181ae17841c3847087ab068c2688b7501920f5416044d1812228b40d180850026005446c88db035206bc0db8b59166e2e240ce84d709aa2e0c7188c450b2a3aec5c084d1004e032c0638b8515ee0ff470683a51dd113460db8b890346004c0d48b59033a135c5c18015035e2cdc46c88db09aa38c462285951d762e0418c8279098e06640488c3109a228b400d80851e062e141fe80ab0cd21b541a4841f170e04fc09e8d809e0700540d78b37036e2e2446c88db0346004c0d48b59033a13547188c450b2a3aec5c08591070e11c40d1801311b2236c20d8f0316ea0f5416385b11c62175c783cb89030606c459b4f03812228b400d81a3010a004c0d481af036e2d6459b8b89033a135c2638b83063231141a482791cd339a436b43d581920f5404e81a311b2236c7838b59034a3c0c59b4f0781923c1c5c483d50122026c0d188d911b613547828c0c9e13358c3314f0787aa02740d188d911b606c40db8b3716ea0324781ced10b5e0b221eac1a300260f545c481ab1e050f5613c8091145a006c0d1808511b2236c7838e310b2214041c08387070a2e0c5c28b8107fa02ac33786d107aa0ea44ba810d11962bda783c0910136068c2ac829d0192172c1644f05813a004c76881829e0706745ac4ee9802a3ba4780c3fb07fa0cd45c04eff86360df419a4efd9bee11b277dc38308d93be62a387211cce090a77bc3a900951b8e018804a895f16d42578ea88db31b9437186d919523b5c779c36b06893bae65680bc9bef3bcc5428eeb02b637dc5c3812d16fe0a9c1568b7516b206f477b84671aa53bde5bf82a716ea0ab45ac80d518313bc613c80aa9bef3bac0ad8ef1156a3bcc542808f01aa0fec084810d145a25d401880a90cd219d433f8c3d01be109424c8b8306fe3bdc5bf81291bee274a77bc2a7055a2dd460c8b589de73bac779810d12e93bd60de82c09de73bac2058b81024e048c5c389d307520efc6e34ef181fa3baa777c02f00c13bae57b840f145a0fec7758eed1dbe2a12776c0cb01853bae57b840f145a0fec774c08511953b9e3358ee58d120542771c3b907bd3b861bf835c9dbf021c4654edd884a0d1276dc1c518293b662a2862a8597072c1654ed7800a012a76ac1a9034a2dd41488b369da7059c13b4ed185260a1c2bb4ecf86d60eec1ef4ddd99523772713ce2701593b3618e8336899f1cbc38c84ce9d9716c42d783609d9313f40eb8d949d8f0a1c0c14ec583961402761c0b905120a542bb4ec186361cd41ae8ebf8a82137a75ec3bf00c13aee1c283389d73089402f4e618372398275bc3bd00c13ac61bb864e9d57082412e407d80fa00aa754c5450c59316e1898198879712bc62d43c5878a0f2c291422b845608dc2914ea5884602f2751c08904fe029a6dfc01706ae066a6d2c3850a09359600b81829a430dec6cd46f78dee115268ec36306ca008c008807499470f241ae4c038046300a61fc3e908be163c20c48ed807a08ac03a48cb82a630fc054489786fa0f246994895845e066c445c00f00e91e9e019805e8d87139c404465b807631ca176c4231b7d0a8e28f865a829f0a8c293855d05fe1834361862f0a3e12ec2ff8493091a124419d82ed0f4e0864757814f020202bc0e0851d0a3e31cc022807b00da09820a7c14f10f3046441fc0e1107d21be18387ce907f038c63947a789760cec17685730206044c1018d15107e15742b982a109721e9c3e487c50f7e1f0c2fa830704d616842d2858707ca347241fc20310ca177441f48659d4a22e4474828110dd20fe101883f10f621d425f8868907f3a942dd88ed0502222c45c80890bbe3692176c51f0aca15c42b984bd0aba07ac10b82130206014c0898eb705da3a3474581830bd200a40128c7308da030405146c191ae153447742ed8ae6157413c829d0562177475588c711861b02151c52705fe147c176810d042e0bb4040852705fe1574361860d10f209e42dd851f0ae612e425d81eb0bfe124c24880fd021a042419d8219053a05f42ee85df1812) (q (ReplayFast.packedGroup 6 0x19fc3378ca9005e0b2c55a80a1013e0b1c75e8b86858f0dfc06a8431058d0b2e0178db11bb6029c0258ef7017a037c24c858b07c61baa149c0d5002a236446d809d01360a4c5c1837f07a90a4e04c8ab500c62e241bc80d5145a01ac042801505262e041c1807d12ea00c4702864f0cae0fec02583a506690a4e04c8ab506f201ac086897502eb00c465a8ef680c70a4c0ba8b37145a01ac04282cb07e62e141c38063005611cc03b841b13a6134c61e8a85013210e455a8b8300660dac6b08eb689a719dc33580a907f611d2031c06b010a004c06580d7150a2dd413f80a70cd219bc658867509a60a9c5c18b7f19d20664646821d047a274c031834118790fce5168293002a0fcc2e7c3fb0ded0b2e1498175166e28b400a85cf07f60b2c5c286f787fa2e041c28df2859716ec03580850595173e0ba85bb1e22021451680a90ce21ad459b806b16ea11c613f82ba852711c414985cf17150a4e51682930a0a01ac04283670c9d140621c847288e30a4c0428a2d00d63ac45168975052611c41d2808500d6193c1b38015170a0dc46fa8b8088e30214035864f06ce02a43378659002a236446d804b00622ad4050809f0aee0fcc5c2843708e10fce042806b1d610a4e516801507f60a4c5c283fd1e150a4e1fd8175166e28b41c388d911b60a4c54280cb07e50a4e0358085052616ec165c5e116ea09fc05386710d6a0aea149c0850526029c13c827f05962dd2149c38700d60214334866f0cea3234149850108e30dac5c1429388e2106c05e421b87fa3c041d98b8084230844289821a82eb28b40ba8a850dee2bdc14980c7002a236446d83fb1d762e041fe8b851c6e30be1c38474852728b414983488def0a4c516806b0026005437b8b811d760fec0c182791c491bde0ba8a85145a30b45c280cb070e1bda616c08507fa232a37bca2d052601ac04286f716b30fec32746f782ea2a1446c88db1c6e0a4c04d806b002639cc2388b83083610ec21a8f05170e19040c18c2f07761b54263834a87e738dc23a429382ea2a1404d809d002a236446d836707e62e0c1498b8106e62e1406583d588720b1e6fc836082eb236446d817517060a4c5c0837102ea2e0c1c0806b002a0f5421b86f7003e190433a84d3001a004c46c88db0bc23ba46768ed1058d1bde0358c151a0e140606b84d3810a02ec05e841b182e33a21eac8db11b205d45c18293170228b40358085197a2e121a4c06b010a193a14bc00d002636da149c381001a004c00a8ebb1906060c1388595185a134c2bb4175945a01ac0428013002a0fcc0ba8b8505262e0475d83fb030609e414acd4f01550a4e0098295010a19a433a8ea482eb0fcc035801311b2236c1c3817517020c6432086d503060a5c1388293185e0a74263859107aa0d221f9c36d06d22e140ba8b8087ab106c235429384e20e1c00680130bc21344149850119da35d214bc271070e003400988d911b6320c2ca85c9053a0fcc7744175870e004c00a8ebb030609c40ba8c2c852b1cac716406b8026068c1ea8a8500d62dd40d781b7166e2e2414a8381070e0e145c18b8517020a5c51686f70e5709e40c1429780d62dd40db8b89035e2cdc0d48b590346004c46c88db052d0a560358b75036e2e240d78b3703522d640d1801311b2236c14a82978e560a5a14ac06b16ea06bc59b801303460a540c144db81aa01f214ac01500d62dd40db8b89052a3aec5c08a2d03522d641ea8a850036021413c8271053a30bc2c884c709ae2e0c18c86f7170a11ac20d8e6906910a56035829504e2355214ac01300d62dd40d78b370346060a035c295171206c459b80130346060c0d18013052a2e240d58b59033a06c459b800d00d6320c1fd808511b2236c13c827101663b4472a8a2d09b602ac5c18669186237dc5c24c318cea0f5454280851d490a56009800d00d6320c0d188d911b602c4516829517060e047878b59034a2cdc0c18ed109a7134c2e58500852b0f5454281a3052a09e436b8b850846068c36b8b8500d60fec00d8085058616ec22bccb908ad0a5603583fb07aa2a140d18085015619a433a8295170205d47528b8482eb0e1446d80d70bc205d477443f39caa140214ac06b07aa2a140d188db0dee2e1406b85e11dd20e1c0bac6d70a02379c72a406b87aa2a140d1801500d62e0c0ba827907e60a545168ebb17021bdc6fd8b84963b1784164429587e605d413881a30026236446d8097052a3b542bb8b590e5713540ce46f78846006c71683fd0ded175e0ab8ddd0d110fce009806b07e6068c5c481ab16b206742d784c702ea0f540d88b37052228b45c18a850bae2e043958f0d17091cae21184f51cf5175e5c4801300d60fcc0d181ab16b206742d782c9002601ac0d18b8903562d640ce84c702ea0f540d88b37052228b413c8b83150a006c0428015004e035c19a8b85074a108c1d98975014e19a433786d50cb23b5c1a441758346004c78385d700d62e0c0d186d7170a0f5454281a30026005446c88db03062cdc0d28b59033a131c26a8c3b145a05d478546d781ae2c720bac3190036108c1a486d70cd605d22ebc06b002615641f985d705850fce0d18b8903562d640ce8c5109b901ae0d18013190e1cac5c481b1166e01ac2c8818280d7321c0d180130e562e240d58b59033a16bc0d88b3711b2236c61d8183145a) (ReplayFast.packedGroup 6 0x14843168cff8ace121a262c30f1b2511f62c3832f098a0f9423e46df8dd21b7c67f447d871a11f2763c64b0e1d131638284c49d87071c1644ec187060ce275fc5af09bd3a6e18e83349d07167422985c28173034405c4e7b86b2006273cc519090d39be67e8243049607046924e698392098a72fc3e508f90c9619283f89cab039416c4e4181ca0b5a386c59b0a5a13ac266870d0b8138fe39d872f8be60f943974d2580f6098a625c54918951ade0f0830d05b91abe35b83e7093634943ab46a1855e089c35086ae8ab3156471f4d3f83b234fa71ac069079d38b62c084c298fb15d41388c7d090d05be0bd816e9c3f0c5470dc0e51bf709b468a4cd5831e33546fd4e1587020d726e2c5291cbe371410b4d379a6e319a702ce39192a35626fdc4e719ad37e613482e11c8137de25c8df89b4312e46d04bfb89622fea2d0c5f10b4137d60678ec29a4f15a46934cef8bfa33ba35ec5a50d791a661bd869887ff160c1ff4df3811e3baa3efc7df0fc137960e58de49be30e1c70d4d1b8b0e346a38fc53f0e3d37ae2978e589bcf0df47604c0b834a302a44ac07b112937860d78e349b9f0e146e74cb58b6632d2651c07f19450a5e05982969b6f070c7634da5838a369236bc1cb0dad36a60d28da8854714341514d91819e387a17bc2f71b21369e0e08da688570c7c2154d7586fa373a6b0c0771d3535561c18e828da716cc3694d3386fa34ca626c1631899311e1be8c4698b31524039824a8d7b0c1c35e8c588e3f16cc69545a18e3e16826a3cd471cb1236e13888da9a9331e464b80e905b534be69b8e5882b3056c0ac802a996b12cc3694c9d838e3272651c1c10406098a618c41f186239e422a4c31883e0eec1a24c2b8026030a476c07b00ea23b467d4c1f800a019211fc1e3047e33ea5c3c54907a11a660db864c8007000c34c4b8584fe02b232fc6870002197a5c1c2210f4d2e0669784fa956b1a9c34649758086010429148db84de00623afc01703011d260b18dea8db317f46a445cf8a8e0c4c31345bd84de09c464045019a2a307c23fc0ed01d231ca21bc55f0ace179a124c0231c290906124851b048110463a786e909890fce25d83388693169c229875e859715d423f874884370774022409f86e20c641dd8edc813b3b3c1dd86d880d70f3c39a8eff185615041e9406391b2236c0318029004a027c54282cb083601ac5c283f308e501ae04f8a85012228b404c8ab500c600a40358015013a0d2478083a504362e1a165c09f150a0244516806300d6021404e8437171207140e58b3716ea09fc14a8063086e2e241658b8308222e1404e809f150a02445168099156a00a403580150b9e3c043248975074a32a43714437886e2e042808b85013a027c5428091145a026455a8063005201ac00a85bd1e020e941d98b8792ea1bde65a86e28b7b02741a4c09f150a02441a44437886e027c5428501170a024451683fd013a018c04281c30b79140627282cb1706027c5428063004a00a400a88d911b610e4239835d06c23b2c2a08e3109be2f8c0dc8b81086f12fc59b409d802a027c542809d013610da208c09f150a026c04e8063004a00a446c88db0b921402165c09f150a026c04e8063004a00a400a88d911b60b2c1b6836906de2e145c08b890b921044239843b1c610b2e37b89d3013e2a14035812305951bde04f8a8501322ad4035864d0cc6025a04fcc310836018c0148025013e3bf45c243c786ba3afc1b040a1814237c204fcc310836018c0148015084610845c18b8706ba0f1c1b086f7156a027c0498ca3037a070c0e584df0ab23b2c15082c2996700bc0254ca396ea30c42108b870dee2ad4153813916fd1bde6188421170e108c5c1801500c600a420d835d06ee328c4e983b900d61bda618ccb3145a30c40848af69a9f07fc2914d0786323bca65ec3bb1de532ce031806b010a00546598c3d185a323433b8b8106f219ac5c481c503962cdc5ba827f01560fec75d4cb38cf630f2618c0851dd530b61b88c8c8dcb0dfc015409780663ada031c06b00c61b9457b8015012a025c647843786ce0de41b58b891706236446d837106ee2e045c28411086e15da388c5cd0bb230ea372c10900c501f61d286e280c728b404286e501322ad4616807d170a018c5c4837b00d6323433780a704f219246548013021a25d4018804903d605fc59b827f0e222dd21a4c349145930b63728063171201f45c28a2d15ee30c46168b8098630214465806b18620df45c18e05196530c604c8ab5002a3c0410d83a512ea1956018865500951b960318b8900fa2e141bd8a2d00d602143728cbd17011b965428063171201f45c2837b145a30c40358085002a106c2118b8306fa0d741dc864d0c9e1b9478083a507bd16f65ba85bd08ad32e636a834a9863018c5c48a8500fa2e146188a2c990f2dfc1538b7498630dec03586410cea30f2375c3a5009501f60318b8906f201f437546f79ac236c2375caf700d6323a269c68d02a50fce5c583d58ba2171471842cb991e2bda149c3fb1bc101f60318b8900d603541bc829317060b2c03e802b12ea01e432089d319620ef477742cb87062e040358e050cae043407e8975156a0b1e0188ef685270a4c542806317120de406a844f145a01ac042801511b2236c1bf807d005625d403c8641191a19244e98cb10cea)))) (q (q (ReplayFast.packedGroup 6 0x123c3fd44e984ce13a435cc4910ff51ab629386391ec513a6274880c8c6b07640cc462b86360cda314c66d1bdd181e0968ea68b272ad40a8455782c63a22267c5f50a76075428444a98bea074c284444b8bee155a213c7b505f61dda1a4c1d30a5e1af21a1c5b70a86137a155c1f7040a148a133c26706920c44155880507ca203c2f8842706860d242cf82670afa0c343c9844b0eb236143d880e51b3d0aae15584278b26109c40743438692099c1888342884f0d24188826686930d2413383130f26109c29987cf03aa12a440283e504d617d42cf857d0e2a0e347af44a9891a109e2ce83490b3e099c2be83130f2612a4402880d07ca1f3c13585f50b3e15f421344a98f9e09ac2fa8c7b095a039c3fe8bed09520f8c40484cf0fe916762dd863a86931f3c2ce880f04d6167c13383030afa12341a488048b3b203c2c9c2670afa2034181826c85a7075416945578a9235fa29cc5431c9513a66298d44895312a41cd8cff1e7d0b4e30382d2899b14bc697435586aa0c9a225c3091e8d0abe0c786b90d5a0aba1fbc3e507c620aa165c0c9018509b62978d4684cf099c13682ab88ee3d82136c2ab04ce09b440783f704da203c40282ab04ce167c2be82cb069109b613682ab04ce10a617c86f087ef0c243c981e105f23952136c8050b7609b431c42cb85f20994720426d8556099c165826d05f23902136c7fd0b3e15f4132826d0f620ad471f8e8285970aac133857d0b6a164c3d882b5196a3cac404870d0f250aae16587cf0556203c183826b0b3e15f41a4c72f0b310d0e2dd863885972014246826685571f3c13582ab092e1b4c40482cb0ffa3cac7ab8793100a063c78084cc85970aac24b86d3101209ac2fa84e91b690aae1658805055612b47a58cb50f262024182818f09d62f245b481bf033d0b2e1f2826b05961c844048f010dde0d0c314862b0b6a15141a443438b3e12cc25a87fd1e521fd2165c26b0bea0b2c36988091e0213ac38c8db519ae1ff47958792859709ac2fa8617096612d430d87fd0b3a1fd2155c5f50b760fec23585570ff9099e29c82ab092e397440283e5101a14e42cf857d0b8603946bd82670f610aae29c880d0686203c2f7859f0afa34f440280f707ee0b2c6d787fd0e661fd41f184530e0631bc214875905561cc21fbc0f7094e0fdc2254539901a0d0c40785bb0c6a167c2be87cf04d60c1c3998539100a0f942e14539901a17bc07384a318e22b243fa838b0c0214e469b874f05a214222e1c5ef084f1cc47ae4343901a15f42dd8c370ffa0f8c37987cf0686125c7a785690bde363c79387730f622fcc722874686871ce44028c370ffa114c1f185bb07f611ac406859f0afa3424377873b1916109c36785b310120d0c3fa84b50b862f1239cc6f30f9e12b472e47038dde190c2be86008de709ac61b87fd07c620342f7857d0d9e16cc4048d6b0e9a1ca2367c5bb186e3d3c25a86ce8b3b3c542ce87028aaf09ac22983e30b3e15f42568bc50aae192c37987391ada170e15385c2986f16ec2da84b31e9d164e2c982f3186d36d62be83e31b693d9e25c84fb12293d9629082469ec7164c17e860c9ec312344024f5f89261faa2cec3e30afa16742d388089a73146c10b4bc79ac20522399c5bb07f611ac31a87fd08a62f1a367c5bb1eb60d222cec59d08a60f8c3678709084e34e43994f5d8e9a18021a4c57d0ffa20241a487f49eb718ec390489583762252266c71909991eee3dd87b6899f063c29b84ce9eb3059c2bb4f579eae347a63dcc7b1eaf039c28c8f4c8f770f643dd4f558b6a15da7a9c28b0aed3d4608284869e9f18ec3144f4d87de12942434f4b8a8e347e2da8d1e8b430d6c2db85411a5514d629a85a098ef31dc3964f49893634f27a3c53b18cd1cbe39787568297052c0a3803b00e93d165de8bb707fa291a7a1c103076d0136017804c9e830e0c23a425b8376096a642c5f90a8e3212701c0231c053cfe254873c9e7b12cc3144c7b894a31ea6c9c4ad062203dc6c94f3b8b6a12cc12f4d4984da0bc4685450185f609b40ed8501090a05ec6a44f398286187c0a24f3786263cd625a8ea89e53114c7944e7b9cf634aa782cc2f070e3c12685c30f1a1539162cf8e449e6714fc26e4db58b3a36d43994d7f8a4e053c6bf4f3187060cf2795c5b50a8e12cc7954f2786223c9a797c5b5088532661888c989e5b151c795c3130c59346e1f28d1a899f0d0c2674f298686109a793c0e51af53c9663e8f238a3a15da677c5b10b2209b46778d1298fb09bc63e4f2191b615da689c26d1a253c7e1bc864c9e3b078478dc30d05b13c662d784dc9e2f15842b485e89e2b12646684f138a420852767c52d1d9d066e0b1819a899b14b4275859b09993c4666180609e1f02240534f0b811239aa784c08901b91706275859b0b81333600a80171999312e1cd8c4a8a97161c1c686e90a12152c3a14f078b8e37d2370c06701050eae37083aa8e6715f43994e838afa3a0a780c57d1e011cce2ce87329e0b00942824f0389fa3b0a2d3c5a70e611c6e113871b09993c062cd872e82df09bc0b74efd8a7e16cc26f4ee987060cd20b7c1d902dd3b762888521043135b62ce8d6c9b0b167c6c24ed782f6086276ac31d07451c360c7870c9b5b00846d64ecf89d6153a765c30f03c20b620f3c1e707ee0b6a6c9c2dd0a36) (q (ReplayFast.packedGroup 6 0x147428a805d07a21ef219fc4bb1ee102362128dc8811712e43a2401d800e1dac3bf801d09760fcc19d83a507662104017804b0ca632c4032821d1c060a0a00ec4bb000e147419f851500ba0f443b5848f066e00a420a886709220fec6aa877f116222bc41c84b9097a0074412819d1ed900761b585811a8a10443a681b11d620074004808d01161b2c1a385a71de51dfe25d83851eba3aea3b5c0070a3a0cfc28a805d07a2159428f8573097a12ec0868d5501fa043c0848f6f008a0b6c3de833b066e124401483851e2a0064042876703d6049406081270c5a203c425802f0092374c75b476787f615cc25c84bd0302370c3b3876b117e3ac40ce88b48ed71e9447a88f903623ac23b3c83d10e221a40f987670efe0b8c3b547bd80ba03f428f851d008a3dbc25e84bb1e2a00641d285650a2a049406081270c5a371c425880e8f4b0a043b3c7a50f7a0b943b348ab8362193a448ce4b1229212e24f884a9107203c2b285710972311c226849e90eb0ef448548478b0235fa34ac571097615741c28e531d75167e6e9804888ff0dfc23f445589de202a003c00710ea040408488911156001c43a8115022623cc42384551d1d15f616787ce88ab07ac0f981f1117a162446f403788aa099c22c4007806e001a0bcc2230f4d00de48488eb014a06cc0d788df1f0a22f2003c0071106021c48488eb006e029c13c827f117a311415488cc806f2424475866f191a230c1548f7d1199001e48488eb0afa167c33786490d2a241445e827f1d46029c4488085000e05e401b884703e63b12482c9090b3e19bc05285730aba241413c829d014e02240828890920b24240528f8511be3a2c2a68906920706ec325c22f0e0d167e646857d86ce0ddc1b5890312090cb634586b10d1219ac0d7827f170a029c15d808d0116167c2be864d0c961c3c1964ec5820a23ca484cec511be3e244844ec59eae23347c588bd034a3b147c88c8f11553e2e0e38f8b097a3a340c08da704f207ac6ee88469f233e2c34a8f57119a22f40868847021e23cc0f98c0a9f173d5c4668f8b0c923b161b38ec49f1f106c61e4ec589720ddc46189050bc23b127c4c4b90a9a3e244834f8b83563e2c4834f8d835619227c5c4b912123e262ee84fa9f0f043c306490388fe240a7c2c5730aba1a6c14e8eae99f3021c67c45938b260952392c52d0e4939062b284b90aba39042f24f83897212f40dd819c9f0312f425d803b012600627bfc13b014539a673c8e689efb12e425e8f7b837e06727bcccc300bd3dde01786a29eeb330c3d34f73804e00a41604f6d9eda22b27b8c37d1eba35d2487c37906ee243a7b7c4bb0912122c19d4f6d913e13244584f6b8272092a7b4c3f31ebb123c19b44118b0210446a24f57897212f47334f4f8c1618da7a5c4910c6d3a1674288669e93245448484bf11893c8e28f85731e45162625e858897df12e40e58bee9ca7394c19b4f47908a0ea44794e879d0e21f279fc841114207bc44e4d879b0e1bf43a68bf29e7b06bc0d988b69e670ca420c447f897212ec21c836085bb11fc16e4f2988261e5a792cd7706013c8e23f82da9e43071476d8f1b870e0ed278ac5650ae215cc2b5855d021203f46784f01918a238c0f7884e9d4f2314478827f10f93a0e2b285710ae615ac2ae8125023e33c273cc4b91bc7008c6f1479787060fca3bcc797049e1de2725c54d11c51a6e25e82010b1307040c042839162153445041f584d216240e9817703ea1a6c1414e45800202a2720c5e7070e1d1232dc0990cb538fe2f38e2d870e13fa413c80b04ce209a70aca4b146e088c4d74deb871a0e3c3f34dd184ce202a6dbc45f0bc5166e2bc859a9b6b2f5c1de89ee9b5f0dfc1e64d93860a1e526c7c37f1bd210e400a835c81ef03dc6c985690aea363a6cfc02f1e21347e7a685191a3d307e37c845a8bf7007432686cb0cc6307c1a342278a6e089a1d0c4c10bf614741d08f208fbb17ec79184868c8b13042fd83ef094a16d47928f4c855f16a415743d7873a01bc1eb45958c8a2cc22c8c7dd0e8d141e1838dea8643138c26f83211c29089e18286ef031e1aec1134273838a06020f2c27303ca0b72279c49b0b46141a260c5910b290cb619684f30981363e73c862c9b0b142c1e64d7f9b663512668c117076d1bb65ca84bf1679096e03d822f04b50ffe19787290dda0ffa3eecbe10c2513a627487dc8b2b16543fd459184ce164262acc5519a10eae19783ab0e7134f62d28d3c9afb168c7a445918b22202a39ec4b50e7934661ab8d2a8b37166c2758d189adb1cb438287389a9b15141e64d478b6217a269bc109083134be04082629a13365c6f74cff8a5e1aba66bc4b50e7d332e0738dae998b05b413b4c9f81aa00ac1bf83ce99170fa422f8446845306ec0b48229033131ee2d6862c98df069464f4c53805e017a625c07b04c130de5cf8a3707fa2e52618c2f516d10a560448294980301fc1314bc981ca1ada5e2c36d18612da60f080e51e352b260728d14956b0bc405b85951aa120ae7168cc51a891ed6043864e8e8713a440747398b0e35f2399c5b51e791cbe2c38742895712ac625471982ce36da157c26b055e1bba38ac03f1da91c362d98f328b3b17fc2ce47038a7e16cc3a484de8de7008c6a646f180e63002377c26b199516660438dd089d30c1c27485988d9f) (ReplayFast.packedGroup 6 0x15a413782730bc920c6137818087430be4714439f873e0e82416cc471e5d1ede19480068a4b16343178524803f007c160479f948628e41528a228ebb06640de81bf0bc91d561978c9b0e71191e2d687211c7e179230ac3a9129914ee1d4893e89e707140e5829e85ab203c16a853b09120fa41f0848f0ffa13cc3e187b70a5e20e2279c58509e6201216ac6150b4a14ec2478489100a1fac24d8c6b0c8e1f3c17882d48c2b0fa43fe453b891212441f4848f07c215d44168831102e168c5ac838d0eaa15543ae86af0c2a14ec181879f1aee32aa5acc49b10611d564188755102d2c1e0f78c3895b30e1418f83388c6b075c31a4915838e070c108490f853609bc0cc47a388b21e8c05e478b86120c1c3c5465d9dee0ea432e490b811e037a484c24f0f191c163828d3b1a35241e06884131df524166618c52920710c425b490185f212520cdc1b90335167e777802f0b3d135626a8c088173171461d80b891e7017c4f548ef811e0372475cc0b05021a5c337885a91bf26340f78b468087010c1d1447b8bf23d5216acd430aea350416a80db060611ea42fc37710bd07de48181f68b2b17bc2ca44e984ce13a2468c58318a9170e2c085c28e273ca438943d789620f5a0fac2e103e90c8628c8320855f0c14157481b8112206a038c39d00e10bce26082f281ef0c4407b435587e20d52467c4c11aa11b6626086d8919b130471e429b89820a6a150c4c105410a76260829c8c0714b466a45f38982180a2a5c5f30a9523261c381c9194922fe6618ebc90b7021c05340058752193432b804b000a216a45ec4c1188922b6043842505123a62397c17b190516462c8860085bb147c16e472d8a1614441e847058e5a1c14397415f82be1daa14fc4c1053d229e6578036882f130420b8c4e91470dac1bb8994913f07c461c489d884a37ca449c36f1b351b6e19681508513199436d8061000a0d12067c1bd019e0a24160488583860a4472b8d9091070dc43244713882603441c1847508da17343888df507e20ce2378c3e90b621c4a1ebc5490b6e0d6c27186f107ae065c6408ced01821132440c37106f22f3a43bc5b10b1e36da198c373066121d62608271054101c60f18071008921ae1ec87da85e70bcc5fc486983c2090a433c02b193a07242f2485f884200dc3d18c3c90b70ea41b88d2290b3142c28d821890af1bbc64a8be690ab14841db4853860a3812426c27f15b11aa66fc817717fe1aa2425c43108d921265c5897f03e62cf2113c1d5044d1bae3758ba7050228fa375c27b0dd5210e28983b6907f14bc2a7483d8a5e394241cc38d0d5d20a64cf83a917a920961d48cb28fb32b6c1408b068f7b00bc2cf8c528f4b0d7c22646b7838e1774315cdab0a0913661be862a81e303c413a86b683ef07dc102822f078a225426c88ec8ed737846ea8ea28e0f31446c081988dd709fc5224695897a12ec6b8465b800a0cc200ecca90cd639140254007800e355400e464b9b2e1b8a314c0891195175e1b58c8c88230dbc64643f39dce02b200ec0070efe0fcc208865b07e618a40d5864b082200740d184bd1eae21ac42188b51d1a060413c81eb0bad18a632583f30346104400e84bd10f618a4746818104f207ac34a85d710991a5620883f30cb718a425e8da71eae231a325c3f308223a74314cf571169169e044864e88230fcc28f850d097212f40d18411036a06dc0d881ab11ae22e446481810d36309a208c1a3097212f447781a9033a23421f9c01d121e323a19fcdd10ff5022e305863a803b022c003801d01fa04340848f6f082200a42b285150a3e12f425d85a7003204a4091812b00da338431687071106233c44282ad12010076045801d000e159428a851d0a3e15cc07e810d021e3dbc19f8853008a215c16d8f1510b60f446398125024e030442c885f0c5a0b3c40e83bb0fb10a0e0478e9081170fcc00e800710aa0a0c1c2808b0c5217745f74629800e007442a864b05060e1425c84ff037e071444f889d1d021e9422783770d2a18a4637464b89760a0c20a8eba85070a0c3258903113e01ec32d8f81097a12ec3758841006a00640488881055a0aa445388a30466384a375c88911620de444e81b1097600c43248ca90dd6105419d465b91620de4433876b10820a0c325889d116206c425d8649195219ac32d88890dc61ef46ed465b9206227c32d8881055a04d445347bd87f60e9419d47a59aaa22ba3b5c4bb097a00d400c808510ce22c41bc864b113a06c41d98b590675192e458864b114606dc1bc84bd09760a0c7c28da70b12105442081eb06760e94663464b91620de425e84bb03863a3474e818104f20a3c433864b0766369c19d88a107f620a40da82948c9707ac1bc851f0a1a210410b8ddd1f1a192c44f47678cb21bea314c4bd03d609cc79f43f3800e35541f945a78ae215cc41f812301450fce003877f07e5104625d8f6887e7339422a8914803b001c00e83f3000e12e41dc8c47077e21d402e810d024e3c521f9c4b90772311c1de88ac803b001c00e83f3115a12ec1be83371aea12e439a8c4700ba145428e83d3087e22041d983a507f6210465984150cae18a443343f3800e1dfc084810d00ba0cfc43b851d0a2a0f4425d8849005e0fcc19b8029070603f40878ceb11263c8c042833b07f612446ed87670cde07ac32c804887e7))) (q (q (ReplayFast.packedGroup 6 0xa5c19480070c6e18ec2e385f919b5000e5728a7312c606b40f780030f6935fe796807497570dd43204ba78bbe18ea4e1ca731622270c4b181f1170700bc6704b6b91b600640b182a096c731ec31d4a5386f60dbc52949ad935a00bc49e42ed93fe27e452d8a5705da26ba560c16f00a6320a534ca611aee2a8210fc54d043d289e25e857303020a7a4e8c5f912c30f5406149438ee6093c3c948838bd20fec420876910af0f5429c4769928625841ba87b48d6b026406144e186f63aca26ec4dd189a1382110c4c1119a35e42b4853914fd087e10f8221161a0fec05b8a3f044709e41f94221844206cc11182fd043e02dc13c83fb0ed2284c6f786710d6a0aec2dd863b165d1da63b480871cd51da60d981510d161ac415d85bb0ed11a8e10e823d0f4e270a110c1b304460bf410f827907f6088405686710cd61ad434482bb0b7618ec0a88b2e8443087c1118ab5016e27dc50986a31106289c08289fd054a088452447698c762982110c0b704411a8e05b81b305f60bf416f82790516287408289fd022e24f4583803103de195c35184270ed21ac442b82ba910702dc111829f05f633f2110c13b044226b2111c21f016e09e41fd8223161a0fcc51f4223843e02dc1fd8223110627446f782a90cd63b9457849d18552289a441c21f036635e42b488cd016e130413c83fb09221a9c31d85e908d2102c22f80c313ee2a6405687438cd6220a353cc130bff0fcc53045398bd211a422f80c2844308847ba4223843e06cc05b829904f20fec3a48491044614e46f786710d6a0aec2dd863b010e39ac6094539843a02dc50985ff020614e44fe823d1eea26b22ffca45043a06cc49e81f10b25088e6bc80b7053231342b481b9036609bc4668ab504f20fec11180ad0ce21ad415d85bb09220d4c31d8c5b0c4d0d4e3a187ce844731342b48c0909ba15d405b89f71bd2359c24784d8843f087c111810f016e28fc1fd8ba706a60434547898503e23384017803113be04745604223821e088c10f80b70532302408685ff07f602dc3a4821d021a08f43538def0ce21ad40d9824d04f20aec2dd80fd092218ec40e899f1bde19bc32c87b507ba1b8a353c1b3148a24f44d681f11eed17fe0d980b704f20fec07e85391bde19a4338867f0d6a124415d85bb1eb617fa29cc2a71491088e10f8223021e14e2319c94b187229a229cc3fb016e14e413c80ad0cde1a9c0d9829906a61d24549821d191a372c086894a8a7304944fb42238366087c11183fb04f202b433886c50d6a0aec08785388bff16ec3a18633133e2b540188f088a7316ec05b827905320d4c6048a930a7229fc39045398b761d0c17585ff0c662a82111c0b713ee292409189ad04460d4c17d810b127a1ef40f78cfd14390d4e06388cd0532030c0dc8c090e92056c29c83530055087e10f89d116c60fec05b8a3f1bde19a465882ad1756047c0948ac11706277a559c03119c127461fd821f13a237bc33886b5049a069c13c82bb05522dcc2dd8a7e93a302dc51382a9043f02dc10f8a3f13ee02dc51382a5024a292210fc27907f627445478b631afe087c09189df02362b0404487a713cb377c05549d1849a069c13c83fb015a19a43388cb10d6a0aec2dd89d113ca2a8453fc4910c7527960928b6b0246046c4f28b83158d27461528a7f0246046c4e88179156535fe5d58125151d2fe650987b514e51f265fc87c88c831ed432083fb0cea3e3c2364d7788e611d420d83fb1bb135c61bf8439019611ca6a8c0d51df5351643187bd10a105d61b881749a8700c418c865c9a83143428e83b69a770ef404b86671a0d2d762608b57851a15da0d3cb5d16ae06d40d38b6296af2d745ab81ab16f52d760d481b703662d725b2cb65034e2df2691c1ab036e2baa68dcaf103522c32684c371005e19722fdc3bd06d617ea672c0cb0dc9256e0db8f1e88e306bc23847db845e06ec0cc42e99e1e0b3c33886c505d11e6e4ad89430552257a157c8210fb60abc3cd4cbb99760ff400080090cb9271e0f989c6915b0dac4564a7d834e06cc53e4ce19a12012266ac50b0c4922b61e088ac998718bc2d6858d19861896312812d0c4d27ae4ee83bd1731237e6da83bf077627aa424c1af03662cf20f6c84903da237a661c50b1f0d32ae5f681390e4131b663c8c6c85cb14bc17246bd89823d4a172c1d305ca1af264ec08f06ee0a0c3d1c2670f451026204849507f20c94089831f076d0f160fc820907890d1e1de80970cce0d1a020c03b0082091a3afc75f1c8508c60b18231070a33f41558c791d99326e1ae8d3307d6106264ac423010e115a639c0d508d9243e3a481bf121d1e762a4879c84ef003c13b4a4382d606723c1ccf314860d823c0c7810f0510de21b841898d738d40154b5186ee116a5a6c07b005529ee53d89cf15622d341768b5098ab290451482a913f109de0068276988f06fc015479d80e634320b3c16703091aa613482e10d5114b629985310a5a1e723c0c49b0f01309e61f8c0b89b21bc25fcc7c309361f025f7c3d90f352f9e25b812b0e59130e2c384c28efb0f643be486b90d61f5a40ecabf0a9a2b523d0c78b0fca0c143d0449f903a127a5e7cb1b170b12fc58a4b5988163cc2521c015002e09da2e4c3f90b9128e6014802508d9127e24f88329447292413f8baa9073130405b8d790532) (ReplayFast.packedGroup 6 0xbec150817b084e0464266c0e31905109e034807106a615d405b82e505f60a840018067099a109c3a48ac089e7259450a8ce114e90b9624784cd00e2019c17284cd00d201c400185cb0db5133616a835283ff12dc24f81fe886f1c7c27f44278b96173a1a9c06900e2000c2f08d6709220ca42728847101907fe5eb8a5f153e2f6c1b58c9480e301a400181cb0c5501a6038840100d2043c0ff4255966216046d9423f8a2e0ed20ffc06905f62ad403380b704f20fec0ff823f0b76095424782e599ae0a0a12ac779062a1e2c5d684c7149508fe034806709220bec0ff800300e20e1c55a80b7091e0b7c11f82550ad21cf41414255898213cc6078502847f33d43bc878b05ca15e426641ff80d20bec0018071070e2ad40338491016e09e41fd848f022e08fc23485ed04aa0d4c13880c303fe06fc21b8c5483ff09340ff4353870e13cc6fb84fe847f08fc2b485cf06a60b9640788130eea0b943e9425590fe0fcc459423f870e13cc28240d989f6150c06c4069800601c41c380b7053207140ac842700ce08fc2f6807108d216ec00180b7053207140b888cd070e2ad424884e504f20fec38381eb09fe1e6408c848f19560c540618255005601a44844255849a09542f982510ef638523ccc00300e20e1c05b8299038a1c1c11f84690efb015c015470780ce20e411f46db80ce173a12ac2550be72904548898717062782213c23f1af201c42348003016e0a641378387049a109a1a3c49f068d131e0d9877a886f1f844168a7d191e29d2213c1c5030200ac0ac80570dc10d1e5e98bd713de267418c8d08847f000c03880b7053207141c3850483ff1b84015407180ce000c05b84c100e2179c21b8569091e0a7c6bc84f305f61d7a038c06700e215d46bc82fb05aa250c2b385ce80e3000c05b8d671b4a0a6417d8943016e000c0338491156a12242478d670efe369414c82fb022e043c0828071053e15a42e740718a561f8c4a180710a8613ea038cda5053e15bc1c2807109f603662b4838511b60c6c69684e280e309340f18071131608fc1238083188e036405f813f093e2ec45968a5f0db62d4a033c0030f32000c03382fd043e07fa11dc975190507fe03381ff0516000c05b82fd09ca17cc40641ff80ce0bf400184e5016e09e414f85751ace0ca421380b7053e15cc2ba848f00ce0bec17e80031ace250c1a3852b0e0e17e42a383851d9a148c26c81bf0346043c2b481ff09ca093413c83fb098e08ec3168f35027a24243f081ef0efa20b405689490bae19ba3becc8f1251131e1898240868f019c05b829f0aea000c6b383850652041424785730ad21c1c2fc82fb05fa07fc13c83fb0a8e136419b8ecd09fe14ac27183170a46131c11c8346884f211c213477b9c4e0aea1a3c4e5170e0d1c423877d0ef50d1e12989090fc207bc7128927126e0d1c48c498b83c633ec122470780ce0bf431b40678006124410f8003016e0a646bc8575091e12440e2826f0ad207fc1268d67070a1d7c26c84ff131618dc38f853f076a019c189870693170e1427f84d9005618dc38f8159113d24263db86a587b21fd212ac1b30d4a095244fc11901b204cc79641ff800607fc3ccc5dd14fd16765f7879880a3014446d428385060bae3be876c8507093c5f7890883e3124410f81f083ff045c001849103fe087e2ed863a83ff000c0f8c0b7053235e42ba848f092215bc0e285731ace0e143af8ecd09fe07fc10785230a7e18da001c24d016e0fec10f898b000620744d6854d04f2267c5308089015619bc32c8c39113e07bc5aa828f1781000e2a68003043e262c05b827907f626b4248810f174e18ec2dd89c305d602b433786710ce6196436286dd03e2021c141859d16a230e456847b790561fb2319c4c11ace1edc2bb41f18c662a4c0f8894a85d724f452289fd14b20bac44f49c3892218dc2fc863b0b5a0af45d380d313861afc6b380c302b6049c1be86f09387034c73a437d86fa00aa4d6c10d0005262e07e8002905b1f843da82530ee51f861ee87ea8b3b262c4cc82ef0b3a2d42141c2531d6226640f88bba8007000c05b83fb04f20a0a3b3c2fd0c751a9e5218c0905411a8e2fc80c30c3238c2001c003043e17fe2488ba6800702dc13c83fb00060a0e2a686a680071244141821f016e000c08c828f0c7616ec13c83fb0a9a1a8c056866f0ce6196436e8b5113322b445838b4e8007087c24886370bfe0a0c05b81050ece2ca42a684c104f20fec50989c317f2000c01d8c1d050e30240b18c83181d1d9e13c83fb0a9a0fcc52289f714b224f40f8837702ae323c3448e231952106c211842100923ad452a8a5d135a225c52745ff8a9a087c141849105d2304c05b827907f617fa174c0c9016e18dc2fc82e902320a1431d85ad0d7e030c6c587b7187d1afe26082970f6e38c2351c9fd14b224f450e8b0705d70ddc3b3845a85d3032435a813107d212bc6b38133196a20b2141c24d016e09e40818283182620742a68f0b14c10a0e2a681030912087c05b83fb0922123c08b86370506336c1f48d670966136479742838c6e09e414180ad0cd232c41f98b1116522aac5fc81ad183a094c57282e90e921a8c58d428384f2291450989fd13ee29641bb828302a21084344868b14ba1afc37c861f16a235ec52482cf0fc21f5c5f282ea99b7124406480c304e2)) (q (ReplayFast.packedGroup 6 0x68c0dc8949044228d43ba8a30844316ec13c897a840701a4464840b092201a408780b71af215a44168203010209842e7826303d6233455a80fd021a123c244827901aa0204372897107f608844ff893f14a2350c52b422181aa0204372897107f6329422e80c3044204ac0948073093e21ac5698bbf059e2f2a110c5f3015a19bc32c8c8d036e109a101c63b08ce3292034c40b0922000c05b827907f608845d38dfd0406255c1fd80b7000601a41108dfd09222e9c1018a3704f202b4335805705de2e8c4da8b5e85df035c0de8c1908ce0b22101c06905f602dc101882d081608846fe8491174e035c20083fb05921734177887f12be21f476844f390a2213c76842ef84f237f4056866f0cb219ac5d381eb05de109e4cf8eb517a90bbe1bc84f10c91080e05b806905f620b41108491174e035c260805704060a842b482c908ce219a110c40b00d20bec0f5848f0922000c05b827907f635e414c856902fa08842728387043e141467182ef084e13cc1f98a3689e72bec502883b12b9109e1c3877c85df05c40f58203169a0bbc528853b0f6d0bbe056866f0cb20bbc75a8049005e279a177c0ad0ce21b144c6882b05dd088e4e28965005e13ca110c40b000602dc13c83fb0442088c51b80ad17462df45ca866f036e30b2111c22100d20bec05b829902fa102c24880030c76119c234877d0445088603482fb016e0a646bc85690ade233420581eb091e1244260827907f6080c11088ab07e61e62110c63b0a7205c41fd822107e624942138a3f14760de449bc4f10009109e1a18371075200140db87b68687293c1bc81b7191d08861fd8c250e0e02b4213866f0cb23ad45908a71126e2c22034c22101ae01a40e58b1c80d312441108ba70686102c00180b704f20fec0348957946e02b433786d10cb225fc32dcba3172a0de41d4865b1ded01a6081806884430d0c1108491043e235249acabf12fe0b1c5ca48d5800602dc13c83fb078728dc1f98b0484430d0c2058003016e0884111c3fb0786088c3bcca35125a28ac3bc8a3087872bec6128c35000a2572110c3430816000c05b8279022e040c1e18221146e3c2c40e4221822e040c2478db9092218dc1108f3887872bec57a8a0515ee30d4552874310350d0e1a18263126a0f0c2f08dac878724d41a18c010786098c69288d512ae02dc2488ba710fe102c20084c112de0a1c4afca6114a212fc50f48d589222e9c05b827907f602b4337866b12be23544ab840b0802124405b89ac91ab15bc1508cfd122e23544dac3791f1926b6260896f0cd232c45d3825d043a0a1c62989e713e212fc4e7495f92ae12445d388510816100405b84c112be25be15085890aed257e1438993133e25bc0d88c2c92af17346d64935868602dc1e18d79106320c414c492f92ca20944e248ab984a2cbc587896511562c8a492c92f126a24f4441c1b706ea323a412c0ad0fc719a43378cb10cb21f8c6e6442792c6257c0db888287870d0c6928c0104ba124405b8105078612445d38105043a102c05b892509222e9c082840b084d0f0e6928c0104ba087420583c3043e2094492c9ff127e26bc52887a71ba60b1a412c21f043a109e13c83fb015a19a43378cb10cb2109c3d389e7058e2492213c957137a209456543c39a4a300427e840b07f6289c21383c30f3329045308a51127e1de60db877586ea0012383cc25140e24a450988ab1419109e692825d043a09e41fd842707e62ab404480ab0cd232c43d389c4884f289c69284fd078718ec31b845f13a226b21a9c3c30e190d0e12e821d09fa102c2478491016e130413c83fb0052068c0e4882d038e07040dd8427022e04142b785690ae609c429587070bca11cc1a18353045616f467389710eea24fc4ff8a510a761bda3bac79907e62c8c0ba8aac86a70d4c50a893f120a26ba1a9c1a30ef237a43ba879900620d4a383c491091e102c0e4852b016e109c13885730ad215bc41681050376071c0d1825d04f20fec31d86370e0e16ec22f8efd135a08cc11585bd17be26d44f281530d161a3435882bb0bae28f24f2ca0b140e0a9c4f949b587e62c7c2d38a6315460aa455349ad9e7218da4c5c6370c7616b479a497b8ef62dec3158a8292f324b44bd8947192a25e24bacaaf157a348455d42af8cb2012c1ec82ae92e30de41b58bd8929325fc4a38971174e0aa44b94937836e1ed248cc813015923ce4a7891d125a25e4044803313ca3ada455c1b7000920e64ee8dc712fd20b60e081c70531204e334866f1962196477787e387b232ca3e9c4c1057a17a21a9cab1159e0d4c56a4799933e25bc1a989968ef300940148a6918aa068c01280291aee29ac1bc85a68bf725f43158946899313242fd4775815a19a43378cb10bae23ca3b3ca6b136a025c54e473d9aee29d2383c4c10a721d9a36dcb0314de18ae1bc87b48a2f021c1bc88aa8a1f01dc015437b87e628d45198a1706f6140e0d88c48884f07040e3829e86a702b4449866e85cb288451582a5145d01c651b8a8912fe338401789dc80d32c14033ca370c522afa001c4c1049a000c0338069039601c42e585e106a60b9417d848f021a0844143817b084e1d2411f83eb07da0b5466a8e3a847f359c319838509b208fa213c0fd021a075c10b850d0a1e14442bb8c8305aa01140948ef886a702dc1a9857505ca) (ReplayFast.packedGroup 6 0x13c471240998132380c247823b04ba0cdc00a81eb1b2a036405b825b034a071c03484c104f20fec16480c90e92178c11185ad1c3e13ca04cc0d9016e096c11d828f023206940e383b50132032606482c910ee030a1dac21d0652001c20380d9016e096c11d828f023207ec0d281c700d2123c24484c104f20fec1da83470aee09e410e83470652001c0e38f03059207ac01384d91d9a25c415585470a8616e420d84e1127e1ef44d744e19c4a16642788aa0876b13041fd85bb10ee178c2d685af0d4e1cd40ff8b870a920f3c2908f6a847707ec0d2825b00d2123c24480b709820a8417d823b0832159c2f18f028477071c131802309fa08ec78188770186005419b423b838e098c011825d098208ec781434790fe2144412886284770fec2dd88770bc616b42d7873503fe3b345c341fb81b2069412d81c700d2123c24480b707f615bc2b485730aea0a1413782871ace04640fd838505da0afc1a3823b0d6a04cc605434784ba066442c823485db071c282423b8b7615a42e784d90aea15a422481ff0b7a2e1a11ac38509b20ed20fdc1c70982178c78182c903d6216476e80c91d923654111852309b2112439685cf093e12dc4f7899d1b6a367a06cc1a504b6071c034848f091202dc13c83fb0206328c03f8c0118ba13240f5805303f6082c2b785690ae615d46b38235070a036465f85bb057e0df4623844904760ee476a81ff0a8e148a11dca7b05da02b4334866f196219d434b87671b52021c5b88ea516d908d62b985690ade071c600820b03f6317426085e30592009c0648ecd0a4608d40a141a584b6071c0348491016e18ec31b85c70bf2069431984c9068e0a3c08c823b1a4a00ec397423b816e0694264825b068e0a3c08c84910c6e17e431d85c700d218cc11d84cd84ba05ec266423b816e0694264825b068e0a3c08c84910c6e17e431d85c700d218cc1f483eb0bba071c260854709c208ec131802319e60f1c64d81971882262a270c3ed09bb151c38686a70626092a11dc571040a05ec11d43ed83be075c0c04347816e069426484910c6e17e412d863b0b8e01a431983ed07d2101c1f585dd0b76071c24784c104f20fec15082fb020a09741318d250a560874011822909ba13841a38a0d0632283a26ec0ad0cb619cc36e866f0cb22d4429d81b117a22b441638998845333cc1e38c9b032e08a46d044c9822e328c15041a584b6124431d85c70c6e071c03480b70aea0a141438d67099204640d28d25026a04dc42c862c834b124412d8069091e071c31b863b0bba15d46b384c9050a02dc143826f0b760fec0d284dd0ce20874270c6bf09c119c613c825d033207ac26c86710d7f32bc5a8467194b2289450d8a5318dd138649c8905135513765948a01125228244d18a1303e600bc0d8885c834b096c0e384910c761774034828704de09e41fd81a503320fcc26e41a5891e096c0e384910c6e18ec2ee80690aea359c2648287050a16ec05b827907f6087426c870d0d4e02b432d86730dba2d44270853b034a2dba32dc0ad0ce61b743378b510bae27a43f189948a7725a43f189ca89c306c40d58b3289bb2ca456b8e24899315cc2fc8c0118ba014c0fd820b0a8e148c18e88da84b7130405b825b091e043c6bc857500d2359c2b985690ade0a64466882d01021224248827907f634bc1308205043a136426e85e71b4a34d44b886a70cb608ac71289af14ae29842648a28845715cc2b7822b0b7a1c5226ec63b0c6e17a42a3838504620ed212dc0b70a7601a426082790ce2096c4168d79053204642b485750bce359c6d286bf09ba296c52084e114c11afe2b9856f00f6349401d8261040a236c18e822a89c306dc27044dd8ce2130403483fb04f202dc29d825b1af215a42f385751ace0a646d280ad0cde1964416848f0d7e323426c84dd0cb71a9c2788b7303522eca12dc0690ce202dc29d827907f60bec082825d0cb6349412d8233034607243628a4114520a9452546c587e62ab459482948cb7097410e86c5142a196c4d746c584ba087413c83fb07e624ba35fc37707ba27b4659899a8ce301a42478491016e130431d86370bf216b42f486711af2233414c85730aea359c1c282310e8a13646ab467180d21304248863b0c6e16b42f481c905f609742a384fd1a4a04142fc8f390d7e0c4c3258c7a8cb73dd44d08905124d192e25980c28a77045c65182988a7322845028b031da2306c36d44f387e624fc4d78a4b145208943de4427805e3af21a3c929141a34244d142ef9a46346a101c8e711c615da0dcc973125a25f44bb8947036e2eaa034c0690372080c0e585e11aa5080e101849103722e9c03480fd021a102c00180b704f20fec51b897f103a0224055866f0cb21b4432d4203892206e4034810d021e102c2008489016e20b41018d5284430b3c435420381aa2e9c040882d04c6098410e81eb0dca0fec22f84670b9a2d342e7820309e61ef443088631da1080e0eb8edd04322e1c5f38346837301a407e810d021e102c00180b7040606e45c58b7d172a28dc4bf8abf10360ea432541b9840601a40878d7904de15a446680fd021a102c2488003016e130413c83fb0c76087c23385390372109c0f58779015a0884337865905de30e475a8ab885df0bbc603442783020a62177c97d036e17ea110c0d5005506e631d821f0532))))) (q (q (q (ReplayFast.packedGroup 6 0x12451689fb02523c9c4c58221145d0126248863b016e010c020807901fa04342d685bb0bf20024034848f000609e41fd80ad0cde017c15882bf057a1774094802b1e4e04ac4c5862d19163cb4369851500ea347401680510712101c768865910d601241578975059e07cc59c405f87f609e4001800900d202b407e810d021e16b42dd848f016e13046bc82990bd215d40e28d670ebe390c0f5831b00a219cc36e866f0cb230e45a88aba8087124431d83fb04f2000c0048069016e16ec02180ad0ce61b741f98b5115fd010e51986bf140901060218041021a002400180b704f20fec51b89dd123225fa021c041021e01a424880b709823d2c02180c7138635e414c85690aea18ec2f48d6702b607146484051914625e2021c4910c7616b42dd85f9008203f4086810f001201a42478003016e0fec02885dd008621b4519892d146a0ddc49b8a31080e3b442818a168087000c0048041021a124431d848f00d2043c07e80510bba0fec13c8003001202b43378659008216b42fc80fd021a010c203805f123a26dc16389d480bf0fec13c8003001202b4020810d102617ec278897c80870fec00180090082043407e810f00d218cc02f8287123a26c44db80431565017e15e82bf008202dc07e810d001201a4001827907f6359c0ad837d123223ca028c0b70b5a130413c83fb0bd235e414c857504de07146b383851c861d7c18b831b03d613fc479871f0a7e08746c087bd0c3e27644eb8bc513b5010e4e389d2808302dc001800904f20fec1e184c100d202dc021841905aa0fa41f58575052e000c004849104f20fec31d85bb00a2177415f805f054202ac08c80c916d61d24626802d0082087430f8099140a028c05640c9972203244968a31144228d40d58004819302b433786730dba2d445ce8b5b03563232055c0c302063ce202fc49100a201a40218297098202dc20c83e90c760afc06182d5020a3ce2028c491098201a405b8043083215d400480031af2045c31d85bb04f20fec02886bf07e628ca028c05f12b9010e0018009016e09e41fd83c30012010c0418329000e101c0348491016e130431d86370b5a17e42bb8051015603242ee8385121e227c62340c98b5a3c5c3e982bf06fa1c3435340ab80a20ca400384070982124431b85f90c7616b42bb826f00860024034848f000602dc0558241019217741c282991c86071418d84368193002400184910912123c0348407008601440558241016e04641948007098218dc2fc863b0b5a15dc13786d901063c5c1748ed10422262c0a580e31daa186c0f4852b0a4502ae05b86370c76187405585dd0532071411a40ab816e0ca400384c10bf216b42bb85bb04f20fec78b82e91da20dec29c40518652001c20384c1092218dc2fc863b0b5a15dc13785bb0012010c0018069016e09e41fd8105050a3c5c02881bf1ef6135c0cc821d11e6017c48286bf13b1028e4ae87e3137d014605b8003001201441948007080e124431b84c10bf218ec2d68577050a0b941fd8279091e010c08284d9015a19ac34488f302a2017a028c329000e101c26084910c6e17e431d85ad0aee01a41428f1704de01440df8c5a80a3124431b861d0c3e123c1948007080e13042fc863b0b5a15dc03482851e2e041413880b71e720144012823481331afc5cd88bf13b1017e5028919137d014661380c28087040c08b8329000e101c0348491098218ec31b85f90b5a15dc0218051092218ec03481170c6e16b402182bf0652001c20384c10bf215dc13881030286192c0a44051857e0af4138861f028a0b2c378837d06360142021c4c103e217a201dc86b08aa2b545e682cf1781002612d81c700d202dc01d80fd0102034c697826100122d34091806d045e05bc6418d670666006446d80a28013096c0e3803b1a5e020413081d7043a07ac07e8dfb021a043c034848f092202dc260827907f6026420c82970ada15d42b383eb07d20b5415085cf1e6e0c4c102817b1386010c35b8c83045200b41b380c900be1ef402486570cda21ac32e8009015626844d282cf134d017e43580d900be198c33680ad124e24c4167893281b3246c48f82cf1241032643580c90f7a26cc67089a8819325444c482cf131d026612d81c7007634bc040826103ae08740f580d3021a043c0348489092202dc194840706fa001c02180d91922130404c80c881b3071c6a981c71a5e020413081d7043a07ac2d885ad0b5e1a9c06c849f096e27bc3de899c81b3316409683ce819335142bb4099898215a42f182c8808702dc31d86370bba137201dc25b038e01a42478489016e069404c807b1a4a098417d822f02de036408c803b1906359c0e3807b04c208dc117823509b20ca40038d2502de00ec6418233098209e41fd80c9050e07ec2b182ab063a01cc02141fb8aee21fc48b8971066d03260b7803b19060fec15088751dba15a406481370c4e11241e6849f03fe13bc5ee40d9845e123c24480b70992082c560822b1acd026606c81a504b6071c034848f016e13040fd80990476097470182fb0542046468b850502f616bc3ae823f19560b5211dc09903f603640d2825b00d202dc260827907f608741a3823b0832159c2e782d484771304203877f070a15dc2e582ec813303640d2825b00d202dc260823b051e046404c84190ace0b542e784cc866f) (q (ReplayFast.packedGroup 6 0x15141e98c81060236f44a180628217001422f84670b8a3aa409482850bb63bf479687490a8a13740858e0107a51376002810f0421135e2888f12899b001453f85c51986163c04d84cd1e5a000c26e831109ad1376316851b1caa18b428a8f2d02b617e4001840101fa15dc0a6827700e9136653f85c51e5a0014661846708be176c0ad80d5015a097477e84d91d5204a414244d999323cb400184d7891e0bb2266c10f0009132627387d084f72cec5c4827b16f510660148c9f02523aa21f5c063078715341f5409b8832001409381250bf229fc2c785c518f6145442b407f9d2611ca002c5ff000600141e18435013611242c780cb05ba04cc30b861f188a30ac317807f1dfa04f425a84ad000606145f58c45048210de0b8848f0a5a1eec435880d05c610da04dc00501960f0c21a809b05bb176c706409b881e00141e186170c36187c53f862f0b1e10d406585f9000604f425a84ad1b1e030c386809b1c62143428f82dd091e0df408b8301042a09347c1824b06f5115e141837b90d61eec296837b05c62032224c0cb08e600a46158182886f0dec2a689088833124410f43c3878629fa04cc0991402281c13d8a08880f28144268af487d71bac5a243c3800a17141e183ea86f71eec2ce886b03aa20341bd874f0e16153c2ca84e71bd6201a1f5cc7b0196117c2c785f907d3145471943c38c5e117c2c780050196000c30e86a30a3a11fc24783cd076b0c4c1c4c31105db0bb42ce437d90ca1eea1bdc5850c090cde19b84eb10420f6440a420184020972105c1831bda082a1b0cb8515bd06e61b081b9036606b453b436182a21a243358def037206cc0d68a1885ab0e1c2828b81004a0b52124c4fd04910d1e0d1819f034d0d0e2c987cb0f5238143f6416f83f605ba19bc86b0f7615fc2df87410e761c2c3218ecf1c7220d2124c249192611ca199c3cf06fe0a1218ec00711c212fc45b42ed85ca0f643fc87ab10a61f32174c54d16350b963c687ed0f96214c3d442d586fe2fc2164c36b11010afe15382ad15d50abe25a8d60855700cc78842978976333201ac077006a35fa115c22b16f106e60a986890d1a19ac2eb81b91bde30b452641b982a61a2433581b913e908d611a8a6e852b30b46ff8ae0850f2bd453782a915d10a162a283d3079e0e641b0425b82a61a2c346864d0bae2202002c00514fd08fe2a38d0c8373376c1f98a6704fe299206cc76319e90026126854d03e229cc1538b1a800b000c2ed85df0012102c0dc81fb01b200120fdc1b5035a06cc0fd40d98bb6323c1b880d8846f060c00b8163078d036611b83fb1dbe036211dc54d129508de2a68a9881b3103c06c422b8a9a2eba06cc54d149d001620585db184a176c2ef80d9081606e40048229000a08aa11ac54d14e5001661a83fb000908ae2a689628453153459041b9881e102c00485df0bb6000c1fd81b914562de45418b7b1bde0dd433787b51b3607fc59a41b98012036420580030bb6177c0b7846708d20fec0f981b904521de20b7c1ff02dd08a63da8005150d036608980d88443059c0c2820b897a15da0ffcc45034d07ce1b88379172505be0d781b71675036620580090b8a177c2ed858f0b76000c1fd80d903e605bc2a68a8f175e021c1b8864f035a07ee0d38c45168505be2fc83fb15062de40fd88d7010e0dc4200864f0aee068c6f640d983fe036410581b30a9a05bc527420b946a220c51840d987f6123c08b80d90fc2082c0d9877b0f6a09f4549420b971209f41f941ff87f630d461281ff040b28142a68a1283ff2fe42a686da83f72a0c59a851716f507ce515854d147d07c657a854d161903662a68379036e1ed4542827d0ef501260d7804880ff17e420080d880bf139c3d9404984fe1dea020c5f90aee32146628522801318bc23485c50bbe119c2ed858f0bf2000c1fd840f0802102c06c805f001201040d18051169a01fc0248def03e206c44e4881312cd07c64ef8813130906965d781b1168101fe0d781b7056625b448c89cc80830fec0208371000a01fc4a284bf129501fe3da893d097e24aa020c48f191e0f741bc8847102d002600185f90802102c06c840f091e0fec08b807f001201040b78a3b175e18ac5464041808205be1b88c8e80831f841a187b50082389202fc3fb184a017c0d2816f161a06c456d41a5984a2fe438387690f6a069202fc11700fe0024056805f13e6280c1548a06834b0014538416f835e06dc57240d99d5e07047ac818281932f3c56f40ad837600aa055cd9d12b1017e04c805e814730941bc836b1bce2c9204cc7d904fa09fc56e405f87f602b433587b517f23e34536405180a228fc0d88a1880a306bc0db8a1c80932a3c0d88a7680872d0c13e8b44808309f413f8a788013068c0154003800601040918051000601040918042800701040048069091e000c05b83fb0092017c087810d01fa026416a8d6701562e7c51b8a8912fe2afc1bb80310f6a33840d181eb014607b2055c5bb173e28dc5448377010e325422b8b990836108444b8ba081330fec13c8003001201a405b80410092017c07e848f021e043404c8b9f146e2a244bf8abf06ee02b401882950cde33840d1865903d607b477b8b950147202c3af84f517450266094812b1ae5017e024805180122352024cf4b008200242478491000602dc021810f01fa) (ReplayFast.packedGroup 6 0x3fc083831f03ce187410780d10dca17442e283cd079e144428e803907323a7c05c8c3b1a7e0062107c03505de024479c41e781fe17e463d8ea90a2a00d461d82ee814300146018a390c5e17442e285df0bb601ac05385f9089e014c1be84b91a6214fc3868efd063e1b4c1a9843706ae079c0508b6b046e380409a83d283cf17e424a81e71cda0e6c11e820f05ca20343fe83ff0ff510de0028a390bb60df477e831f0da61c34770801718b50df60358103063e01ac002862f0ba217142ef80a70bf2043424a81e7086e18741be839b041e36bc3c18d4c86fb001403585d1063e029c2ef85c5021a10dc51c8035028a032c0618195002623340c1837c886f17140358ea9081300d40a4434390ca1eb218fc00509b90bbe0618144841f0a7414c8573041d01ae05380050bf211ac2e285d100d6241c1778529076e147476e8397072602e461d817b00310bbe002846b18060bbc2e28a39063e029c1778005180628e4235832518f601ac06886e50686176c386862f042205c4361890880d7001423582ef180628e42e2806b063f3cb4130406b814e001423582ef180628e41928c7b0812133408c85290ba217142ef85db0bf21c041e182850ea607740ec819501420edc09a8c5b070601ac0d38019063e10dc14b44cd8a5228e46018d51076e0c4c13082848813001423582ef014e18bc2e285df08120464241c0e7092910ae1028cf9046910262358c0314720c9463d8c73023e1064189825f04c2125414284870aea0a741764353845a09821a1c3cf1a9a3a7c14243258a8e098413d42ef800a11ac31782ef000a11ac31785d10c2e029c2fc83250172241c61d84e10a52122c1db840916ae3b72192c00508d618bc2e885df0bb628e4601861b0c2e187c05384ad092a14a41a1811908560edc29082851dba0d4c1308137064910ae24a8343026614a42fc8a3918060eb42158e0f0a4615dc1308f35042234cc3868c291bda069c21bc279080f028c1cacc8f07b61fd2051c205046a028c67c43438a5228e46018d5118e60edc6988521050a3b740958261064b302412540a7822e029c192814f000a1e5c28e85710a1a3d446534325800a029c0a782ef8f2e147428683b709b10a561c18e9a8453069c32641f386d60de45cb41a581961ad2053c105014d0646698870d1dfa0d7400b8198814f045c053414d87220e6c24a40a7800a11ac2fc82ef014e187428d80051472142c601854704c208542a2861b05f60534445818281570e0c23680cb028d029e002846b0ba217140d2862d032a10dc60180a70a520edc1c8810f0321029e002846b0ba217140d2862d032a10dc51c8c030bf20bec05c8325021e029c5fb8260814f0014235862f0b8a18b408785df05ea0bec2ed830303d605bc05380ab191e0f741a140ab83e6323a053c205184a07c411a8087052a19343378657014e101c0558eb504510c9617d8a390bf207f426684830649069621b84e1000a14a42358395021e0bec1d285db147217442e285df03d617e41db839106a6308419284d7034a0bbe0658960834b3ce444a82ef04b61ec40a882b30d1206946548eb51302259c25f898485df30943cd82ef198d0c96266818300260c921cac395076d1386002846b09bb18bc26cc4ad092907ee1048cce82df05bc0fd8b3503622dea1a9cd3106a5133635e820a886f001423585c50ba20e0c2fc8f310672005c18f801518da0bec14b440580523862201c1c916990fae0e08b4c80ff035c03f43d18a1a147c10c43c38a1a147c10b42dd8a9a2bda142c5111abd09ee2858d38848334c40ad422196360afc539420d86fe0d8a0fec1fd0419065606586a2832318742fc8f39062601d40ee8cfa82cf3654701847282b717e477e870d184630ca085c54d12a902c60e48d24800b17fc00240ad99020f4204dc7bb10d6026c1e1806281371d8c170877680c72cdc5ba827f1459012640587c70092166c3dc40438dd6010c50e404990161f0c5f287c08083288c5a540058136001406a85f90006056c031861f0c2e12d425982dd008234c477e870d1c160564056835d0b1e330c0ca8323052e3264087848f0f760a0c024880d05ce0baa020c0050136018c090812b0c3e185c30d84b50966035416e810b14fe163c2338cc3050a01041b185f9000602c4730824102ce39841fd8221080a100c16481910ec633d43ca87d51b2620440ea86028323069c674879f0a9a1ed4549416782ce0b5a058c00500c60484095861f0c2e186c25980d505ba042c53f858f08ce330c142804102b617e4001802b04f63b2c123819103c6320c14b801901621ec46de83ea84f71ec44a186c304f501266438a848083001404d80630c3e186c25980d505ba042c53f8cc3050a119c0ad858f0b76185c0958121000602b412e826304963b2c0e081910a26147c29081e319060104058800307f61ec4024837b8ec636ea024c6ab0f3e01245458ba5055a2d82142c467025604840ad80d500060c040f2837b03c20a14123437b834209740018185039a0562085c00501aa018c25684b50c36187c0ad8491193218ec233837b021e0434085420f841e353a1bdc12b1b02075c142c0ad0c0d042e0018491021610dc108410b8922000c126848f06f5018e0028a7f0bb6117c23385c519863cb426c84cd1d52393c09482851dfa05640c9810b0006))) (q (q (ReplayFast.packedGroup 6 0x1c4111817f0371014608a805082ff07f43a841078dda2e8a04cc4b91c5a2242028c0510b5a00042e78a39180609840288a390002335c25685ad0b9e02640a0849512020bf42c682ff0c8e03ee158886b0f760a0c0fa82ea813303ec0288a390002335c25685ad0b9e0b7c0838311092a045c17e858d05fe337c2f08bf505060c0c04c814d92fe2e545be8abf035205d2083ca39000216b40a180cb08da0e1c24a82fd0b1a337a07dc051095a02e66618494815701ec43340a38592169c046ca370a9a2982028c069011a01441888491060102662ce886b0f7614cc14187230d76317a028c08d0002335c2d685cf08d2119c2c785f90c4e145404c80a3025604f4015886703461004205857700021c8410683fb18ca01442f08283072a0a1a028c81d05920a0c02840a3800216b4313851508d2163c2fc810f007902662d680010e4201a4010858f1bc6337a046c5ad0002173c66b8c9905fe01be03482ec80a3169c51b404b8d4a1faa020c4f9005500f671981428073304c582402d9a4e00b2002cb03154a25744ad86570dc5000600280510072000425a898b026a039c66c8494807300e40008041000a12d42a2808d1b720e446d7803d01a211b201ec001096a00e40208005007a17e42a2808d1b720e441e6804b028e0c4430c8daf00e601bc02880a7075e087c0f48169002e0f1a025c0cb0096030a046c03d096a17e40a28237079e012e739847f07a9010600084b50a8a0014028804101a211b40a68dae80830014028800113160c4c188846b0ba217142dd8039180628e41318ba7043e012c25a854502320c040468391079a36bc04c8ce5008102662fc829f0e0633ca020c14500de0e441e6830104f2236c6df831b0082069c115408d892a332c1cd83f518fa0f346d7829f0e920f1a028c62f08d5012e0008005007b12d46398c0308d6171420c402d8e920a7a000c03d1cca00f4080803d022601440028a39180600f4068802b1a621b94235862f0bbe17142ed803900020264131802b06ce3cb40948075033e00b40d3808d074a069c1ca82290cae012c3cd408d892a11dc1418c8f046a2a9457e808d1601026601e800102120512028c005180600f423585c5000218b42a38109029500f601e80510262001423585df180600f4028811f007228e413185c50bb600047968191033e069c0828395040a041c020827d03e10146028803d000a11ac2e28c0314720004316850b0a320264065802b07063d0a04cc005180600f4000846b0b8a18b42a380510296146428580fb00d735441db4051800a11ac01e862f090500f601c8005180628e4131846b0ba2177c2ed85bb00a201ac01e8195097a12e43cb88c3033a06046a081a7022e1b0464688650d6500f601c8005000211ac2ed85df0b8a18bc035861d013200f401a8f38807b00e4002800108d6176c2ef85c50c5e0144035861d013200f204dc51310a900f66018a3904c617e40a2825f1e5a026c0c88397007a08340cf8119060209e405581a704b6028a055c7970761026e6bf81448133300c51c826304be043c0f3804280d70144002846b0b8a000463d806b08120014028846b000231ec03580ab1add01ae6a8810d1add014601c8005180611ac31785c50bbe176c00080510c3a01ac04c81191b72016c00682368133001423585df007200042ed85c50ba218bc028861d00d6125404c830118fa1f742b8819504f2300c51c8f3904c63cb40bf409986220142035cc031472098c087825f00d50146002846b0bb6000431784951cba00e46018a3904c6177c2fc806b021e0c04028814680d7079c0c3809a800300040808001000a11ac2ef8a39007201ac08281e680d7000401c800508d6176c2ef862f01ca300c51c82630087061c3d8830100c615340214001800a11ac2e885df0bb6185c30f80390bf2138400080d1120e11b46988009017230ec0618c03120e0024068846d06ce28e41318109022a122c035829b1486069c647823504420afc1b0406b98760a340c08577002e0fe2004c1131a81000601c8005147211ac2fc80010012014606585df144e2582004c039000a300c51c82630c3e186c23585db0bbe18bc270806b0002032c236838306ce061c0b78009022e1ec464780988013032c2fc8d4112c100062708039000a187c30b861b08d6176c2ef862f00d628e479c80090002045c0f34001980628e4131846b04f20e942dd817f047205443448ca90cd60b9414f826f05ba34cc11580511cd6216c787800100962502115c1510d161ac434682bb185a08aa16ec70d033a0b72172ca3907da39ba11ccc35046a07c421582a7162d05fe03a819105ca003c0ce8041986a028a004c06b180628e413185f90082046402a83b3055e029c1d78187047205bc77e820d0592323c004404184c60c0416681e502fe183c3d8800902a21a1c34982e5043a0c2c020854d11ba28bc5bb832d16710b960c8823d833e069c1ca4009801208f216ec1a7080d08f611a81f1054e2be2035cc031472098c6a8812b021a043c035823d048e39f442a423d83ce061c11e42d9872e011211ec7b11286018e1bd8062846f3bb40a2420f866e202a0f3c8310539041e16e8b1080d70b5c64b884305b100e603580590071029e2b985711991028646d829c80730014235806b014e00142fc85c50ba2300c51c80a101a2) (ReplayFast.packedGroup 6 0x3c08783fb1c222fb4034cdf102ce028a031c7f90fe20ffc3f9404980c6035c00780011a0601a40248efb1add012600080630bc201240078d0500d6097413c80b900720234785881d1a06142c03480e701b102e6007800100d201240318d0500d609742f08d7304f2047c0bf808d103a041c23b80b8820f022401880fb81be358c341406b801e0004681804900d6018c15e806918060c9204dc387038a13fa04cc761044e1e12037c5f9019638ca035c049021e0bec000800f1a0a097413c80630bc2041401c881d1e160232031c0010b5a012426085e5070e01a40078bed020d012602480690002003c6818d6f0706018c682806e80c7003c0008d030a36142c0358217009214940348d6f0706341404c8a3908da035c0c380628133003c00083111ae501ae000800f1a0601a40248d6f00d6300c39f8d0500ea0044760406b80d20264082806a8133032c06180151d8101ae000800f0092340c03481450a32142c035406f9b2a11b2024c06f001e0004681850b01360122037c001001e01a4037858d1a06146403fc55f090e1252037c06914723374000800f00d228e45f685ad1c5a1792034c48f00d21244024c00f000235cc188873f1a0a0bb2007c00f0202003c081804900de123c235404980de11ac248800f00de04dc00081390e4212b425a846b00d20fec20280fb0266125c227807f009207ac124830100860262024c5f310160ad402440638f62018c67a876319a501be007810300dd026604c8dbd05062dfa07dc0e5001d01be2d6806f001e000409c86270e420e1c07d8d6f0816041a07dc001001e04e4390806f070e041c037800f000204e439083870e8a000400785ad0272189c28580e50a3612d439085cf095a01a42488105042e115a04cc86b060a1672037c00f0206026400784b5000204e439085ad0c4e173c0378d6f0706102c2368a3901ae365411e80388133003c08185ad0002003c09c86270a1612b404c80d9892a026e2c681050c19026600785ad000204e43138515096a173c2fc858f0bca10042bb871901ca0414034885901f501be090800e80871c8411f403d82d20662016c039103a19540bf400f83ce11ac2d680010b9e00b41578c031472003c2fc82610132043402180d70bb200f431183110226016402a8117075e07a40b68165181900f62d685f90079010e000800f03ce11ac249802d00b216b42e782af021a12b425a84970086188c188805900aa300c51c82610002026423585f900de0ebc0f48017002605b42e4406f980628e4130846b0b5a00042f281910982067c18081a701b1010e23585ad0002173c6018a3904c2189c0a1850b0a32032c236838707061d2c2f28cd10982105c6cc8042805b000400781e703fa11ac2d685cf180628e41d28261005a13442ec8cdf103a05fc01c82790dc6195c3368f0f011a0454442881d02fe07b4747402d801e079c23585ad0002173c6018a3904c20e9401680d108da0d9c6988387033e20740d386f702fd00b600781e7096a124c04d806f0622050409f862308d616b400085cf180628e413081fd0bf2046418084c10bca083c10f802d182e250c0a6402d805a138a10fcd3315b2349c678420f800211ac2d684c10bca0e1c083ca3909fd01be0008a3908d616b42e78c0304c207f439086271ade241c1c1846d0196035c0cf8c5500de041c043822115e5026e00781e7096a000451c846b0b5a173c601826103fa083c311821f0232026c17d8cdc843f14a44838115050a0eda04dc52903d6300c51c826108d616b41d280010232088c04d8cd1042a0e4c3a48ee1064238b410f414d829a2d7a111c52903d6000451c8c0304c2026423585ad074a17e41c183ad1a66148c0ec86351a5613fc10f42219cd60e541598b64843f069c0bf8971198d083e0fe846b0b5a173c60186271ade0e0c23680cb028601d4008833883fb11ac2d68d511ade18920fcc55d0ae615c467841f58a52085a0f3c48f001d03661ca8b1301b230420dccaa10a9a2a2201dc5190a1600ea083c2ad05522eb2037ca9715020a94548403b88163572007c03b001e11aa02dc58d1b19014634080de801f16b401d8051000217e466b84ad0b9e28e460182610132003c068890708da0e1c24a858d0e96363461d8d9100dd003e01d84ad0002335c51c8c030b5a173c13080b900a2046424a858d16b218346c6850b00b600440078ee10eba060478d806f8506041a01dc06f00a2124403484b5076a00043908df1007501be207805100de046423485ad081a01a4000849119ae173c15780010b9e0e2400085f902860fa4313419d8ee60b9c3d8406f8b5a0144000849119ae04b42e78d9900dd00ee0008d99007501c6435859d0f763814406405180a201c4207846a82ff25fc2a6899e80e30144235849100e2014425a810f05aa05fc0a080010e4211ac034824d089e09240b38c990b9e165c107417f880a09240b3820903f2151c189824b0482050c0ce80cb185501c6028846b09220144087817f00e106561fd80a282ff11ac1fd800102821c846f880a3903a00e4314808c80e3014423580690002102c03880cb1c1a207406580011c1a35c423583fb080a315c224816f014501c625a810f00a2045c235848900d2000420280990816100420683fb0bf2050c3108623062215dc14b830118ae09dc77081eb0746)) (q (ReplayFast.packedGroup 6 0x13e6688494809b00144488105000a12e407783871cf2311c28a8f211bca045408b88f111a6231444c887d1e02057a002c10f000900e654482a7171d00160828005009e022a002c117000900b665886750ece02f461e808f13fd00160028387009e3ab401c804d08c200b439e8a14805b013401c804f000a102c23083871d5a106c01681510d0e19d403183a9153635dc528404d800a013c7824039800a0e1c0278ead019635c4617803907f637f40268b05155a2c9c50a8b0f164602240d983690c9d0136002804f019630bc6b88435070e019c060806b009e00140658c2f007237f41c3843500ce35c40418c4702ce0132060c0050196123c61740679d5a0fec033404f822e013a05cc033117d013e082804f0182045421780050baa17842ed845f0b6216ec05c816b12ca041c1d48e47164505ae05c804f087210d40028465070e05ac0b7806b80d60714635804a80d7012c039806b128505be00285e10bb6013c21c8115157e28dc5be8b9901120dac73582b3191d05ae05c804f087210d400285e10bb6119422f8387010600ac0d18e47009b08840c3804d04a609440b7404d82a2323c3448ca902d60da44f3804d1325042e1b58c8e81730e9402780c1022a10bc00285d50bc2176c2d885bb0172041e5568b05142a2c3c4b288b3006202240d986e30aee195c32986b10cfe0aec23880dd04f22b9c1668ed2817300140278439085e11942d885db0bc20e942ea8387017215dc08381510d121a34654810b02ce175c0b5cacf0dc6265a0b3c1b316c9042e623816b0dc21d72083cabf01b319544bf40b990a2195444d404f820a013a026c6870d1232c4654804c809f00142ed845f009e02e4258804a8173012c0a281470796128c03989010629018e49f8c3d1299013e1d28005022e04542ed802d883600740a886870d1219d4654802d13f2013c49f402d987a29ac371894c803b28544b28aad033e29d2002c0050116045c00e80cb0072043c082817f005a0ea4083401d81160414087801c8073102c7a04005821e001403180388147267c5ec8bd513e2341c017866700c1018e0028063086a028c21c845f08c6106c085811712e203640b3854d01722e640a98c8f0d0e13b465c416797b220a419a8153062e1a1c36a8cbc8217028c1d2811701b305fc085854d01720362085c09d17b1018e08280050039013e34386890cea32a46eb80bc803b00e420d881d1be606e2002c10f0ba2177c305846508be118c08b81051e9e3cac00e80c1085e10e423d870d18ca0d1c0278d1f095e12541d2839503e200142a682e9054a2bc2027c3110276020c085802a803b3d3c259860f022a177c23284630836007461a820500c608d461e86410cfa0f6c36684a0803b177c08b81051e9e12cc22f860b08c6051c0b384951e5600743868223068e0e5200ec115022e04147a784b308be182c231814702ce12541d283110836054434386890cea32a40d3830103d6013c00e822b1be6251a115c54d047630f449e41a78ba210b423d84b30bbe117c2d885bb04f209bc0e6822b0346316c0d34167896616c41f781670899067e0cf8c3c82cf0c442598c7117d2191428885211dfa059c1804229811e02f2111c3911a9908861ee8c8e843f04a474140f7895a03da10ac39906a9083e2db8e7a83ff14a428041fd90460f6440c41f3886610ec0a241e9901e1fd424e880483cf12c41e784390289067e65086e2832316c40c885e515b2067a0e6cec11aea0fc422641a1828610d40a4419f9aea11320cac80b09d2209a0c8c5b10abe2f8c22641879742385c41c416f82a2164c34381b31962261c62989e082db2e3c54482a716f9059e6228214829b07fc0b741318c12174431d410b839a0a2c769404d809a093c629410797aa15345ca40e78066242a06cc1f30d2102e61dd8b988147381c5d0406b80d6135c6c2408d8a923d945c3407f8f021e1a037caa916162844571815f15dd01ae26b82150a360f32031cb2b0a9a2c02024caa50a9a2aaa01ac25904ae00aa00ec10b129d003e1ce821a80030004235840f0039000600780011a06146c2858d05003a0344732803504ba380c08081150226042410c83eb028900d600e8001001e340c068840f009200d41c3846c8093044c4838d6e806b00740808001001e340c28a85f90b5a103c08a811304f6142c0348519006a1c446c881ed0ee500d603f85e4803b00040078bed006a007476c813b06650076000800f1c22018c0b38001001e2fb403184fb0002003c01a801d009201ac0318131032a11aa031c001001e007401a85ad1a061454037858f0b1a38445f6820d089e023412e80591ac2018a046c001001e00d47088bed019601240618013034216b4681851500de17642c785f91c6e00e40d3846d06ce323a035cd01034a2f1a031c8df00c61f9a034c58d0c1900d6000800f1c22007401a80691ac2335c2354069809201aa01ac001001e384400e8bed07f600d4024810300d101ae007806b003900d6000800f003a16b439f8035009201ae08181448093043400ec04908d60124000800f17da37c40248001001e38440b3800100d60694051840b07f600e40bf808d02a21a24335801d1bde185454d406b80d60464051c3fb0002003c708804917da10146f881671c16067c6a9808d06ce03f40d385a7103901ae08280490002) (ReplayFast.packedGroup 6 0x1c2b981ef853a0d0a04dc09b0aca15740f785e5005b3a7401641ef8136020c286855d0c1a01a42f080070a3e15cc28684bd081e040416d8113042e09cc14d8dbd1176236442281ef00e903d611b802c813722440418069000e15cc2f0829d0136219407a87ac8107045403480050002082c2b2855d01063d3c2f2420b80d2026c082820a813712e404d420b810601a42ed8203800e231443e889911e206bc083c7431d4503d61fd85bb0aca15c42b9855d040621f44788ea7098d020e08280690bc2082c2ef81171eae22d4003889902ea213a034c0830202041c03480ef1cd2020c07a8113054602dc00383290a3a143411d410780d203d411c808301de147c28684bd0226085c139822b048103d608a808381ea020c03480ef1cd201a4077824d0ae60a747458865020e13940a784b90f8a1efc3e385870e49020e11c806901de15cc14e8e8b045608d2034c0690202001c194851d0a1a090c1db823f0922020a11fc24300d2045474e83d1000e0ca428e850d076e08fc05b8082848b36f447d4243822601a2105c5650ae215ac2ae81c3051e082a11ec007117612fc47c406980d2041c00383290a3a1434081823b876e020a034c069038e16ec28f8573097a03d416d823b0232369c150804f029e3002034c0690bba08e47ab88c7046908de25e8dc08467020c00340f5820e001c194851d0a1a33440414069897215942ae85e31a2e16ec28a851f0ae6143407a823705b608ec08c8069047a08cc313813f1a0508fe28f857305b636f411f4241800e19246478ca911120b1c420423f800e0ca44528f47108a1954446423d8ae60a8428f850d042636f2119c5150ae2147c2b984b9097a369c7338233048a090c7bf86948477001c47a88711d2a223211ac5bb000e323464786fb115e08d465b422b84563cf40d688b884730dc40034233901e0c543c58232846f045c003891106e616ec003891110fa32ec4274235800e0ca474242338b76001c47f88731d2a223a07ac0f506ce16ec003832912223a1c486887d192a221a115cf3d11ad088e6d18e2a807b06fc01e4221800a0002104c1ab0821081e5cc89dd172a34ec55f4201836e06c459f41fb90160ad43d841f3877e36c20f8c37706e20de45e8404180823afa0f3c46508c600aa020c4f70081078e2c2826c839b053c0e641bd837a31420efc2970bd23dcc1af41cd83b6149c13d82850a45007e010801e8373031c71941a781ae11b20cac4b513163b620b0c55502c10646093812307a5061e2a18f1882ff093c3c8408b83be022a0b7c54106a213dc78c416b87c617d4134858b1809059e2a08ebe82bf125c1818e5c82632ef454a8421177d03ce2b885650ae603cc3ee41078aba15c4799800681f7001c1948d4081df15742b285e881c7078c16c40c1811203ea04acf07012a174a055c41f06da1162051c33d067600a46b2409d84fa3c2a045c1970489020e3fd832f0fd501d63b7832f0ed901ce78b829a80e3076400c406f836a3232033cd951a1d013e40687cf05c61ec2016c00706523d2200ec27f03de1d92002c01d00ce053c002804f092200b2027c0670c16013a035c0070652230c64788b0809f001400e869b009d019e00e80670c76018a033c005003a1a6c28e850d000e0ca4668806708be04147a6849480cf18dc027806388aa3d9a027c007065212e423187451e910136437880e803b0074248801d0c16001400e82ff005a16c42c6846309fa0134055804f020a079a027c01d0926012a026c4fd0102219a00ec105003a0014027807300f6098412e82f503920134257898b00c6117c0334063803a0134257898b09460014027807304ba0bd4103807b1c063654258841b08ea16c4433855b078a12541d287a113222f2c04e8bc2809b001400e804f00e609747018d95096204ec031845f0c760f2c02640638946082423a85b1039a12541c88cd0809f041400e810f03cd0076025848f003900fe26f87a4805b13f43798c9308e9007600e8005005a01ec01f82331e5618dc002810f020a12542538e5b17ee10ec0378194807f001403d825d00ea082400880e3007e3ba4638804e805b00740168f2b0c6e001420d810f020a045c24a81a103e60fbc2538063061a2fdc1cf8295019610e418088df006a0e1c2318455014500b600e800504ba0bd417d810f020a06841818070803b001400e806b1e5618dc002801d00d601ec0168733018210cc037808b010613f2037c46500dd030600e802d0e660014082810f00f6051c21d80cb00d601bc045c47500523494041c2f5032901be2318867006a15842608f2480d701ec12e8075041200441cb8ec119a100b6002807b027605041198ea11b2a380c03a8eab038e11d41cb819119a100761d2800505be043c0828115022e0684181801d026218dc5d3863b0bf2187430f8f3b1e563ce41ea820104ba10bc21c81eb05f607ec23d8c791cee0574016806f00d61fe4598874717fe1ec43e68d590f1d00b63fa8083011600b474789ba81170eec49186551371020e1df83bd005a1954566402d930624ec4a9876b12d500760878117020a04541d2841b010610d4218801d005a3302041c10f020a051421c88df0fe901ae1df83bb1381019e3d084551799018e1f78f50809b11bc18a4005800a14342b8851d1aaa0134305808b0c6e117c02784a51ea1)))) (q (q (ReplayFast.packedGroup 6 0x70c03282b1021a25fc0608ba1025a05b2060c0651512042451b81f90066206c13e86690b320304658820a807300e455f81c31732042c58280651512023c10b867b0346175a10bc06515120a9c05e8b8f084a04b45d0410b9732068c085409d822e044c5c5809d146d00e610b8b99020625fc0e182b100722e8409c816c80732a242128039026a27741e08eef0cc619e461e8101146d00e601c81c2842f2e64032812f02662c144ee8ba10782040c6cf897e842727741538129171d072e158811f02d903fe07f8abe83872df40e18b0503962e8c0d18379191d070e08780651512070c59e80210052009460c8b5f1716042451b88eb021a07b2105c4991ddd049613e8b8a80cb049409189dd021228dc0638b8f0236049c55f8ba1011200cc0878b8b059e037434186850cda199440d8b7d077e00cc03282251e1e2d7c13c8ef484071a2c15c8c1e8403040455f41ef889e28dc04381530d0e37cc4658cb10836108c61b81ef173107e60878b8a83df225c69989dd077236c20f3c0f9146d077e34386890cea19ac61e82931bdd073e1fd846c837305ec59e419181ae1784617418f86ee0dac1b88b9f17322e541e484311a650616081897e8307044c51b41818396305202cc2f500b2039471440e984ea03a468a405980b20bd40ed8dc4829b16a40a6417f9ef6399c2f4416b8066021c3438689196219d433f866b0f4e30f406e885b1bde16ac0b5417b9812058c6288f18829f1c9c37e84c2829b14dc0c7871a820f0efc6cf40fb844630f207ac5ef0e6d03ce1c6854b039e1b7a04cc7fb01e602643fd8267101616b4317858d0926125c25682671016201438287ea81331fec133880b0c5e124c2d685cf19ae16346818d7317da142c1818f630c1a0b7c17f894310d6026435487c5044e1e22079c267101618bc188842881df0c1c13585870e621d64634406b82f601aa075c721027e2fb2038c1dd00e1029e1de828881371774487409585e2233a035c5b119da01aa000c0010371022e0008b5c810700042e9407f8002025203dc001046101d600088ec80d7000436c4069800237d2033c0010e21018e0008e3080bf00042bb403f84ba37ec033402d82fe1dc200ec543011500260d98592800f161c3aa40018002124424982328003001c0008062800f18ec000c0091e46000400385650a2a15c428f85730976157407e8109021a03ec00e88c900be0a747c282a310ca087c01680f30c5a01a42488d2f04ba00a40dd8a3904963164091803e80d336f424a88f708be1f2202fc001001214342ae85df0e2e1834233802d01e6125200ec001021a03ec084851f0ae6143425e821700be0a740c2801d01d636f202fc51f0a1a085c2ef85e101e9001e004857300be0004084829d021a03ec2b8855d000e0ca469b80ef1d160d0a00ec573053a0a8c07d80070652236443888bb108a3d1c00e88e880bf000400383290ae2157407e81091a6e043407d805f038e00b40798495029e34ba02fc00100be04340048f230ae2157408480fd0bba159428a851d0a3e15cc2b5850d0972085c11b82a1047a36f4661848d101e00b4034806b088e110c0c881de80d71f2403f82e10fbd01a60038913097e230202fc5650aba0004004850d0c1a001c19485710ae603f40848d37021a03ec24a87dd005b15942b5812b024e07e2004c10f000301a404d802d0012020c2b98101022601ac14d88cd03821624675807b03ce01a402f814f000101ae04d806901060024089851f0ae6040416d840f00be176c003832909723abc1518f83116a041c24988c300d6193432b80a7029a01d417084c8829b1eb400341078136044c08080091f063abc034805f0bb622d404182a30a3e15cc16d80070652230c32686571b7a029e0038845058e223204dc09b0926026c0168009010601a402f85db000e0ca428e850d076e3e142b9829f0a3e3c8c24281031b7a223443888e9117623e41008106813700b404180eb00d2017c0038329013630fc000c0010c6d026e00485730106001c0168f8503dd017e0048e41005b017c03485df0bc200b202fc4bd00be020c00485730542369c43c405f801201a406b8d0e8013026c0418007065215cc02f80a700120a72053c05f013603ec0538059046d029e0418007065215cc00482a080bf026c07d84bd00be01640c2405f814e1434041809b0a3e084c0a688650926017a0a6c0070652002202fc069029a176c041809b01f6147c2b9810305b612e46de805f11f10536053809b01f6001c19485650aba179474580090206080a053c51f0a1a020c746821300d2177c2ae860d013603ec2b9810305b6091204dc0690136177c2ed85bb000e0ca425e88c3014e053c0a6818519fa09e446385530d810536115831d0a9a01aa03ac075000d03ae0a780070ae612f414e818510ca12443d640a780d2026c2ed80830bbe147428f850d097a029c20781010226125410b80eb030231c451c40eb8ae6147c286821705b60a6c6de823c814f01a404d85db000e0ca446180830bbe15cc25e84bb053a053405383fb01d606141e18053003202143278e9681d7001c19480690136176c2ef80830ae60a740a688c310ca0c74712854d10f5029e041857300d2026c2ef829d0aca15c425e84bb0aba1254105818503060f0c0298a3901d6029c21a87dc841701a404d80830bbe) (q (ReplayFast.packedGroup 6 0x1ec400187fb0b060b4c16f86010e9a01741f083e51996201202ecd6b1012170c2d587fd17fa026c6c4405180aa01441358195101a0cfc4058303062615e43c982d30006013a02ac7cf00a30c440ca40438f5e0ad4400403b880a3c3201cc54719120c3c5b1402f80aa038a00fc37f109500767178db0801700ec01c8ca9005e2e7c00f8a890016277400e8abf126a327407c841b08462e8444b8b98803b00bc5cf8377003a2c1400f8a890016277409b8ba10842229a01dc03b001627740178b9f003e2a242108ba1026e2afc00e8b05022607ba01dc01d160a32b400f8a89187a08a407f8a3680731a2401d402f803a2c1400f8a89005e28dc070801f151200bc51b801d160a002c4ee8043026a2e3c1538b7d01ae00e45d084251732054c1bf81de808700e45d0801f151200bc51b8087003a2c1455f8153119622746f9868b07f62e6420d837f034e2df44ad82a91746305c5af4039803e2a240178a37010e0074582800b13ba00e409b8141031e2afc5c78f0b02a6232c1538df304f21a341fd8b7d055a106c62b86d71806035c5af8ba30dca366c0dc402f803a2c1400f8a8900162774473802f174204dc0a08abf171e0a9c5be871302a61a241568ca916be24d4067811105ae15f45c5402f8402034400e8b05003e2a24017897f1be6195420d83a9120e2e52017c01f1512002c4ee803900ee143c372838317322e54212809f1c3a08a200fc00b13ba04bc09d801f146e00bc5c78abf022a103c5c58c4f059e35a43e7402f803e28dc00589dd027a2e840978abf003a2c145cf8377005e25fc32a88a7074a0ea420f8b951732105477f402f8306007e01d801d160a029400589dd027a2e840978abf0d121a2c33586f91bb60fec00f8b9f186e099c0558b991dfe0e941d980d8803f002c4ee812f157e19ac6ed83fb1952032c00f800508da0e0c08b8934803f007400589dd025e2afc01c80cb1e1e09e40528b8b0232206c2878f7316f9002e0058abf003a2c1400f8ba102662a24017841b0202038451b402f80162afc00e8b05020625fc017801f174204e45c78133151212040808105146e2e2c04382ad1ef23c447358b5f043a0ee414084b7167a1c840cd401f803a2c140058abf02a61a1c65884270309002e00e8b0500ca00745828151003e0174544808f006603740ea80e7008609e402883030d0e1a2c3468cb10cea1ac403082290a7a16ac1f3826b00f216ac29e800b0d4101e610e88e505522d7c62f87490d3e2124398857b0575010e00e8b0500ca00e4021805100ba2a246948b7d003e01e429e808f060600cc07380dd071e075447282a918be0b1434e4079803a0aac58240658d023b9202ec04300ba044c4bf8115189e014409f8ba10122031400e8b0511ce05441558689078232a45cc80c3187210f4220808b03d9017602183fb0122031400e8b05081e10545cf8b9501860dcc20d8e2080a3007402180db00ba05240a1801f171e08945af821d00723994259819903ca1e82021c01d160a3b9c00e8b05055600745828151077228dc00e8ddb01b6010c544808900660174343867f01be11dc0288303029227ac21f84b71a6603ac1068c3680a300740218a89160a2e3c09f80b91741010e51b8089003a036c00f803300ba02ec0a1830300761a1c344868d196219d433f866b00c208a406e853d0b5605ac135800b03aa206c350400b88360ee40c5818d191a002c1b38341062e0d745cc403b803a0544582401f803a3dd4582401d80ca2a2400f8ba1025a2e3c00e82ad16bd007603c841b00ca2a2400f8ba102422afc047812d0256277401c809d0086005c0ae801d02d2091c3ce83651732108c5cf80d501f600ac639803b0095010e01c8159013a087403c80651512007c5d08121157e04ac4ee812d00720d9c0218b9f08462e641c08ba30f4e198c34c864d16fa06c40de8b3d07da091a021c01f174204b40958039013a010c03c841b02422afc4ee803300ca2a24047837f1732023404b84b70cc211dc02840fb80660e0c5ca8097063218fa04ec01f174204840328a89025a2e3c01c82a716fa06646ad81e50e421e8203cc01f1742048455f8065151201e464e8b9e80f3007c5d081210256042a00fc065151200e404e8b9f01aa007c4ee80790dca00ac5cc8383084a2e5404f86cb0cfa03ea00fc09d173e01945448039003e10945cc837f02b1007e02e801f013a2e7c085c10b07060dfc103410b8072056207dcc3d1c11007e0f3811d13ba0efc08f8b8f013a2e7c06a8065151200e404388ad17320dfc37284db12fe3bbc331866d0cf202f4153841b16fa300c00f83fb1de102760328a89013a2afc07cc4211939027607c80651512217c51b40398072019404e403980722c145cf81a302aa1a2c1bb864c81c332b461e40c184f203ea04ec09d157e072c0e14039813a2afc012802900722a2407e8101160a28dc0ef81508073027455f80e11bd200e204ec1c30182042c04e8b0500ca2a240848124813b03041d2809d01b1049651b848f1472106c00281250b31042e06083a50346042c54481bf02da25fa0dfc0650caa2c120b6c3b3022630dc51b8b910b4d042e0e182b105522d7c0df8cf70bd6202a060c03901822c1404e897f0caa054c1d48689172a19ac77f83fb082a376c51b409d8386030404e8b048183070c0328a890426) (ReplayFast.packedGroup 6 0x130400e8e65067e16c42f38069087a003200ec3b9002a2efc6c7800d87762ee2000c11b158a00045de8015177e048c4f18377077e36c40868663131a19342cf81a303d6094c6978b8a8003046c562800108722ee420d8015177e0dac09189e3012e34ec00e8661176e0c5c654810d0816263403e8ee88003031c061811b158a024452380c711fa048c4f180351b62198c0068ba9007617642e68000806b00545df83b90782363c5dc400d8cda0214158800d0c9a0d9c0e780a8802b049c01a400d975206a40d981b7035e00545b38b8b17822d1c0068bb6806b2c4c01a803d02662b1409f8bb502a61a1c658813d13c600cc7ba81791d7208745c58b67038e3934165403d807e2ef41bb80351cca00f201fcb13007e2ee40998ac502a61a1c658813d13c636c41dc8d8e807f2c4c0998ac502a61a1c658813d012e278a01eca4716262ef401e8f45191e00565d481af002900f65898c8f17522c4c0ab820307e5005600a8b46806b10d45de843f17720db4589841b114d00260528ba904f2334c00482a71769002600482a916cd002610e8e61045a07ac004402582c639843a48c4103d60874004c009001500565d488fd035206cc0db8b6717162f0403d8015004900ae06b846d08ea10c42f08bb906de2f02012c5571d7601ec13880b30539003645e8329038223f404088c9177a00945238f45001a2ea40698181177213540318a9508460304160402591922ef404081c1019a02440498edb152a2b147268bb9045e108c69d89e2801b0ac400680150382028462140218382329200bc38311923a2472481c5002e059426d81f51c8500761e0801c8023097469781bb0c0d003e633815f0c21001e29382ff0056001c0898025015e02d402b8f63091a124c2608491001e075c03c8d830432093401a8171052218e43fd81fd007e118c2d885e909ca053c41f400f8a4e0bfc0158007022600940808dfb015e02d4010849300b605c402f8071003238ec0078055007a16c47018011169a01141c5859d10d6133c032c75b0a0d003e0158007015e0bfc293811300be38ec01280190926040405a802100ae380c5a6800f03f9017e003802b00b60a340b884c1092217dc02a83f100be16c419f405b8a4e0bfc0158007022600940808109016a015c2468f630bee0864108885903ba016c008807500ca33b473284b702890196248802b000e02bc2fb82ff0a4e3d8c05a81130422016c034810909260094008885900ea086403881dd1dba040402b86391c3e380c035820f067a1304032832680d739940a1406586c61d140d08d4680b715a42b3855901063b0a012c1d91dad00460158527000e02bc08980b50042015c7b1849309220bfc2fb802500b60044032851b011601540b8806b06460d3403484ff08da01cc31c406b842201ac70182108117004410a8f3117f501ae5a680ac80cb00ac293800702260bfc2fb821902e2022c6768055800e399401581090202015c24684930922015470f8497028d016e293802b000e02bc64081010226008417f80191c76312c10d4025804a01c46d040258a823462003c4930fd6001c01582ff004a0a640b880950135011e5f08506800f00ac2938f6300ae18e429382ff092200ac249848d00ae00840128095053a0a640b882650ff61f94419805b0bea0f9407983ab01b6161c0038651008e046422785a902b23c5c27b8836804b00ac2938f6300ae00940b8806500d60234407809b89221fec3e785a5060e31a43ad86e90e71023601585271ec6015c012806500d61c6424984910bee1fa404685f101360f843eb85a501dd026e041833e80d7076c68980ed00d618e2046c49300ae1fba032c4930fd600ac2468057004a386c0b8849100ca1fec3f2882f07ee1ce42c385f50b5609ac7634065805612340328e1b004a05c4248852f0fbe1fec18387390e1e2f8472c40658922124c246802502e201563fd80538fd635b4402403f893e1fac1ec87fb1ada207a012c02b09260bfc150887504de009403c804a804b00ac01282f300ae123424984910f9e203c3f58805071a0152012c02b00ae1ab2010c0570a4e00ac7b182ff02fa008414c82bd0c710086010802b0926149c014817d05fe009402b848d1ec613042488113021202bc10c8edd042224540eb807103920a6c2ac8e1f0c7217a42ba833d08da0c9c10a89031b1e052a015c057011a014c032802b00b203a424882ff0206345471482f7003218e404e8e0318ba00fc0e4833d1e2e026c51c409d8056023408182f70c7203a402982ff1a2a01642488c75013a37b438c81c514723c5a04ece290032028c04dc2150095023617f802b0bee07340ed8527043207046f68ac880f332042254065986200aa02dc7fb08fa2062015c0570056203a02bc2ff0922016c19f40558fd614bc35787fb0b4a0c1c02b8c77092e1e4c3fe805503aa14d440440578a0e1d5c63f860f03d211e41f287fa8057123401e87cf100a0bfc293852f09223d7c1c683d90d5e1fec1f285f10ffa1ec43fa858b04d200ac40485071ad61d62015c4b1005500f6248833e80572ff46c483d700561d2401e80570431016e317805a80c32d9c1548ba880a3014402ec49101310156015835b1c6900ae2d08bfd06b605bc0c9802b017e1112028c80d00a2015425a854518f60c0c39f85ad1e5a17d43c9826b10a6))) (q (q (ReplayFast.packedGroup 6 0x3c5c68880170256004c024801f061500f601187928077008c0728ecb0f2500e6011805101ca3b2c2ce403799320972011c02501ee01447938c990f621fd43b980231009005e1878016806b0ff4054866f0da20dcc1948331062e19bc373866b1152323401b8381163603247c681b515da00d457c40379dc60d7201ac1f719f9008601a8024801b000c006401f82a21b1c347400b833a0092003c00b0b6616b42cb880b004a15e40288f2703f6202400387f4801716cc2d685b50ad200843ff88010af2002c3c88d0b05be18143a6870905e2010c2e0400b8b6a007c2d6821d0015007e2b482f5003d00862da8020801700bc00540358f62361c3b940078a62132a000c007000100ce003804e8063001c01c402f800e18ea016c007092900ae003852a80532d2458a8b8d035a323a013c0070c6d0096003880c80470e3c5f980f50e9d0036003800c8043200c003c0230d72124c0038f60801709740054007800e0fec3f580210ffa02641fd833f071a203c29780250f9e12a4032402581ca33ba010c48d100a124c3f5838d00ba33fc407401f8622352a003c7b100ba001a00ec0510095001e407801d000e007c3b9401d901e3d8400384770042126c0f487730f9e1ff417c80e5003a3c742d087931286202436181d106120532010c02302ee0082011c0070ee50086246849300a61ae200fc2e10691007607283a0803701b4017400b805a002a00bc54718c1005627b80270046150c0c38041069e065c00c4013958e153455b40018c620002006c3011b7a0002004c1ff00b100060048bbd002e2ee41b6800d148e004c00a8001152a021c3d1401780122ef40068a47002600547a283fb00022a5477f83a5076626341bb801b033e2b1400b8657196604744f1401780122ef437c864d002e116200dc009177a00d4589401580022a540068dd9148d004e0048bbd00022a540068a47010e004c7588001152a00345238087002602a433986dd00122ef400d845b002a2c4c00bc5bb03460adc6a98ba8802b004c0008a95001a3b7c523401380122ef40008a9508462ee420d800d07f63d142298037101500260008a95002e2efc0098ac50012003452380871dbe2c4c06a80a91bb219a4337841b084a32c45dc837f08e600545d482a7176a04a40f989e2802f005c009c0fd0025005e004800d148e2b1400b86291625005e0048ac500022a540068a47010e02a43348cb10cfe04ac09689e3176a00cc3d3830511dd004e0048001152a00345238edf162500261fd8001152a0034523800900520d9c1c1837f070e2edc5dc8bc1002630f420d846b002e03f4562810d131a05d40d881ab168e05ec5b3401796262f0400b8b6702f62d1c0d8825a802f06ac64740139782000454a800d148e19dc33d866b0412224c5b38b4702c61cac42d400987f6000454a800d148e021c00480d518e611d420d80bd0cf600540098598802b1c5c2f0800b17820de4037401384f200345d48cd30042002c0d98c8d185a0de45db8017178100261fd8015158a2c4c081898d002600240008a95001a291c04380d7034e0644015801f08362f045dc80bd0cf6323405381a3036a278c5a68b8a8027000454a800d148e2efc0a981070d0e278c33a8135187a2ed420d82a700250056589800d148e000454a8087002a106c7754015834e000454a8b13001a291c5d482a7176a0aa45b38f0b04f200946694013834e2ea2004cba900022a540068a47010e39ac669800905521d245b3400d8212044c0068415176e26341d4898d1626040432a8ac4801b2c4c0068497002604045628113131a00c40008a95011e2ef43fd833f0caa3a3c6f98153083a114400a8687191e2edc33f83a70656037c06e863d08f2074c135818902e6058200acbbd00022a5420d8423006e2ee2009c001152a2c4c0808113158a26346f9815308361a244838ca9058e2eda006c00d081e2c4c5df800d00022a540808ac51be6054c44e841b0d161a345dc80150c9a034447e8e7100262f040db8d9b17522d1c0338d90802b000454a8015082602dc5db83751782305c36b8060802b004c1bc8bc08027000454a84d1182e0182006c00102622c4c0008a95195a08a40808ac4800300747328a4700022c4c009800d002a278c0a9865f119500560008b130026291c314812f1589004e1fd801d001a00045898015177a032c6018a3908da33941c18387178206940618ac50026096c15581b50356278c5c587db16cd005622783fb003a003400a8bbf04ce0cfc7328f45006e2ee41b6841f01561bd437d86d50dce0d2c1a2831707be32341d284ed066a0e145e040379a661cd45f18dcf1cc6059a00ec01d177a106c1bb80370df21a2c0008153162500760658439003a117422f841b177200ec0008b13007e00f40058491001a054c343868d0daa32344068d07036a095201fc00d00022c4c4f1828909a500f62018455178100ee00e843917720da42058bb6803b106c21c8bb906d600340008b1302a61a4434383a50daa341c7798bb7062e3ba2006c01d148e0ee40008b13002a2efc006803b158a046404483bb077e232c5dc89e307f634cc03b8f451472339201dc015177e04bc1df89e2801b106c0008b13001a00d45de400d802a2efc21c800c803b0074207800116262ef4732841b006b0ddc453401d812200545df88fd189e) (ReplayFast.packedGroup 4 0x40018025101e005401388770bda003473f84fd0026318c025400180060054008802f001a03940fd82c31586005c0058000802f00bc0878115161e18a45204015901e009400a80170f6201340f140178022000c3fd40159c3630c4012880f0027004c2c287b0802700942c8879280230fec016800f801e004c407400f8fd60f6424487fb004a1ca43a38be1001e0fbc0088ccb0a0e1f32007c0250e521d1c5f0852f002a168c007886f18d1005601285830fe612ac2c887908027122c00e40118a5e169400740098b46126c2c2883c800f001c01b803b05ea1c740f080310a8e001c27e80111e5603c400480e501863ce2004c71d005e078401880070076088409b80b11a2613146888f16800f008c004800700a21672003c311001200e41108c9901ca07947938051000e151c38e81e1002e21a479580f1098a00bc036856102fe0054015815b09ca0082004c013007a151c00481e1061e352407284c50ac20794737803b0442123c2ba8f2b0e3a00bc01883a50046001c30785fd059a00842728f171a2201fc00b8869025605fc3868d7503e2007c60d8205011200fc1858b19006a00a201fc64d0d91007e0a886870d1a1a4c1858c8f1b3606d459c4013807a151c07284c5061e00ec1108d4900121c7401780310046183c166802109ca)) (q (ReplayFast.packedGroup 3 0x39401285810b62001c00085ef07ca1ca42a8874d0e8e2f8469e849704da184c181879303ca2f245b480f1003633b400c8265000a2fec2218d6b06b21fda001c001000e000c02c80250ffa002c00487b08007009400380030ffa35f43fd4007800e203a006c0110fea003c00a8025067e16b42c080130ff618144688747092e2ffc796800c80270b3401980030ff6009439480170a620e3c009401780221fd200ac0110fea00942a8880e802717bc3a787470a121bfc1688e5e802300043678051101e009439480470e8d003e2478001803a0002006c6ef0f25000600887fb101e000400787eb100a0e3467f87fc8003) (ReplayFast.packedGroup 0 0xc402848b0001000e00687cf0002000c247833e8007000424787fb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25916 : (runProg 6 (evenMask 217) (s25916,get4 s25916 0) p25916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h32 h40 h48 h64 h78 h91 h96 h110 h112 h114 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4441 u32 32) u48 48) u96 96) u112 112)
  have u66 := (R (R (R (R Z4442 u32 32) u48 48) u96 96) u112 112)
  have u3 := (R (R (R (R Z4443 u32 32) u48 48) u96 96) u112 112)
  have u67 := (R (R (R (R Z4444 u32 32) u48 48) u96 96) u112 112)
  have u79 := (R (R (R (R (R Z4984 u15 15) u32 32) u48 48) u96 96) u112 112)
  have u27 := (R (R (R (R (R Z5436 u32 32) u48 48) u91 91) u96 96) u112 112)
  have u50 := (R (R (R (R (R Z5632 u32 32) u48 48) u96 96) u112 112) u114 114)
  have u56 := (R (R (R (R (R Z5634 u32 32) u48 48) u96 96) u112 112) u120 120)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have good : Claims4 f s25916 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5622 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1113,Z7068,Z1113,Z1113⟩,(R u110 Z2163 110),(R (R (R Z3179 u46 46) u54 54) u64 64)⟩,⟨⟨(R u68 Z377 68),Z6174,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,(R Z7226 u64 64),Z1305,Z1305⟩,(R u110 Z2325 110),Z3443⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z6590,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1548 u96 96),Z7431,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R Z2716 u114 114),Z3735⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z6831,(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R u68 Z1854 68),Z7644,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 (R u50 Z2951 50) 57),(R (R Z5158 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5733 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,Z7095,Z1135,Z1135⟩,Z2196,Z3256⟩,⟨⟨(R u65 Z431 65),Z6302,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R Z7292 u64 64),Z1339,Z1339⟩,(R (R Z2426 u15 15) u48 48),Z3540⟩,⟨⟨(R u79 Z735 79),Z6722,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u65 Z1698 65),Z7466,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2751 117),Z3806⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6885,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u117 Z1917 117),(R Z7686 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z3010 57),(R (R Z5297 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5970,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R Z7127 u64 64),Z1176,Z1176⟩,Z2235,Z3323⟩,⟨⟨(R u79 Z532 79),Z6390,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1441 u91 91) u96 96),Z7351,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R u50 (R Z2581 u49 49) 50) u54 54),Z3601⟩,⟨⟨(R u79 Z751 79),Z6748,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,Z7514,Z1770,Z1770⟩,(R u117 Z2844 117),Z3862⟩,⟨⟨(R u68 Z1008 68),Z6939,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,(R Z7768 u64 64),Z1995,Z1995⟩,(R Z3074 u64 64),(R (R Z5383 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z303 u3 3) u8 8) u15 15),(R Z6098 u64 64),(R (R (R Z303 u3 3) u8 8) u15 15),(R (R (R Z303 u3 3) u8 8) u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z7172 u64 64),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2272,Z3384⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z6486,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1505,Z7403,Z1505,Z1505⟩,Z2663,Z3677⟩,⟨⟨(R Z833 u49 49),Z6785,(R Z833 u49 49),(R Z833 u49 49)⟩,⟨(R Z1815 u67 67),Z7578,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u121 Z2934 121),(R (R Z5066 u48 48) u112 112)⟩,⟨⟨(R u117 Z1064 117),(R Z6991 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2083,Z3098,(R (R Z5559 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5633 u32 32) u48 48) u96 96) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1117,Z7072,Z1117,Z1117⟩,(R u110 Z2169 110),Z3197⟩,⟨⟨(R u1 Z392 1),Z6234,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,(R Z7237 u64 64),Z1317,Z1317⟩,(R u110 (R u78 Z2381 78) 110),Z3470⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z6626 u64 64),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u27 Z1571 27),Z7436,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R u53 (R Z2736 u49 49) 53) u54 54),Z3756⟩,⟨⟨(R u27 Z919 27),Z6840,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R Z1865 u104 104),Z7650,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u57 (R u50 Z2955 50) 57),(R (R Z5201 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5780,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1156,(R Z7106 u64 64),Z1156,Z1156⟩,Z2212,Z3260⟩,⟨⟨(R (R (R Z462 u2 2) u12 12) u14 14),Z6316,(R (R (R Z462 u2 2) u12 12) u14 14),(R (R (R Z462 u2 2) u12 12) u14 14)⟩,⟨(R u27 Z1349 27),Z7304,(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2441,Z3563⟩,⟨⟨(R u79 Z739 79),Z6733,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1712,Z7481,Z1712,Z1712⟩,(R u117 Z2789 117),Z3829⟩,⟨⟨(R u4 Z978 4),Z6893,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u40 Z1937 40),(R Z7696 u64 64),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z5340 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u8 8) u14 14),Z6002,(R (R (R Z249 u2 2) u8 8) u14 14),(R (R (R Z249 u2 2) u8 8) u14 14)⟩,⟨Z1180,Z7143,Z1180,Z1180⟩,Z2239,Z3351⟩,⟨⟨(R u68 Z580 68),Z6406,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7369 u64 64),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2623,Z3609⟩,⟨⟨(R u79 Z755 79),Z6757,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u3 3),Z7531,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u117 Z2848 117),Z3874⟩,⟨⟨(R u68 Z1015 68),Z6948,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2021,Z7794,Z2021,Z2021⟩,Z3086,(R (R Z5402 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u79 Z316 79),Z6114,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1242 57),Z7186,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2284,Z3412⟩,⟨⟨(R u78 Z631 78),Z6494,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z7411,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u50 Z2668 50),Z3696⟩,⟨⟨(R u65 Z849 65),Z6801,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z7602,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2938 121),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z1070,Z7017,Z1070,Z1070⟩,(R u121 Z2112 121),Z3102,(R (R Z5588 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5645 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,Z7079,Z1123,Z1123⟩,Z2176,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z415 65),Z6262,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z7247 u64 64),Z1328,Z1328⟩,(R u110 (R u78 Z2393 78) 110),Z3475⟩,⟨⟨(R u78 Z695 78),(R Z6686 u64 64),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u79 Z1595 79),Z7451,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u117 Z2740 117),Z3778⟩,⟨⟨Z944,(R Z6855 u64 64),Z944,Z944⟩,⟨(R u117 Z1900 117),Z7662,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2976 121),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5821 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,Z7110,Z1162,Z1162⟩,Z2220,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u78 Z473 78),Z6342,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1394,(R Z7319 u64 64),Z1394,Z1394⟩,(R u79 Z2445 79),Z3583⟩,⟨⟨(R u79 Z743 79),Z6738,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1734 u2 2),Z7491,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u56 (R u53 Z2809 53) 56),Z3837⟩,⟨⟨(R u4 Z986 4),Z6905,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u110 Z1967 110),(R Z7731 u64 64),(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u121 Z3028 121),(R (R (R (R Z5345 u32 32) u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u78 Z256 78),(R Z6028 u64 64),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u56 Z1189 56),(R Z7151 u64 64),(R u56 Z1189 56),(R u56 Z1189 56)⟩,Z2244,Z3359⟩,⟨⟨(R u68 Z587 68),Z6442,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1455,Z7390,Z1455,Z1455⟩,Z2646,Z3637⟩,⟨⟨(R (R (R (R (R Z779 u8 8) u12 12) u14 14) u15 15) u32 32),Z6771,(R (R (R (R (R Z779 u8 8) u12 12) u14 14) u15 15) u32 32),(R (R (R (R (R Z779 u8 8) u12 12) u14 14) u15 15) u32 32)⟩,⟨Z1797,(R Z7560 u64 64),Z1797,Z1797⟩,(R u57 Z2914 57),Z3878⟩,⟨⟨(R u53 Z1027 53),Z6969,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2026 u104 104),Z7810,(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3090,(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨Z323,Z6130,Z323,Z323⟩,⟨(R u121 Z1271 121),Z7194,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2292,Z3418⟩,⟨⟨(R u79 Z637 79),(R Z6530 u64 64),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u78 Z1532 78),Z7421,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u56 (R u50 Z2679 50) 56),Z3719⟩,⟨⟨Z864,Z6806,Z864,Z864⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z7626 u64 64),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,(R u121 Z2942 121),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z1090,(R Z7036 u64 64),Z1090,Z1090⟩,(R u121 Z2123 121),(R u57 (R u53 Z3116 53) 57),(R (R Z5598 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5692 u48 48) u112 112),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1127,Z7084,Z1127,Z1127⟩,Z2186,Z3244⟩,⟨⟨(R u65 Z424 65),(R Z6290 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,Z7270,Z1335,Z1335⟩,Z2412,Z3495⟩,⟨⟨(R u78 Z699 78),Z6713,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u1 Z1663 1),Z7456,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2744 117),Z3786⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6876,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u117 Z1909 117),(R Z7672 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3000 57),(R (R Z5251 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5895,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1167,Z7118,Z1167,Z1167⟩,Z2224,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z490 u66 66),Z6358,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1409,Z7335,Z1409,Z1409⟩,(R u121 (R u117 Z2544 117) 121),Z3593⟩,⟨⟨(R u79 Z747 79),Z6743,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7503,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u53 Z2820 53),Z3858⟩,⟨⟨(R u68 Z999 68),Z6925,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,(R Z7753 u64 64),Z1977,Z1977⟩,(R Z3050 u91 91),Z5358⟩⟩,⟨⟨⟨(R u78 Z274 78),Z6066,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1211,Z7165,Z1211,Z1211⟩,(R (R Z2267 u12 12) u48 48),Z3376⟩,⟨⟨Z595,Z6454,Z595,Z595⟩,⟨Z1497,Z7399,Z1497,Z1497⟩,Z2658,Z3645⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z6779,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1805,Z7568,Z1805,Z1805⟩,(R u121 Z2930 121),Z3883⟩,⟨⟨(R u117 Z1056 117),Z6977,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z7832 u64 64),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,Z3094,Z5534⟩⟩,⟨⟨⟨(R u68 Z365 68),Z6150,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,Z7205,Z1288,Z1288⟩,(R Z2316 u46 46),Z3425⟩,⟨⟨(R u78 Z679 78),Z6562,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1536 78),Z7425,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2701,Z3727⟩,⟨⟨(R Z885 u2 2),Z6822,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u40 (R u4 Z1837 4) 40),Z7635,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,(R u57 Z2947 57),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨Z1104,(R Z7052 u64 64),Z1104,Z1104⟩,Z2131,(R u121 (R u117 Z3142 117) 121),(R (R Z5606 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5623 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,Z7069,Z1114,Z1114⟩,Z2164,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R Z384 u104 104),Z6202,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1310,Z7227,Z1310,Z1310⟩,(R u110 Z2326 110),Z3445⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z6602,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1553,Z7432,Z1553,Z1553⟩,(R Z2717 u120 120),Z3737⟩,⟨⟨(R (R Z914 u66 66) u114 114),Z6836,(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨(R u68 Z1859 68),Z7645,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2952 57),(R (R Z5165 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5737 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,Z7097,Z1137,Z1137⟩,Z2198,Z3257⟩,⟨⟨Z436,Z6306,Z436,Z436⟩,⟨Z1340,Z7294,Z1340,Z1340⟩,Z2438,Z3546⟩,⟨⟨(R u79 Z736 79),Z6724,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1700 65),(R Z7467 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2752 117),Z3823⟩,⟨⟨Z970,Z6886,Z970,Z970⟩,⟨Z1919,(R Z7687 u64 64),Z1919,Z1919⟩,(R u57 Z3011 57),(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5978,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,Z7128,Z1177,Z1177⟩,Z2236,Z3331⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6394,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7352 u64 64),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R (R u50 (R Z2582 u49 49) 50) u54 54),Z3602⟩,⟨⟨(R u79 Z752 79),Z6749,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,Z7520,Z1782,Z1782⟩,(R u117 Z2845 117),Z3866⟩,⟨⟨(R u68 Z1010 68),Z6944,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2014,(R Z7781 u64 64),Z2014,Z2014⟩,(R Z3075 u64 64),(R (R Z5390 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z306 u3 3) u8 8) u15 15),(R Z6100 u64 64),(R (R (R Z306 u3 3) u8 8) u15 15),(R (R (R Z306 u3 3) u8 8) u15 15)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7173,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2276,Z3385⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z6490 u64 64),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1507,Z7408,Z1507,Z1507⟩,Z2665,Z3690⟩,⟨⟨(R u65 Z840 65),Z6791,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u67 67),Z7586,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u121 Z2935 121),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R u117 Z1065 117),(R Z7000 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u57 Z2086 57),Z3099,Z5564⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R (R Z5635 u32 32) u48 48) u96 96) u112 112),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1118,Z7073,Z1118,Z1118⟩,(R u110 Z2173 110),(R u110 Z3200 110)⟩,⟨⟨(R u1 Z395 1),Z6238,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1319,Z7238,Z1319,Z1319⟩,(R u110 (R u78 Z2383 78) 110),Z3471⟩,⟨⟨(R u78 Z692 78),Z6642,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1577 u15 15) u32 32),Z7441,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,(R u117 Z2737 117),Z3757⟩,⟨⟨(R u27 Z922 27),Z6846,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1871,(R Z7651 u64 64),Z1871,Z1871⟩,(R u57 Z2956 57),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5789 u48 48) u112 112),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1158,Z7107,Z1158,Z1158⟩,Z2216,Z3261⟩,⟨⟨(R (R Z465 u2 2) u14 14),Z6318,(R (R Z465 u2 2) u14 14),(R (R Z465 u2 2) u14 14)⟩,⟨(R u27 Z1353 27),Z7305,(R u27 Z1353 27),(R u27 Z1353 27)⟩,(R u79 Z2442 79),Z3568⟩,⟨⟨(R u79 Z740 79),Z6734,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1717,Z7486,Z1717,Z1717⟩,(R (R Z2805 u114 114) u120 120),Z3830⟩,⟨⟨(R u4 Z980 4),Z6896,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7703,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z5341 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z250 u2 2) u8 8) u14 14),Z6018,(R (R (R Z250 u2 2) u8 8) u14 14),(R (R (R Z250 u2 2) u8 8) u14 14)⟩,⟨Z1181,(R Z7144 u64 64),Z1181,Z1181⟩,Z2240,Z3352⟩,⟨⟨(R u68 Z581 68),Z6410,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1446 u96 96),(R Z7376 u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R Z2634 u49 49),Z3611⟩,⟨⟨(R u79 Z756 79),Z6762,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1790 u3 3),Z7537,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u56 (R u40 Z2865 40) 56),Z3875⟩,⟨⟨(R u68 Z1016 68),Z6954,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2022,(R Z7795 u64 64),Z2022,Z2022⟩,Z3087,(R (R Z5509 u32 32) u96 96)⟩⟩,⟨⟨⟨Z317,Z6118,Z317,Z317⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7187 u64 64),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R Z2289 u112 112),Z3413⟩,⟨⟨(R u78 Z632 78),Z6502,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1523 u14 14) u32 32),Z7412,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,(R u56 Z2671 56),Z3710⟩,⟨⟨(R u65 Z851 65),Z6803,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z7603,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,(R u121 Z2939 121),Z5104⟩,⟨⟨Z1076,(R Z7021 u64 64),Z1076,Z1076⟩,(R u121 Z2117 121),Z3103,(R (R (R (R Z5591 u32 32) u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5650 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z7080,Z1124,Z1124⟩,Z2177,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z418 65),Z6266,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1329,Z7255,Z1329,Z1329⟩,(R u110 (R u78 Z2394 78) 110),Z3485⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z6702,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u79 Z1599 79),(R Z7452 u64 64),(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R u117 Z2741 117),Z3780⟩,⟨⟨Z947,(R Z6862 u64 64),Z947,Z947⟩,⟨(R u117 Z1903 117),Z7665,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2979 121),(R (R (R (R Z5240 u32 32) u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5822 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,Z7113,Z1163,Z1163⟩,Z2221,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z476,(R Z6348 u64 64),Z476,Z476⟩,⟨(R u27 Z1396 27),Z7330,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u79 Z2446 79),Z3585⟩,⟨⟨(R u79 Z744 79),Z6739,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1740,Z7496,Z1740,Z1740⟩,(R u56 (R u53 Z2810 53) 56),Z3839⟩,⟨⟨(R u4 Z987 4),Z6909,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u110 Z1968 110),(R Z7732 u64 64),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u121 Z3036 121),(R (R Z5347 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z6038,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u56 Z1195 56),Z7153,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2245,Z3372⟩,⟨⟨(R u68 Z589 68),(R Z6446 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1469,(R Z7396 u64 64),Z1469,Z1469⟩,Z2647,Z3641⟩,⟨⟨(R (R (R (R (R Z780 u8 8) u12 12) u14 14) u15 15) u48 48),Z6776,(R (R (R (R (R Z780 u8 8) u12 12) u14 14) u15 15) u48 48),(R (R (R (R (R Z780 u8 8) u12 12) u14 14) u15 15) u48 48)⟩,⟨Z1799,(R Z7565 u64 64),Z1799,Z1799⟩,(R u57 Z2917 57),Z3880⟩,⟨⟨(R u53 Z1032 53),Z6972,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2027 u104 104),(R Z7816 u64 64),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3091,(R (R Z5518 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u79 Z327 79),Z6134,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1279 121),Z7200,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2293 u112 112),Z3420⟩,⟨⟨(R u79 Z638 79),Z6538,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1533,(R Z7422 u64 64),Z1533,Z1533⟩,(R u50 Z2680 50),Z3722⟩,⟨⟨Z865,Z6818,Z865,Z865⟩,⟨(R u4 Z1833 4),(R Z7632 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2943 121),(R (R (R (R Z5120 u32 32) u48 48) u96 96) u112 112)⟩,⟨⟨Z1093,Z7038,Z1093,Z1093⟩,(R u121 Z2125 121),(R u57 (R u53 Z3122 53) 57),(R (R Z5599 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z5699,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1128,Z7090,Z1128,Z1128⟩,Z2189,Z3245⟩,⟨⟨(R u65 Z427 65),(R Z6292 u64 64),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,(R Z7271 u64 64),Z1336,Z1336⟩,Z2413,Z3531⟩,⟨⟨(R u79 Z732 79),Z6715,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1689 65),Z7459,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2745 117),Z3787⟩,⟨⟨(R Z966 u67 67),(R Z6877 u64 64),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u117 Z1911 117),Z7679,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3001 57),(R (R Z5261 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5954,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,Z7120,Z1169,Z1169⟩,Z2225,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z493,Z6362,Z493,Z493⟩,⟨(R (R Z1420 u12 12) u32 32),Z7338,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3594⟩,⟨⟨(R u79 Z748 79),Z6745,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7510,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u53 Z2821 53),Z3859⟩,⟨⟨(R u68 Z1002 68),Z6929,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z1982 40),Z7761,(R u40 Z1982 40),(R u40 Z1982 40)⟩,Z3052,(R (R Z5366 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6074,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R Z1229 u96 96),(R Z7166 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2268 u12 12) u48 48),Z3378⟩,⟨⟨Z599,Z6456,Z599,Z599⟩,⟨Z1498,Z7400,Z1498,Z1498⟩,Z2659,Z3647⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z6780,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1808,Z7573,Z1808,Z1808⟩,(R u121 Z2931 121),Z3884⟩,⟨⟨(R u117 Z1058 117),Z6979,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z7847 u64 64),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3095,(R (R Z5535 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z366 68),Z6162,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R Z7214 u64 64),Z1299,Z1299⟩,(R Z2318 u46 46),Z3427⟩,⟨⟨(R u78 Z680 78),(R Z6566 u64 64),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1543 78),Z7426,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R (R Z2713 u114 114) u120 120),Z3729⟩,⟨⟨Z895,Z6824,Z895,Z895⟩,⟨(R u4 Z1838 4),Z7641,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 (R u50 Z2948 50) 57),Z5136⟩,⟨⟨Z1105,Z7056,Z1105,Z1105⟩,Z2136,(R u121 (R u117 Z3148 117) 121),(R (R (R (R Z5610 u32 32) u48 48) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5625 u32 32) u48 48) u96 96) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1115,Z7070,Z1115,Z1115⟩,Z2166,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z387,Z6222,Z387,Z387⟩,⟨Z1315,Z7228,Z1315,Z1315⟩,Z2334,Z3446⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z6610,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u27 Z1564 27),(R Z7433 u64 64),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2718 u114 114) u120 120),Z3738⟩,⟨⟨(R (R Z915 u66 66) u114 114),Z6837,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R u68 Z1860 68),Z7647,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2953 57),(R (R Z5173 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5745,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,Z7102,Z1146,Z1146⟩,Z2207,Z3258⟩,⟨⟨Z440,Z6310,Z440,Z440⟩,⟨(R u27 Z1346 27),Z7295,(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2439,Z3547⟩,⟨⟨(R u79 Z737 79),(R Z6730 u64 64),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1703 65),Z7472,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2787 117),Z3827⟩,⟨⟨(R u4 Z973 4),Z6891,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z7688,Z1924,Z1924⟩,(R u57 (R u27 Z3012 27) 57),Z5329⟩⟩,⟨⟨⟨Z225,Z5990,Z225,Z225⟩,⟨Z1178,Z7135,Z1178,Z1178⟩,Z2237,Z3337⟩,⟨⟨(R u68 Z574 68),(R Z6398 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7361 u64 64),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R (R u50 (R Z2585 u49 49) 50) u54 54),Z3603⟩,⟨⟨(R u79 Z753 79),Z6750,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u3 3),Z7529,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u117 Z2846 117),Z3868⟩,⟨⟨(R u68 Z1012 68),(R Z6945 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2016,Z7788,Z2016,Z2016⟩,Z3084,(R (R Z5398 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z307 u3 3) u15 15),Z6106,(R (R Z307 u3 3) u15 15),(R (R Z307 u3 3) u15 15)⟩,⟨Z1235,Z7174,Z1235,Z1235⟩,Z2278,Z3386⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z6491 u64 64),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1509,Z7409,Z1509,Z1509⟩,Z2666,Z3691⟩,⟨⟨(R u65 Z843 65),(R Z6792 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u67 67),(R Z7587 u64 64),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u121 Z2936 121),Z5076⟩,⟨⟨(R u117 Z1067 117),Z7007,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 Z2089 57),Z3100,(R (R Z5571 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5636 u32 32) u48 48) u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,Z7074,Z1120,Z1120⟩,(R u110 Z2174 110),Z3206⟩,⟨⟨(R u1 Z396 1),Z6254,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1322,Z7240,Z1322,Z1322⟩,(R u110 (R u78 Z2384 78) 110),Z3472⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z6650 u64 64),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u79 Z1593 79),Z7442,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u117 Z2738 117),Z3763⟩,⟨⟨(R u27 Z928 27),(R Z6847 u64 64),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u53 Z1879 53),Z7652,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2973 121),(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R Z5800 u48 48) u112 112),Z175,Z175⟩,⟨Z1160,Z7108,Z1160,Z1160⟩,Z2217,Z3263⟩,⟨⟨(R (R (R Z466 u2 2) u12 12) u14 14),Z6322,(R (R (R Z466 u2 2) u12 12) u14 14),(R (R (R Z466 u2 2) u12 12) u14 14)⟩,⟨(R u27 Z1358 27),(R Z7306 u64 64),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u79 Z2443 79),Z3575⟩,⟨⟨(R u79 Z741 79),Z6736,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u50 Z1726 50),(R Z7487 u64 64),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R u56 (R u53 Z2807 53) 56),Z3833⟩,⟨⟨(R u4 Z982 4),Z6899,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u110 Z1955 110),(R Z7704 u64 64),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u121 Z3026 121),(R (R Z5342 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z6022,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1182,Z7145,Z1182,Z1182⟩,Z2241,Z3353⟩,⟨⟨(R u68 Z583 68),Z6418,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z7380,Z1447,Z1447⟩,(R Z2635 u49 49),Z3613⟩,⟨⟨(R u79 Z757 79),(R Z6763 u64 64),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1792,(R Z7551 u64 64),Z1792,Z1792⟩,(R u56 (R u40 Z2878 40) 56),Z3876⟩,⟨⟨Z1018,Z6957,Z1018,Z1018⟩,⟨(R Z2024 u104 104),(R Z7796 u64 64),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3088,(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u79 Z321 79),Z6122,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1268 121),Z7189,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2290 u112 112),Z3415⟩,⟨⟨(R u78 Z633 78),Z6514,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1525 u14 14),Z7414,(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u56 Z2673 56),Z3713⟩,⟨⟨(R u65 Z854 65),Z6804,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),(R Z7617 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2940 121),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z1087,(R Z7030 u64 64),Z1087,Z1087⟩,(R u121 Z2119 121),Z3104,(R (R Z5596 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5688 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z7081 u64 64),Z1125,Z1125⟩,(R u110 Z2180 110),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z421 65),Z6274,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,(R Z7256 u64 64),Z1330,Z1330⟩,(R (R u110 Z2395 110) u112 112),Z3489⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z6710 u64 64),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7453,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u117 Z2742 117),Z3782⟩,⟨⟨Z950,Z6864,Z950,Z950⟩,⟨(R u117 Z1905 117),(R Z7666 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2982 121),(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5845 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,Z7116,Z1164,Z1164⟩,Z2222,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u78 Z478 78),Z6350,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u27 Z1398 27),Z7333,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u79 Z2447 79),Z3586⟩,⟨⟨(R u79 Z745 79),Z6740,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1760 u66 66),Z7501,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u53 Z2817 53),Z3840⟩,⟨⟨(R u4 Z989 4),(R Z6916 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u110 Z1970 110),(R Z7740 u64 64),(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u121 Z3037 121),(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z263 78),Z6042,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1203 u8 8) u32 32),Z7156,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,(R (R Z2264 u12 12) u48 48),Z3373⟩,⟨⟨(R u68 Z590 68),(R Z6448 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1495,(R Z7397 u64 64),Z1495,Z1495⟩,Z2648,Z3642⟩,⟨⟨(R (R (R (R (R Z783 u8 8) u12 12) u15 15) u32 32) u48 48),Z6777,(R (R (R (R (R Z783 u8 8) u12 12) u15 15) u32 32) u48 48),(R (R (R (R (R Z783 u8 8) u12 12) u15 15) u32 32) u48 48)⟩,⟨Z1802,(R Z7566 u64 64),Z1802,Z1802⟩,(R u57 Z2921 57),Z3881⟩,⟨⟨(R u53 Z1038 53),Z6974,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2028 u104 104),(R Z7817 u64 64),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3092,(R (R Z5519 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z6138,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u121 Z1280 121),(R Z7201 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2294 u112 112),Z3422⟩,⟨⟨(R u79 Z640 79),Z6550,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u78 Z1534 78),Z7423,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u56 Z2684 56),Z3725⟩,⟨⟨(R u50 Z879 50),Z6819,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u4 Z1834 4),Z7633,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2944 121),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R Z1098 u54 54),Z7046,(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R u121 Z2126 121),(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z5601 u32 32) u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12),(R (R Z5718 u48 48) u112 112),(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12),(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12)⟩,⟨Z1129,Z7093,Z1129,Z1129⟩,Z2193,Z3246⟩,⟨⟨(R u65 Z428 65),Z6294,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,(R Z7277 u64 64),Z1337,Z1337⟩,Z2415,Z3538⟩,⟨⟨(R u79 Z733 79),Z6719,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1692 65),(R Z7460 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2747 117),Z3801⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z6882 u64 64),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u117 Z1913 117),Z7680,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z3002 57),Z5263⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5958,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,Z7121,Z1172,Z1172⟩,Z2230,Z3317⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z6370,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1435,Z7341,Z1435,Z1435⟩,(R u121 (R u117 Z2551 117) 121),Z3596⟩,⟨⟨(R u79 Z749 79),Z6746,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1764 u66 66) u114 114),(R Z7511 u64 64),(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,(R u53 Z2822 53),Z3860⟩,⟨⟨(R u68 Z1004 68),(R Z6931 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u40 Z1984 40),(R Z7762 u64 64),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z3072,Z5371⟩⟩,⟨⟨⟨Z281,Z6082,Z281,Z281⟩,⟨(R (R Z1230 u96 96) u120 120),Z7170,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2270,Z3380⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z6459,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1499,Z7401,Z1499,Z1499⟩,Z2660,Z3651⟩,⟨⟨Z811,Z6781,Z811,Z811⟩,⟨(R Z1813 u67 67),Z7576,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u121 Z2932 121),Z3885⟩,⟨⟨(R u117 Z1059 117),(R Z6981 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z7852 u64 64),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3096,(R (R Z5544 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z371 68),(R Z6166 u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,Z7216,Z1300,Z1300⟩,(R Z2320 u46 46),Z3430⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z6568 u64 64),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u78 Z1545 78),Z7427,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R (R Z2714 u114 114) u120 120),Z3732⟩,⟨⟨Z901,Z6827,Z901,Z901⟩,⟨(R u68 Z1848 68),(R Z7642 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2949 57),(R (R Z5141 u48 48) u112 112)⟩,⟨⟨Z1107,Z7066,Z1107,Z1107⟩,Z2151,(R u121 (R u117 Z3149 117) 121),(R (R (R (R Z5618 u32 32) u48 48) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5627 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1116,Z7071,Z1116,Z1116⟩,(R u110 Z2167 110),(R (R Z3183 u46 46) u54 54)⟩,⟨⟨(R u1 Z389 1),(R Z6230 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,Z7230,Z1316,Z1316⟩,Z2347,Z3469⟩,⟨⟨(R u78 Z689 78),Z6622,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u27 Z1566 27),Z7434,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u53 Z2728 53),Z3739⟩,⟨⟨(R (R Z916 u66 66) u114 114),(R Z6838 u64 64),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨(R u68 Z1864 68),Z7649,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 (R u50 Z2954 50) 57),(R (R Z5177 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5773 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,Z7105,Z1151,Z1151⟩,Z2210,Z3259⟩,⟨⟨(R (R (R Z461 u2 2) u12 12) u14 14),Z6314,(R (R (R Z461 u2 2) u12 12) u14 14),(R (R (R Z461 u2 2) u12 12) u14 14)⟩,⟨(R u27 Z1347 27),Z7296,(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R u79 Z2440 79),Z3548⟩,⟨⟨(R u79 Z738 79),Z6732,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1706,(R Z7473 u64 64),Z1706,Z1706⟩,(R u117 Z2788 117),Z3828⟩,⟨⟨(R u4 Z976 4),Z6892,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,Z7695,Z1931,Z1931⟩,(R u57 Z3013 57),(R (R Z5333 u48 48) u112 112)⟩⟩,⟨⟨⟨Z228,Z5998,Z228,Z228⟩,⟨Z1179,(R Z7136 u64 64),Z1179,Z1179⟩,Z2238,Z3341⟩,⟨⟨(R u68 Z577 68),Z6402,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1444 u91 91),Z7368,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2613,Z3606⟩,⟨⟨(R u79 Z754 79),Z6752,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u3 3),(R Z7530 u64 64),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u117 Z2847 117),Z3873⟩,⟨⟨(R u68 Z1013 68),Z6947,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2020,(R Z7790 u64 64),Z2020,Z2020⟩,Z3085,(R (R Z5401 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u79 Z315 79),Z6110,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7177,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2282,Z3390⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z6492 u64 64),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1518,(R Z7410 u64 64),Z1518,Z1518⟩,(R u56 (R u50 Z2667 50) 56),Z3692⟩,⟨⟨(R u65 Z845 65),Z6795,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z7596 u64 64),Z1818,Z1818⟩,(R u121 Z2937 121),Z5077⟩,⟨⟨(R u117 Z1069 117),(R Z7015 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u57 Z2095 57),Z3101,(R (R Z5587 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5637 u32 32) u48 48) u96 96) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,Z7075,Z1121,Z1121⟩,(R u110 Z2175 110),Z3211⟩,⟨⟨(R u1 Z398 1),Z6258,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,Z7246,Z1325,Z1325⟩,(R u110 (R u78 Z2392 78) 110),Z3473⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z6682,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1594,(R Z7443 u64 64),Z1594,Z1594⟩,(R u117 Z2739 117),Z3775⟩,⟨⟨(R u27 Z935 27),Z6848,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u53 Z1885 53),(R Z7659 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2975 121),(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5801 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,Z7109,Z1161,Z1161⟩,Z2219,Z3291⟩,⟨⟨(R u78 Z472 78),Z6330,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u27 Z1363 27),Z7308,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2444,Z3577⟩,⟨⟨(R u79 Z742 79),Z6737,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u50 Z1729 50),(R Z7488 u64 64),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u56 (R u53 Z2808 53) 56),Z3835⟩,⟨⟨(R u4 Z984 4),(R Z6900 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u110 Z1959 110),Z7710,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u121 Z3027 121),(R (R Z5343 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u8 8) u14 14),(R Z6026 u64 64),(R (R (R Z254 u2 2) u8 8) u14 14),(R (R (R Z254 u2 2) u8 8) u14 14)⟩,⟨(R u56 Z1186 56),Z7150,(R u56 Z1186 56),(R u56 Z1186 56)⟩,Z2242,Z3355⟩,⟨⟨(R u68 Z586 68),Z6438,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,(R Z7382 u64 64),Z1450,Z1450⟩,(R Z2639 u49 49),Z3620⟩,⟨⟨Z758,Z6767,Z758,Z758⟩,⟨Z1794,Z7559,Z1794,Z1794⟩,(R (R u56 (R Z2881 u54 54) 56) u64 64),Z3877⟩,⟨⟨Z1023,(R Z6958 u64 64),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z7801,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3089,(R (R (R (R Z5514 u32 32) u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u79 Z322 79),Z6126,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1270 121),Z7190,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2291 u112 112),Z3417⟩,⟨⟨(R u78 Z634 78),Z6526,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z7420,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u56 (R u50 Z2677 50) 56),Z3718⟩,⟨⟨Z859,(R Z6805 u64 64),Z859,Z859⟩,⟨(R u4 Z1828 4),Z7625,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2941 121),(R (R Z5117 u32 32) u96 96)⟩,⟨⟨Z1088,(R Z7035 u64 64),Z1088,Z1088⟩,(R u121 Z2121 121),(R u57 (R u53 Z3110 53) 57),(R (R Z5597 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5691 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,Z7083,Z1126,Z1126⟩,(R u110 Z2181 110),Z3243⟩,⟨⟨(R u65 Z422 65),Z6286,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1334,(R Z7264 u64 64),Z1334,Z1334⟩,Z2401,Z3493⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z6712 u64 64),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1659,Z7454,Z1659,Z1659⟩,(R u117 Z2743 117),Z3784⟩,⟨⟨Z956,(R Z6868 u64 64),Z956,Z956⟩,⟨(R u117 Z1907 117),Z7671,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2999,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5846 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,(R Z7117 u64 64),Z1165,Z1165⟩,Z2223,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z485 78),Z6354,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u27 Z1403 27),Z7334,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2448 u112 112),Z3589⟩,⟨⟨(R u79 Z746 79),Z6741,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7502,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u53 Z2819 53),Z3854⟩,⟨⟨(R u4 Z990 4),Z6920,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1973 u104 104),(R Z7747 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z3039 121),(R (R Z5356 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u78 Z268 78),Z6062,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1209,(R Z7157 u64 64),Z1209,Z1209⟩,(R Z2266 u12 12),Z3375⟩,⟨⟨(R u68 Z592 68),Z6450,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,Z7398,Z1496,Z1496⟩,Z2649,Z3644⟩,⟨⟨(R (R (R (R (R Z784 u8 8) u12 12) u14 14) u32 32) u48 48),(R Z6778 u64 64),(R (R (R (R (R Z784 u8 8) u12 12) u14 14) u32 32) u48 48),(R (R (R (R (R Z784 u8 8) u12 12) u14 14) u32 32) u48 48)⟩,⟨Z1803,Z7567,Z1803,Z1803⟩,(R u57 (R Z2929 u49 49) 57),Z3882⟩,⟨⟨(R u117 Z1053 117),Z6975,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2029,(R Z7831 u64 64),Z2029,Z2029⟩,Z3093,(R (R Z5525 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z361 68),Z6142,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),Z7204,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2295,Z3424⟩,⟨⟨(R u79 Z641 79),Z6558,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1535,Z7424,Z1535,Z1535⟩,Z2700,Z3726⟩,⟨⟨(R u50 Z882 50),Z6821,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u40 (R u4 Z1836 4) 40),Z7634,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,(R u121 Z2945 121),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z1103,Z7051,Z1103,Z1103⟩,(R u121 Z2128 121),(R u121 (R u117 Z3136 117) 121),(R (R Z5603 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z5725 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R Z7094 u64 64),Z1134,Z1134⟩,Z2194,Z3247⟩,⟨⟨(R u65 Z430 65),Z6298,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R Z7291 u64 64),Z1338,Z1338⟩,Z2418,Z3539⟩,⟨⟨(R u79 Z734 79),Z6721,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1694 65),Z7461,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2748 117),Z3803⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R Z6883 u64 64),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R u117 Z1914 117),(R Z7681 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z5296 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5966,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1174,Z7126,Z1174,Z1174⟩,Z2233,Z3319⟩,⟨⟨(R u79 Z526 79),Z6382,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1436,(R Z7342 u64 64),Z1436,Z1436⟩,(R u50 Z2576 50),Z3599⟩,⟨⟨(R u79 Z750 79),(R Z6747 u64 64),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z7512,Z1765,Z1765⟩,(R u117 Z2843 117),Z3861⟩,⟨⟨(R u68 Z1006 68),Z6934,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u40 Z1986 40),(R Z7767 u64 64),(R u40 Z1986 40),(R u40 Z1986 40)⟩,(R Z3073 u64 64),(R (R Z5375 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u8 8) u15 15),Z6090,(R (R (R Z302 u3 3) u8 8) u15 15),(R (R (R Z302 u3 3) u8 8) u15 15)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z7171 u64 64),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2271,Z3382⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z6462,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1500,Z7402,Z1500,Z1500⟩,Z2661,Z3675⟩,⟨⟨(R u1 Z814 1),Z6782,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u67 67),(R Z7577 u64 64),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 Z2933 121),Z3886⟩,⟨⟨(R u117 Z1062 117),Z6990,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R u40 (R Z2052 u8 8) 40) u48 48),Z3097,(R (R Z5552 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z372 68),(R Z6168 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,Z7225,Z1302,Z1302⟩,(R u110 Z2322 110),Z3441⟩,⟨⟨(R u78 Z683 78),Z6582,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1546 78),Z7429,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R (R Z2715 u114 114) u120 120),Z3733⟩,⟨⟨(R Z911 u66 66),(R Z6828 u64 64),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1853 68),Z7643,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2950 57),Z5146⟩,⟨⟨Z1108,(R Z7067 u64 64),Z1108,Z1108⟩,(R Z2157 u46 46),Z3158,(R (R Z5620 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25916 ok25916)
