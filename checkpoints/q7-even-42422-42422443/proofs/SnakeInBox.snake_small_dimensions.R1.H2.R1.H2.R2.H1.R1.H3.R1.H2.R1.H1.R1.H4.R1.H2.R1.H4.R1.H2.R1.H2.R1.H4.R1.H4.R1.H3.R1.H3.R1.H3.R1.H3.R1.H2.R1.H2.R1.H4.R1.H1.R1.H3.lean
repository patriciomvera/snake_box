import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s38826 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391803) (lf 7674539170375017906196) (lf 286739)) (node (lf 127005875298467) (lf 1035951068658057312) (lf 7305793459875714990136) (lf 127005875298467)) (node (lf 15638143177) (lf 8412724203990356328502) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803303) (lf 1044959919126413348) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476770955) (lf 3285391) (lf 8560289130689348747284) (lf 11476770955)) (node (lf 1450033) (lf 8264979109117012951084) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 1026932871938080844) (lf 132505178579089) (lf 132505178579089)) (node (lf 909415) (lf 7674512144379207122956) (lf 909415) (lf 909415))) (node (node (lf 3556974613) (lf 112159246352430) (lf 7305631313796454940698) (lf 3556974613)) (node (lf 7010591510958326464662) (lf 963872580610506798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 1117019159478976596) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549813) (lf 8560145011103226118156) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375612443) (lf 1035930177802911802) (lf 8560145022098342395936) (lf 6375612443)) (node (lf 1564857) (lf 9150503893848021368884) (lf 1564857) (lf 1564857)) (node (lf 6510288929) (lf 1022413881966198798) (lf 6510288929) (lf 6510288929)) (node (lf 3514795) (lf 7674566188674247294990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3457357) (lf 6493992585651732906004) (lf 1597603)) (node (lf 7046897705) (lf 1135032459349426276) (lf 882809986743828542) (lf 7046897705)) (node (lf 59929625501773) (lf 7896125300132025040954) (lf 59929625501773) (lf 59929625501773)) (node (lf 9150666052579047833768) (lf 1022424879901212728) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918813498284261508) (lf 3391869) (lf 6789122477532624715798) (lf 918813498284261508)) (node (lf 3959857203) (lf 1026915279751987244) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 8855464088253328293964) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 5903651734897633214476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963853893275631750) (lf 819754097153851444) (lf 828747000005984282) (lf 963853893275631750)) (node (lf 136901614297269) (lf 123151745400878) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454570648) (lf 9150666042126304673878) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130743) (lf 1044912086343974924) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375858191) (lf 1008918475777507404) (lf 8191327234213792120864) (lf 6375858191)) (node (lf 14161600707) (lf 8855401024664405458996) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 1022424877485293588) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 792711605917188110) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3424599) (lf 7674638249566820237332) (lf 1237127)) (node (lf 3959775267) (lf 819749693805674540) (lf 972885277826285636) (lf 3959775267)) (node (lf 1062963875027697860) (lf 1080966172667183162) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958059) (lf 1022435875957178438) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 131950321729543) (lf 8191102048734865047574) (lf 5435957263)) (node (lf 1482805) (lf 9150593961442522431532) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 1035945568885194830) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 720652912367501324) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 1135006071204577332) (lf 6493992592248802672672) (lf 10805780631)) (node (lf 11584834533905444192282) (lf 1080989262411497518) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 68725718556749) (lf 9150666049822886068324) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905641238713) (lf 8559955861018387841038) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476967587) (lf 136348502523982) (lf 882795693092667428) (lf 11476967587)) (node (lf 1026932878448541828) (lf 9298276004821570879540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 1022431474689376278) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 882783598464761870) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3457381) (lf 8560145015501272629268) (lf 1187973)) (node (lf 11611234445) (lf 8264952087519248678956) (lf 8560289168072744091736) (lf 11611234445)) (node (lf 1712209) (lf 9150611983537613340730) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 5903597691702104670220) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 1026915279751708679) (lf 8560145016600784257046) (lf 14027202705)) (node (lf 134702322458773) (lf 1008905279020367918) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1008923970718318676) (lf 122610110881943) (lf 122610110881943)) (node (lf 1108019663920054450) (lf 792710506405560332) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214813709) (lf 1116992772072472630) (lf 792721501521838112) (lf 2214813709)) (node (lf 2072749) (lf 7527109350565335220276) (lf 2072749) (lf 2072749)) (node (lf 1843297) (lf 1022413881831981068) (lf 1843297) (lf 1843297)) (node (lf 1024121) (lf 6051225688587089690638) (lf 1024121) (lf 1024121))) (node (node (lf 125906229436579) (lf 136348502523988) (lf 7969849220534656024624) (lf 125906229436579)) (node (lf 7047028807) (lf 9298077847537477845046) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 1022413883174158368) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326257) (lf 6051207677487115059220) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 6051252713483388846100) (lf 1204357)) (node (lf 1035927981128999046) (lf 1080987064931844192) (lf 8191237175415384080440) (lf 1035927981128999046)) (node (lf 13758980291) (lf 9298167919530025418806) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 1022424878693253158) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624270987) (lf 3391859) (lf 6789095455934860443670) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 9150422824656682041388) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1008921229187940496) (lf 1135019264605585484) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 909359) (lf 8559955859918876213260) (lf 909359) (lf 909359))) (node (node (lf 99516071190675) (lf 117656670355502) (lf 8191075029336124031002) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 1080966172666970158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 1135043453861691476) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 991351) (lf 8191237151226128269324) (lf 991351) (lf 991351))) (node (node (lf 4228128783) (lf 1116994971095728186) (lf 882793494069411872) (lf 4228128783)) (node (lf 12819243169) (lf 1008905279020580916) (lf 12819243169) (lf 12819243169)) (node (lf 123710025179297) (lf 1022431474152505358) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211529) (lf 8560009904213916385294) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3440975) (lf 7305649324896429572116) (lf 172037)) (node (lf 15637749927) (lf 1117019160485757030) (lf 936853182272372798) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 8855355991966666555450) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893003) (lf 1044959920468590648) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3506557) (lf 7674566193072293806102) (lf 1171471)) (node (lf 3959840803) (lf 1008900880974118956) (lf 3959840803) (lf 3959840803)) (node (lf 48933972369429) (lf 9298194953222417596492) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057660081) (lf 7674539165976971395084) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 98964972617780) (lf 8191210137324945391642) (lf 1253401)) (node (lf 136901614297257) (lf 125351037141038) (lf 136901614297257) (lf 136901614297257)) (node (lf 14967005339) (lf 8855464099248444571744) (lf 14967005339) (lf 14967005339)) (node (lf 1117028512710705334) (lf 5903624714399380570126) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10551960982613441822734) (lf 1080976069815566412) (lf 7010510435711887654948) (lf 10551960982613441822734)) (node (lf 55530236715075) (lf 8486511179185817124916) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876069) (lf 81370504986644) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 7305739393590442262542) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598021) (lf 3211609) (lf 7010591491709087449108) (lf 598021)) (node (lf 11611234443) (lf 94563637510188) (lf 936857580318883910) (lf 11611234443)) (node (lf 1062962225558880396) (lf 8412679170193105797178) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1071986468854513834) (lf 1022435876628267088) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288604689) (lf 819749699107340332) (lf 8560081966206000955414) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 9150611975841031946284) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106488855) (lf 1026943867054456910) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 6493992581253686394892) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 918834388602028086) (lf 7674584212968361459744) (lf 12416393365)) (node (lf 12550824091) (lf 1117024657037197358) (lf 12550824091) (lf 12550824091)) (node (lf 1826911) (lf 9298240003512342544486) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 6124994650483552600078) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8338730055520019054755) (lf 123151745449989) (lf 1044925280483508260) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 8412553067204515938358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1044959918186889238) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 891790797719519246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253521) (lf 3408231) (lf 8191237155624174780436) (lf 1253521)) (node (lf 15906250925) (lf 9297969755648862617644) (lf 15906250925) (lf 15906250925)) (node (lf 62128917192783) (lf 9298194943326812946490) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 7010402336126691033100) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 1080958477629521964) (lf 891795195766030358) (lf 1812127763)) (node (lf 34638441930775) (lf 837769590141796398) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 1117010363385823316) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131093) (lf 7231952416195958210572) (lf 8121131093) (lf 8121131093))) (node (node (lf 6241345549) (lf 918836587491065914) (lf 7305739403486046912544) (lf 6241345549)) (node (lf 34638576148527) (lf 8264979113515059462196) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690051105) (lf 1022425976460066828) (lf 53332690051105) (lf 53332690051105)) (node (lf 991329) (lf 7010456380421731205134) (lf 991329) (lf 991329))) (node (node (lf 8412526037914533249156) (lf 1026938371710943318) (lf 882802290162434096) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 963870381587464246) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 1022425977802244128) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 7010438369321756573716) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 7231844334202947633172) (lf 1204359)) (node (lf 3288670247) (lf 1135030260460388448) (lf 8191291218610912624696) (lf 3288670247)) (node (lf 1663115) (lf 9298185933928534933558) (lf 1663115) (lf 1663115)) (node (lf 136904835899593) (lf 1044959919260631078) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5167489035) (lf 3539315) (lf 7674539171474529533974) (lf 5167489035)) (node (lf 11879686289) (lf 7896125292435443646508) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609772716176) (lf 8855401037858544992332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 6124994649384040972300) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 125353251864622) (lf 7010510430214329516058) (lf 98966046916740)) (node (lf 66524279136309) (lf 112155823800366) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930391) (lf 9298167937122211463254) (lf 136904298930391) (lf 136904298930391)) (node (lf 974951) (lf 7969930265536739541004) (lf 974951) (lf 974951))) (node (node (lf 4228079639) (lf 112159112151116) (lf 891800693324169248) (lf 4228079639)) (node (lf 12416589985) (lf 963869282075836468) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976446263456) (lf 1044959917650018318) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 7231862345302922264590) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3244369) (lf 8191093040436098662420) (lf 1220741)) (node (lf 12416589993) (lf 1135039056419192944) (lf 8191327250706466537534) (lf 12416589993)) (node (lf 100344827939109294114897932) (lf 1026922976333381690) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 614443) (lf 104460249169982) (lf 614443) (lf 614443))) (node (node (lf 79174434898054) (lf 3408255) (lf 8560009908611962896406) (lf 79174434898054)) (node (lf 12148170915) (lf 1135001672419541036) (lf 12148170915) (lf 12148170915)) (node (lf 64327672078421) (lf 117653516222542) (lf 64327672078421) (lf 64327672078421)) (node (lf 8892402629997261095088) (lf 6051252709085342334988) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893719) (lf 1008905281637974068) (lf 8191246166121964421146) (lf 5972893719)) (node (lf 16711622825) (lf 1008923970718318638) (lf 16711622825) (lf 16711622825)) (node (lf 14899822746) (lf 9150621011627589025888) (lf 14899822746) (lf 14899822746)) (node (lf 8121032761) (lf 6789068429939049660430) (lf 8121032761) (lf 8121032761))) (node (node (lf 794657) (lf 1135019265344110668) (lf 792723700545093668) (lf 794657)) (node (lf 55530505183301) (lf 8855464075059188760628) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598382910851810972958756) (lf 1022401787874983958) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408159) (lf 7231979438893234110478) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598041) (lf 3318163) (lf 8191183112428646236180) (lf 598041)) (node (lf 1417261) (lf 1116987273641312300) (lf 999907975236386886) (lf 1417261)) (node (lf 44535523106831) (lf 9298122885732774887482) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 118753900331096) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 918828890909671468) (lf 7969822184643240591382) (lf 10805715087)) (node (lf 12148170917) (lf 9150666019036560490540) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151126) (lf 1035953265466703950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 738667310877016076) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1008906378532012037) (lf 6494001599448057430048) (lf 14564139161)) (node (lf 855786745484361882) (lf 7527091336166825705524) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338127) (lf 666609717308719116) (lf 6510338127) (lf 6510338127)) (node (lf 1121530463204868280) (lf 7231799294908138962958) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 55528894308389) (lf 125353251864660) (lf 7010591501604692099110) (lf 55528894308389)) (node (lf 1035937878814244998) (lf 918834384776822838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563297027211302) (lf 1022424877887946778) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 8191291195521168441358) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646745) (lf 3309929) (lf 936830092528189460) (lf 1646745)) (node (lf 8707655931444491223180) (lf 8264961094718503436332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901283135817486237712) (lf 112155823816780) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484269) (lf 5682263784414951669772) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 1135001673158066220) (lf 8191327228716233981974) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 1008906378532012078) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 1080987063388209236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 8191183108030599725068) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241296397) (lf 102263507550266) (lf 8191183119025716002848) (lf 6241296397)) (node (lf 4228341807) (lf 9150422829054728552500) (lf 4228341807) (lf 4228341807)) (node (lf 6510338081) (lf 124803965747212) (lf 6510338081) (lf 6510338081)) (node (lf 8389533793) (lf 693632414114856974) (lf 8389533793) (lf 8389533793))) (node (node (lf 56628003282983) (lf 1080981567373705302) (lf 972874282710007856) (lf 56628003282983)) (node (lf 14027399367) (lf 1080963973643927606) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642341) (lf 1022439171941974048) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424567) (lf 7969669061156398088212) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 720657310414012436) (lf 1335435)) (node (lf 3825541157) (lf 1080989263955099748) (lf 1044936275599786040) (lf 3825541157)) (node (lf 42336231399437) (lf 9298239977124063477814) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 1022435874480783408) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95117487743115) (lf 3449251) (lf 8559982887014198624278) (lf 95117487743115)) (node (lf 16174686353) (lf 9150503889449974857772) (lf 16174686353) (lf 16174686353)) (node (lf 5704933395) (lf 8855446073854818779212) (lf 5704933395) (lf 5704933395)) (node (lf 62129454063665) (lf 7674521151578461880332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546404981246148614) (lf 136348368306222) (lf 792718202986954778) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 1080976068271767598) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930377) (lf 9298185951520720978006) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798647) (lf 972854491500707852) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858203) (lf 963882479369502796) (lf 936836689597956128) (lf 6375858203)) (node (lf 13356277955) (lf 1116991671688134708) (lf 13356277955) (lf 13356277955)) (node (lf 123709555343520) (lf 1022407285298987028) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326221) (lf 7305658328797149446158) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3473749) (lf 7231871355800711905300) (lf 188423)) (node (lf 1400875) (lf 1135043454465704056) (lf 891820484533469252) (lf 1400875)) (node (lf 130306155323589) (lf 963872580610719802) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941707) (lf 124807723843652) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3539327) (lf 738672808435154966) (lf 1187857)) (node (lf 12282388627) (lf 9150548925446248644652) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 136347495596110) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974965) (lf 7231844329804901122060) (lf 974965) (lf 974965))) (node (node (lf 3825475609) (lf 1080962875676033076) (lf 999883785980575770) (lf 3825475609)) (node (lf 1414164371814629418) (lf 1035951066443415598) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 68725987057749) (lf 9298276029010826690656) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775456473) (lf 7674512145478718750734) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 123156108083344) (lf 125353251864654) (lf 7674701308757696561188) (lf 123156108083344)) (node (lf 125907840344261) (lf 9150620987438333214772) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644005) (lf 1022418280549646358) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195173) (lf 8191210130727875624974) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3514795) (lf 7674701299961603538964) (lf 1187975)) (node (lf 11068532859376786292748) (lf 7527082324569524437036) (lf 1044949469739319376) (lf 11068532859376786292748)) (node (lf 100949364644900102929465414) (lf 9150593969139103825978) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 124809468690524) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 963864887183458348) (lf 7674701301061115166742) (lf 11879456909)) (node (lf 16443187381) (lf 837768490630152238) (lf 16443187381) (lf 16443187381)) (node (lf 119311441748167) (lf 1135033558256894030) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023603) (lf 6789194529629104635916) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 1026920779524898870) (lf 6789194540624220913696) (lf 12550627475)) (node (lf 12550840493) (lf 8412535051706494795828) (lf 12550840493) (lf 12550840493)) (node (lf 778327) (lf 1022405085738827788) (lf 778327) (lf 778327)) (node (lf 16980541676) (lf 675618015605342222) (lf 16980541676) (lf 16980541676))) (node (node (lf 88255274414891845003001860) (lf 131950321729620) (lf 891803991859052582) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 8412634131997808754742) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 1022439171539320858) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522863) (lf 1044913185855602702) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1812045835) (lf 3441003) (lf 8191327227616722354196) (lf 1812045835)) (node (lf 34637770711055) (lf 7527109346167288709164) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556937) (lf 1117004865827618892) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 6789068428839538032652) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 100064618266670) (lf 6493974574551758274586) (lf 12013756563)) (node (lf 100617327796375) (lf 1135007169977434158) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1080989262411497556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 7674701295563557027852) (lf 16980582645) (lf 16980582645))) (node (node (lf 1279072873855746060) (lf 1008908580038639674) (lf 7674701306558673305632) (lf 1279072873855746060)) (node (lf 516151) (lf 7896125296833490157620) (lf 516151) (lf 516151)) (node (lf 6510321745) (lf 1022401787338113038) (lf 6510321745) (lf 6510321745)) (node (lf 3293443) (lf 6789122473134578204686) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 1135024762902249558) (lf 8560289146082511536176) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 8486466144289054965814) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205487591464) (lf 1022424878559035428) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227961) (lf 5903651739295679725588) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 548899) (lf 3440955) (lf 7969687075554907602964) (lf 548899)) (node (lf 819747502366670982) (lf 1080987063388209157) (lf 7674728341350577111096) (lf 819747502366670982)) (node (lf 1663051) (lf 8486511180285328752694) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1022413883576811558) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 3482023) (lf 5903651740395191353366) (lf 13624254603)) (node (lf 62125695688749) (lf 8412553061706957799468) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353737) (lf 1035940071327039564) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449927759) (lf 7969660049559096819724) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801155093) (lf 9060335662) (lf 7674566195271317061658) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 1008908577555300398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 1135033558256894036) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 7305793435686459179020) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214780943) (lf 1035930177937129530) (lf 7305793446681575456800) (lf 2214780943)) (node (lf 1564849) (lf 9298077846437966217268) (lf 1564849) (lf 1564849)) (node (lf 6510223393) (lf 1022418280012775438) (lf 6510223393) (lf 6510223393)) (node (lf 3547567) (lf 7969714093854136991758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 6789140490831622602772) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1135032459483644004) (lf 891817185998585918) (lf 11342766245)) (node (lf 51132727140365) (lf 8265060181606887161914) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052578913616040) (lf 1022425979412856888) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7010483406417541988374) (lf 7527046280383705464964)) (node (lf 3557187619) (lf 1080958476085739564) (lf 3557187619) (lf 3557187619)) (node (lf 1728659) (lf 9150611993433217990732) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 6493947545257412608012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7896026202252887867526) (lf 837768495663366196) (lf 7674701303260138422298) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 125351037091886) (lf 12416639145) (lf 12416639145)) (node (lf 1117012018962432152) (lf 9298239994716249522262) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781975) (lf 8560289126291302236172) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613844508694) (lf 1026932874152804428) (lf 999887084515459104) (lf 10551960982613844508694)) (node (lf 8338874188302428700867) (lf 9150548929844295155764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1022425976996937748) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 8191147080333092323342) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3473751) (lf 792714904452071444) (lf 1368199)) (node (lf 3959775243) (lf 837764092583591980) (lf 8560262135479863541828) (lf 3959775243)) (node (lf 936861435992506508) (lf 1116994970223018042) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859787) (lf 124807858061382) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 94566925844524) (lf 7010555464011580047382) (lf 2214731789)) (node (lf 31339638464533) (lf 9298167914032467279916) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1080981565829988430) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 8191075021639542636556) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 837769595174993974) (lf 6789140497428692369440) (lf 12416393367)) (node (lf 12819325107) (lf 1135032458745249838) (lf 12819325107) (lf 12819325107)) (node (lf 6241820749) (lf 9298240002412830916708) (lf 6241820749) (lf 6241820749)) (node (lf 136905641107641) (lf 5682272792713718054926) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013838499) (lf 138547391594574) (lf 891802892347424804) (lf 12013838499)) (node (lf 1026932878649892996) (lf 7527109351664846848054) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8707908163813707907236) (lf 1022435872735952918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 8191237152325639897102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253509) (lf 3506533) (lf 7305793440084505690132) (lf 1253509)) (node (lf 11879686309) (lf 8412526040109193527340) (lf 11879686309) (lf 11879686309)) (node (lf 44535523156041) (lf 9298185936127558189114) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980517101) (lf 6051171644292049518604) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674638256168252850316) (lf 1026915282100977708) (lf 7305793441184017317910) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 1080962874132037678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1026938369496236116) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 8191147079233580695564) (lf 2007157) (lf 2007157))) (node (node (lf 6241394715) (lf 1116992772206690358) (lf 8191147090228696973344) (lf 6241394715)) (node (lf 16980025517) (lf 837768491972378676) (lf 16980025517) (lf 16980025517)) (node (lf 53332690051161) (lf 1022418279878557708) (lf 53332690051161) (lf 53332690051161)) (node (lf 1024113) (lf 6125012664882062114830) (lf 1024113) (lf 1024113))) (node (node (lf 125906229502117) (lf 138547391594580) (lf 855780692398161968) (lf 125906229502117)) (node (lf 5436416069) (lf 1080963973643878454) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 1022418281220735008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375413) (lf 6124994653782087483412) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 6493974571253223391252) (lf 1335429)) (node (lf 1035927981061849222) (lf 1117015861816655968) (lf 7969885253729721565240) (lf 1035927981061849222)) (node (lf 1679563) (lf 8486529194683838267446) (lf 1679563) (lf 1679563)) (node (lf 136905372803301) (lf 1022425978204897318) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476885643) (lf 3424627) (lf 7010456384819777716246) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 9297996777246626889772) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823225868432) (lf 8265105227498765598796) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7449731119) (lf 5682272791614206427148) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 117656804573230) (lf 8560009910810986151962) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 1116994970222805038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048137830297584074776) (lf 8412724221582542372950) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147495) (lf 7674737324360576057356) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375612431) (lf 1116994971229945914) (lf 8191237162221244547104) (lf 6375612431)) (node (lf 1515697) (lf 1080962874132250676) (lf 1515697) (lf 1515697)) (node (lf 123710025113761) (lf 1022435872199081998) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227913) (lf 6125057700878335901710) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3457359) (lf 7674584206371291693076) (lf 303109)) (node (lf 11879653541) (lf 1135033558861054054) (lf 8191291221909447508030) (lf 11879653541)) (node (lf 100344237589254090412032012) (lf 9150503897146556252218) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 892971) (lf 1022424880303865918) (lf 892971) (lf 892971))) (node (node (lf 5301985295) (lf 3539325) (lf 7969714098252183502870) (lf 5301985295)) (node (lf 3959840787) (lf 1026915279752036396) (lf 3959840787) (lf 3959840787)) (node (lf 51132995625029) (lf 9150666036628746534988) (lf 51132995625029) (lf 51132995625029)) (node (lf 132506789224625) (lf 7969687071156861091852) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910037) (lf 98965106835508) (lf 8560145018799807512602) (lf 1677910037)) (node (lf 16711622837) (lf 131948912214062) (lf 16711622837) (lf 16711622837)) (node (lf 14966939803) (lf 9150612004428334268512) (lf 14966939803) (lf 14966939803)) (node (lf 2039929) (lf 6051198666989325418510) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 1117004866700378188) (lf 7231871364596804927524) (lf 1318945)) (node (lf 55530505150531) (lf 8855446060660679245876) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 124804502618132) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473693) (lf 7674674275065304383502) (lf 3473693) (lf 3473693)))) (node (node (node (lf 204817) (lf 3227993) (lf 7231952420594004721684) (lf 204817)) (node (lf 12550758563) (lf 1008900880973807660) (lf 972886377337913414) (lf 12550758563)) (node (lf 1062963875027648652) (lf 8486466146488078221370) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941613) (lf 124808529150032) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 819749699241558060) (lf 7010591492808599076886) (lf 5436088337)) (node (lf 11363716797751741415444) (lf 9298185928430976794668) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232641470487) (lf 1080987063388209230) (lf 52232641470487) (lf 52232641470487)) (node (lf 13651122103079349665842) (lf 7010501415318493364236) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14563877013) (lf 100064484245558) (lf 7969732118148251156512) (lf 14563877013)) (node (lf 12550758555) (lf 1135039055815114798) (lf 12550758555) (lf 12550758555)) (node (lf 6510338135) (lf 9298276032309361573990) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521802424) (lf 6493929531958414721038) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1351717) (lf 123154228576340) (lf 8560289139485441769508) (lf 1351717)) (node (lf 127008023060679) (lf 8855274924974350483510) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 1022405086678351898) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 8191246159524894654478) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384593) (lf 3424615) (lf 8560172037099036901396) (lf 1384593)) (node (lf 11611185293) (lf 6863008545114027376684) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192781) (lf 9150666026733141884986) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 639588119074684940) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1116987274514333740) (lf 8191246163922941165590) (lf 10134659219)) (node (lf 31339772698647) (lf 918834384642424878) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 1135024762163740756) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 7674674273965792755724) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214764557) (lf 918836587625283642) (lf 7674674284960909033504) (lf 2214764557)) (node (lf 4228341815) (lf 8412553066105004310580) (lf 4228341815) (lf 4228341815)) (node (lf 6510338137) (lf 1022431474018287628) (lf 6510338137) (lf 6510338137)) (node (lf 925793) (lf 7231817309306648477710) (lf 925793) (lf 925793))) (node (node (lf 8412526040113556504708) (lf 1026938371845161046) (lf 891809489417191472) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 1008906378532257846) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1022431475360464928) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 7231799298206673846292) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 7305631310497920057364) (lf 1335431)) (node (lf 3825541159) (lf 1035953267547095140) (lf 972878680756518968) (lf 3825541159)) (node (lf 1679437) (lf 8855473083357955145782) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 1022418282294476848) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5167521805) (lf 3252619) (lf 7969687076654419230742) (lf 5167521805)) (node (lf 16174686381) (lf 8265060173910305767468) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 9150548943038434689100) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 6493929530858903093260) (lf 7584194609) (lf 7584194609))) (node (node (lf 98966248267908) (lf 125353386082350) (lf 747682206713167898) (lf 98966248267908)) (node (lf 66524279136281) (lf 963882476215304238) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509721) (lf 8486529212276024311894) (lf 123709622509721) (lf 123709622509721)) (node (lf 974935) (lf 936825694481678348) (lf 974935) (lf 974935))) (node (node (lf 6375563287) (lf 112159246368844) (lf 8191246169420499304480) (lf 6375563287)) (node (lf 104465954111648) (lf 1008905279020630068) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709958062240) (lf 1022399588717477908) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178765) (lf 7305649321597894688782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3342673) (lf 8560027921910960783380) (lf 1351813)) (node (lf 15637815465) (lf 1135039055815114759) (lf 999903577189875774) (lf 15637815465)) (node (lf 114912724082885) (lf 1035930175722340410) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164704931299370) (lf 1022425980218163268) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 79174434898054) (lf 3441023) (lf 6125057705276382412822) (lf 79174434898054)) (node (lf 12148170899) (lf 8265105209906579554348) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076821) (lf 123151745450062) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367919390896) (lf 6493974566855176880140) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797333) (lf 1026919680013271092) (lf 936833391063072794) (lf 2214797333)) (node (lf 16711622809) (lf 1080981565829988398) (lf 16711622809) (lf 16711622809)) (node (lf 14094516378) (lf 9298194964217533874272) (lf 14094516378) (lf 14094516378)) (node (lf 8120901689) (lf 7010429358823966933006) (lf 8120901689) (lf 8120901689))) (node (node (lf 6509830169) (lf 9060384846) (lf 7010591500505180471332) (lf 6509830169)) (node (lf 55531042054213) (lf 9150611980239078457396) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 1022405086409916438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 7674701296663068655630) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598057) (lf 3440993) (lf 8560117993903508357140) (lf 598057)) (node (lf 24741897609229) (lf 1135001672419229740) (lf 972891874896052304) (lf 24741897609229)) (node (lf 52232238784527) (lf 8412724206189379584058) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194605) (lf 124809066020952) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 94567060324396) (lf 828744800982728726) (lf 11879456911)) (node (lf 12148170901) (lf 9298239971626505338924) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215052822) (lf 1080989262411497550) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007219) (lf 7010510422517748121612) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 1008906381015384118) (lf 7010510433512864399392) (lf 7969822190145161576596)) (node (lf 1532085) (lf 819754093865517108) (lf 1532085) (lf 1532085)) (node (lf 794719) (lf 1022398488668962828) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 7305586271203111387150) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 125353386082388) (lf 828753597075750950) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 918834385179476022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 1022431474957811738) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408175) (lf 972855591012335630) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646761) (lf 3342697) (lf 8191291198819703324692) (lf 1646761)) (node (lf 34637904994343) (lf 8412535047308448284716) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461298487312) (lf 963882476215320652) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906480301) (lf 5903624713299868942348) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 98964972404782) (lf 999881586957320214) (lf 10403111059)) (node (lf 101717107957911) (lf 1026920777309929518) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1117015860944044116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564565) (lf 8560117989505461846028) (lf 7852564565) (lf 7852564565))) (node (node (lf 1279072873855795220) (lf 102263641767994) (lf 8560118000500578123808) (lf 1279072873855795220)) (node (lf 516155) (lf 9297996781644673400884) (lf 516155) (lf 516155)) (node (lf 53332555800657) (lf 1022439170599796748) (lf 53332555800657) (lf 53332555800657)) (node (lf 8121098337) (lf 8191048001141289992206) (lf 8121098337) (lf 8121098337))) (node (node (lf 56628540203047) (lf 1117010364392734806) (lf 8191327243009885143088) (lf 56628540203047)) (node (lf 14564270279) (lf 1116992771199762486) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 1044959918857977888) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473719) (lf 675621314140225556) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 8191075026037589147668) (lf 1597579)) (node (lf 7046766629) (lf 1117018060839911524) (lf 8560289150480558047288) (lf 7046766629)) (node (lf 51132458688525) (lf 9298276005921082507318) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579048063144) (lf 124806381666352) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552835723) (lf 3187075) (lf 6051252714582900473878) (lf 112711552835723)) (node (lf 1080961228892078224) (lf 9298077842039919706156) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761491) (lf 9150593979034708475980) (lf 1761491) (lf 1761491)) (node (lf 7583965233) (lf 7969669056758351577100) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782161559) (lf 136348502523950) (lf 8191147086930162090010) (lf 118209782161559)) (node (lf 11511308765289750265880) (lf 1117004865827602478) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930329) (lf 8855473100950141190230) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986667575) (lf 8191327223218675843084) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228046863) (lf 963882479503720524) (lf 8191291205416773091360) (lf 4228046863)) (node (lf 13624713411) (lf 1135006070466052148) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1022413882368851988) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 747675609643401230) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3490133) (lf 747678908178284564) (lf 319495)) (node (lf 3154485291) (lf 1135043453861691399) (lf 8191246189211708604484) (lf 3154485291)) (node (lf 114912724033677) (lf 1008908577555513402) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 1022439174357893188) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3244417) (lf 8191093041535610290198) (lf 1140973581)) (node (lf 12550824099) (lf 9298122878036193493036) (lf 12550824099) (lf 12550824099)) (node (lf 102762089264516544363790356) (lf 138546787287118) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958563) (lf 7305631306099873546252) (lf 958563) (lf 958563))) (node (node (lf 5972959257) (lf 1116991672560844852) (lf 1044919782925369370) (lf 5972959257)) (node (lf 1414164371814629402) (lf 1080987063388209198) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510321749) (lf 8855473108646722584676) (lf 6510321749) (lf 6510321749)) (node (lf 136905775456441) (lf 7969660050658608447502) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1335331) (lf 131950321729614) (lf 7969849213937586257956) (lf 1335331)) (node (lf 918844288368394372) (lf 9298194940028278063156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 855766399216762902) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 8560145012202737745934) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253511) (lf 3375461) (lf 7969849205141493235732) (lf 1253511)) (node (lf 11068532857727317475340) (lf 810742496161595436) (lf 8560289163674697580624) (lf 11068532857727317475340)) (node (lf 100949364644900102929465358) (lf 9298167921729048674362) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 127558583386204) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 1008900883457245228) (lf 7969849206241004863510) (lf 14026940557)) (node (lf 101716973625493) (lf 918833285130780718) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1117024657037197390) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 7010555458514021908492) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 1035927978779656246) (lf 7010555469509138186272) (lf 12550627467)) (node (lf 16980074669) (lf 8855256909476329340980) (lf 16980074669) (lf 16980074669)) (node (lf 778319) (lf 1022407284762116108) (lf 778319) (lf 778319)) (node (lf 974959) (lf 8191029986742780477454) (lf 974959) (lf 974959))) (node (node (lf 88255274414894044227608580) (lf 131948912214023) (lf 936839988132839462) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 8486421108292781178934) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 1044959918455324698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 8560289127390813863950) (lf 3211569) (lf 3211569)))) (node (node (node (lf 5033271307) (lf 3457387) (lf 8560262109091584475156) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 837764093925867564) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 1135019264605536332) (lf 132505178579145) (lf 132505178579145)) (node (lf 925807) (lf 7010429357724455305228) (lf 925807) (lf 925807))) (node (node (lf 14161240211) (lf 102263507337262) (lf 6789122479731647971354) (lf 14161240211)) (node (lf 105015642742935) (lf 918836583665713198) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1117018059967332436) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 7969849200743446724620) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214813719) (lf 1008908580172857402) (lf 7969849211738563002400) (lf 2214813719)) (node (lf 516143) (lf 8265060178308352278580) (lf 516143) (lf 516143)) (node (lf 53332555735073) (lf 1022405085873045518) (lf 53332555735073) (lf 53332555735073)) (node (lf 3416479) (lf 7010483402019495477262) (lf 3416479) (lf 3416479))) (node (node (lf 100616656707747) (lf 1026943869269082208) (lf 7969849224932702535736) (lf 100616656707747)) (node (lf 15638012101) (lf 8855401025763917086774) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404901) (lf 1022425978070679588) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277113) (lf 6493947549655459119124) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 693635712649740308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1080987064797626464) (lf 7969876246530466807864) (lf 1035920284480454790)) (node (lf 5302231115) (lf 8855446061760190873654) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 1022418281623388198) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403045515) (lf 3539313) (lf 6125012669280108625942) (lf 10403045515)) (node (lf 62125695688745) (lf 8486340038001930223660) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353681) (lf 1080976068271833164) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 666609716838957068) (lf 7449927727) (lf 7449927727))) (node (node (lf 5704687637) (lf 8926167086) (lf 7969714100451206758426) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 1026922976333217838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 1117024657037197396) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135043461982748852) (lf 7674728317161321299980) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 4228128791) (lf 1080966174076698682) (lf 7674728328156437577760) (lf 4228128791)) (node (lf 1564833) (lf 98961684283444) (lf 1564833) (lf 1564833)) (node (lf 106389051217826615441096736) (lf 1022424877082640398) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3383707) (lf 720654011879129102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3359055) (lf 7010501419716539875348) (lf 1089541)) (node (lf 11879653543) (lf 1080990363466727526) (lf 8191246185913173721150) (lf 11879653543)) (node (lf 51132458639373) (lf 8412634134196832010298) (lf 51132458639373) (lf 51132458639373)) (node (lf 909421) (lf 1022435875017654328) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3441021) (lf 7231844335302459260950) (lf 918828891447050372)) (node (lf 3557187603) (lf 1135001672419491884) (lf 3557187603) (lf 3557187603)) (node (lf 51133264076883) (lf 8855473095452583051340) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507057856721) (lf 6789095450437302304780) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963870386017198214) (lf 837768495797583924) (lf 7969849208440028119066) (lf 963870386017198214)) (node (lf 12416639129) (lf 138546787237934) (lf 12416639129) (lf 12416639129)) (node (lf 9150593986187843141784) (lf 9298276023513268551766) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16577781943) (lf 5534689832924518449166) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613844508686) (lf 1035940073541779532) (lf 1044923081460252704) (lf 10551960982613844508686)) (node (lf 1613893) (lf 9298122882434240004148) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1022431474555158548) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 8560081961807954444302) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3490135) (lf 8191147083631627206676) (lf 1630343)) (node (lf 11611234467) (lf 918828887084220460) (lf 999906875724759108) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 1135009369000935482) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 1022439174492110918) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 810742499852582956) (lf 792716003963699222) (lf 3288473613)) (node (lf 11363716797751741530148) (lf 8486529189186280128556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232775721031) (lf 1117010363385823310) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 8560009903114404757516) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 837769595309211702) (lf 7010501426313609642016) (lf 14563877015)) (node (lf 12819325099) (lf 1080990361923141678) (lf 12819325099) (lf 12819325099)) (node (lf 8389369941) (lf 9298276031209849946212) (lf 8389369941) (lf 8389369941)) (node (lf 136904835801273) (lf 5903633721598635327502) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476983971) (lf 138547525812302) (lf 936838888621211684) (lf 11476983971)) (node (lf 1630279) (lf 837769591886659638) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 124804636835862) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 8560172033800502018062) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384581) (lf 3539301) (lf 7674728321559367811092) (lf 1384581)) (node (lf 97318390243469) (lf 8855247897879028072492) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 8855473085556978401338) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177933) (lf 6124958620587021942796) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 1035922481221517356) (lf 7674728322658879438870) (lf 1204243)) (node (lf 1499191) (lf 1116991671687872558) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1035945568885194836) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 8560081960708442816524) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812111373) (lf 1135007170581987382) (lf 8560081971703559094304) (lf 1812111373)) (node (lf 138550948823212) (lf 837768492375031860) (lf 138550948823212) (lf 138550948823212)) (node (lf 53332690051153) (lf 855760901658624012) (lf 53332690051153) (lf 53332690051153)) (node (lf 1024097) (lf 6493947546356924235790) (lf 1024097) (lf 1024097))) (node (node (lf 6641602578041397330052) (lf 138547525812308) (lf 8191210149419573297200) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 1116992771199713334) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 1022421579755667488) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 6493929535256949604372) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 6789122476433113088020) (lf 1597573)) (node (lf 1384489) (lf 1117015861950873696) (lf 8191246182614638837816) (lf 1384489)) (node (lf 13758980235) (lf 8855464076158700388406) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1022435873809694758) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624369291) (lf 3473779) (lf 7231817313704694988822) (lf 13624369291)) (node (lf 11879686313) (lf 918828887218683948) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069898653840) (lf 8412679180088710447180) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175194343) (lf 5903633720499123699724) (lf 16175194343) (lf 16175194343))) (node (node (lf 83572884127876) (lf 123154228576302) (lf 7010501423015074758682) (lf 83572884127876)) (node (lf 1515577) (lf 1135009369000722478) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297449857048) (lf 8855446079352376918102) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147479) (lf 7969885229540465754124) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375858209) (lf 1135009369605242938) (lf 8560172043696106668064) (lf 6375858209)) (node (lf 1515681) (lf 1116991671688085556) (lf 1515681) (lf 1515681)) (node (lf 123709622460577) (lf 124804099964942) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 6789140487533087719438) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3490127) (lf 7969732111551181389844) (lf 565253)) (node (lf 12416524453) (lf 1135033558995271782) (lf 8560226103384309628990) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 9298077849736501100602) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909355) (lf 1022431477373730878) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 720658409925640214) (lf 81605370723237347941498886)) (node (lf 12282405043) (lf 1080958476085788716) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 9298239989218691383372) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 693631314603229196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214797335) (lf 98964972666932) (lf 882790195534528538) (lf 2214797335)) (node (lf 136901614280873) (lf 136347495596078) (lf 136901614280873) (lf 136901614280873)) (node (lf 14899888330) (lf 9298185957018279116896) (lf 14899888330) (lf 14899888330)) (node (lf 8121147449) (lf 6124985643284297842702) (lf 8121147449) (lf 8121147449))) (node (node (lf 270361) (lf 1117004866834595916) (lf 7305658340891777351716) (lf 270361)) (node (lf 55531042021443) (lf 9150593965840568942644) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280644) (lf 1022439171136667668) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 828740402936217614) (lf 3490077) (lf 3490077)))) (node (node (node (lf 335889) (lf 3277145) (lf 7969822183543728963604) (lf 335889)) (node (lf 12550758539) (lf 1026915279751725100) (lf 8191327255104513048646) (lf 12550758539)) (node (lf 44535523139599) (lf 8855401027962940342330) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194661) (lf 1022439175163199568) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 837764097616855084) (lf 7305739397988488773654) (lf 5436219409)) (node (lf 12416622771) (lf 8855473077860397006892) (lf 12416622771) (lf 12416622771)) (node (lf 52232641372183) (lf 1117015860944044110) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 7231862344203410636812) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 100064484294710) (lf 738678305993293856) (lf 12416458905)) (node (lf 105015911276699) (lf 1135043453861691438) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338135) (lf 9298276037806919712880) (lf 6510338135) (lf 6510338135)) (node (lf 9187586568371679461560) (lf 6789077437138304417806) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 29140078338083) (lf 123151745449991) (lf 7010555472807673069606) (lf 29140078338083)) (node (lf 127008023044291) (lf 9150422830154240180278) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 1022413882771505178) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 8560181040999756775438) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646737) (lf 3457383) (lf 891794096254402580) (lf 1646737)) (node (lf 15906218149) (lf 7527091331768779194412) (lf 15906218149) (lf 15906218149)) (node (lf 101553901350691461298487368) (lf 9298239979323086733370) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 15906676909) (lf 8190993956846249820172) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1116987274648551468) (lf 936831192039817238) (lf 10403094675)) (node (lf 34638307581975) (lf 100060793061422) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 1026943867054456916) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566565) (lf 7969822179145682452492) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241394709) (lf 102263507501114) (lf 7969822190140798730272) (lf 6241394709)) (node (lf 4228341815) (lf 8486340042399976734772) (lf 4228341815) (lf 4228341815)) (node (lf 6510338129) (lf 1022435872064864268) (lf 6510338129) (lf 6510338129)) (node (lf 8389599345) (lf 7305604285601620901902) (lf 8389599345) (lf 8389599345))) (node (node (lf 8412526040113757855876) (lf 1035945570965700694) (lf 936845485690978352) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 1026920777310175286) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 1022435873407041568) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359031) (lf 7305586274501646270484) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 7674566191972782178324) (lf 1597575)) (node (lf 7046766631) (lf 1035953267681312868) (lf 8191327247407931654200) (lf 7046766631)) (node (lf 44535388921925) (lf 9150620988537844842550) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 1022424879364341808) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5167751181) (lf 3408249) (lf 693636812161368086) (lf 5167751181)) (node (lf 132503030833297) (lf 8412634126500250615852) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 9298122895628379537484) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 7010438364923710062604) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 126452763508782) (lf 7010555466210603302938) (lf 1237015)) (node (lf 66524279119897) (lf 1008918473160097838) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043081) (lf 8855464093750886432854) (lf 136903762043081) (lf 136903762043081)) (node (lf 974903) (lf 8191291194421656813580) (lf 974903) (lf 974903))) (node (node (lf 4228079631) (lf 112159112200268) (lf 8560181050895361425440) (lf 4228079631)) (node (lf 1597507) (lf 1026919677798547508) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 1022401787740766228) (lf 123709957996704) (lf 123709957996704)) (node (lf 3195149) (lf 738668410388643854) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3375445) (lf 6789149498030877360148) (lf 1613957)) (node (lf 15637881001) (lf 1135039056553410672) (lf 1044939574134669374) (lf 15637881001)) (node (lf 114912724082829) (lf 1080966172667134010) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 1022431477776384068) (lf 1958125) (lf 1958125))) (node (node (lf 9664848006) (lf 3473791) (lf 6493992586751244533782) (lf 9664848006)) (node (lf 12550856883) (lf 8412679162496524402732) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 125351037141070) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367650955440) (lf 6789122472035066576908) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825410069) (lf 1035926879268028468) (lf 8560226083593100328986) (lf 3825410069)) (node (lf 9150418326558640242840) (lf 1117010363385823278) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122059885199514) (lf 9150666047623862812768) (lf 122059885199514) (lf 122059885199514)) (node (lf 66527500640313) (lf 7231790287708884205582) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15100813465) (lf 117656804573262) (lf 828752497564123172) (lf 15100813465)) (node (lf 55531042086981) (lf 9298185932829023305780) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 1022407285433204758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522847) (lf 7969849201842958352398) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014184452) (lf 3473761) (lf 7231979442191768993812) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 6715425585324827770924) (lf 8191327260602071187536) (lf 26941055082509)) (node (lf 43435743043599) (lf 8486511182484352008250) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501029) (lf 1022439175700070488) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 94566926155820) (lf 8191183113528157863958) (lf 14026940559)) (node (lf 12416622757) (lf 9298276000423524368428) (lf 12416622757) (lf 12416622757)) (node (lf 103367511432038389123694614) (lf 1135032458745249870) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 7231871351402665394188) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1008906378532012039) (lf 747685505248051232) (lf 1269787)) (node (lf 1532077) (lf 7896026217641687826484) (lf 1532077) (lf 1532077)) (node (lf 6376054863) (lf 1022399588180606988) (lf 6376054863) (lf 6376054863)) (node (lf 8389501021) (lf 7674521152677973508110) (lf 8389501021) (lf 8389501021))) (node (node (lf 88253503491431971867082756) (lf 126452763508820) (lf 7231979452087373643814) (lf 88253503491431971867082756)) (node (lf 1035945575462789254) (lf 7896125297933001785398) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 131407277777063) (lf 1022435873004388378) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440943) (lf 8191327224318187470862) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7379454317793767374980) (lf 3359083) (lf 8560226080294565445652) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 8855256905078282829868) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461298454544) (lf 1008918473160114252) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9298240007367613317292) (lf 6051198665889813790732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 98965106622510) (lf 1044917583902113814) (lf 12013723795)) (node (lf 135802102669463) (lf 1080963973643681838) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1135030259721961556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 7231979437793722482700) (lf 7852564533) (lf 7852564533))) (node (node (lf 1279072873855795212) (lf 963872583764852794) (lf 7231979448788838760480) (lf 1279072873855795212)) (node (lf 4228309039) (lf 918833285265195060) (lf 4228309039) (lf 4228309039)) (node (lf 6510321753) (lf 1044959917515800588) (lf 6510321753) (lf 6510321753)) (node (lf 1729450434685173856) (lf 6051252710184853962766) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 88858040197222780681601030) (lf 1135024762163740677) (lf 999895880608481328) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 1135007169977679926) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 1022408385884373028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178809) (lf 8191029990041315360788) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 8560009907512451268628) (lf 1335443)) (node (lf 3825606697) (lf 1117018059967332359) (lf 7674728344649111994430) (lf 3825606697)) (node (lf 51132727140421) (lf 918836583800078394) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 1044959919931719728) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552868493) (lf 3219847) (lf 6125039690877872898070) (lf 112711552868493)) (node (lf 1466419) (lf 94563637772332) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 9298167931624653324364) (lf 14430134467) (lf 14430134467)) (node (lf 111225344864161882050265136) (lf 675616916093714444) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 118209782145171) (lf 138547391594542) (lf 8560081968405024210970) (lf 118209782145171)) (node (lf 11511308765289616048152) (lf 1135019264605519918) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570696) (lf 9150621006130030886998) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130791) (lf 8560262104693537964044) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375530511) (lf 1008918475643289676) (lf 8560226086891635212320) (lf 6375530511)) (node (lf 14161584323) (lf 8265105214304626065460) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 855765299705135124) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 7010555459613533536270) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3359063) (lf 7010555462912068419604) (lf 581639)) (node (lf 3959791659) (lf 1135043454599921784) (lf 936856480807256132) (lf 3959791659)) (node (lf 130306155323533) (lf 1026922976333430842) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 1044959921273897028) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 3342721) (lf 7231871356900223533078) (lf 2214731791)) (node (lf 12550824083) (lf 8412724198492798189612) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 1008923970718318670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958547) (lf 7674566187574735667212) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 1116991672695062580) (lf 8560289133987883630618) (lf 5973155865)) (node (lf 1414164371814563866) (lf 1117015860944044078) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510321741) (lf 9150621013826612281444) (lf 6510321741) (lf 6510321741)) (node (lf 136905775325369) (lf 666610816350584846) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2617548835) (lf 131950455947342) (lf 855774095328395300) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 9150666023434607001652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705543946405) (lf 1022424877619511318) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260709) (lf 7305793436785970806798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384583) (lf 3391845) (lf 855765299235373076) (lf 1384583)) (node (lf 11879686315) (lf 810742496564248620) (lf 999917870841036888) (lf 11879686315)) (node (lf 100949364644900102929432590) (lf 8486529196882861523002) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389500973) (lf 5460875833932270125068) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 1026915279751708677) (lf 855766398747000854) (lf 11879587985)) (node (lf 134702591025301) (lf 98961281417262) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 1135039055815114830) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 7231916387398939181068) (lf 1859763) (lf 1859763))) (node (node (lf 102264984453258) (lf 1080963975053443126) (lf 7674638256163890004000) (lf 102264984453258)) (node (lf 1482925) (lf 9150404814656219037748) (lf 1482925) (lf 1482925)) (node (lf 15101321431) (lf 1022408384273760268) (lf 15101321431) (lf 15101321431)) (node (lf 778303) (lf 8559964868217642598414) (lf 778303) (lf 778303))) (node (node (lf 125905424130211) (lf 131950455947348) (lf 999890383050342438) (lf 125905424130211)) (node (lf 5436416071) (lf 8855355989767643299894) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 1022407286104293408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 5682272796012252938260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597722763) (lf 3506539) (lf 999880487445692436) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 837764094328520748) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353741) (lf 963882476215369804) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211023) (lf 7231790286609372577804) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 102263641554990) (lf 7010483408616565243930) (lf 1220629)) (node (lf 135802505322663) (lf 102259816349742) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 1135032458745249876) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114357) (lf 855760901188861964) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214813711) (lf 1026922978548154426) (lf 855771896305139744) (lf 2214813711)) (node (lf 12819325111) (lf 8412634130898297126964) (lf 12819325111) (lf 12819325111)) (node (lf 6510321697) (lf 1022407284896333838) (lf 6510321697) (lf 6510321697)) (node (lf 3449251) (lf 7231844330904412749838) (lf 3449251) (lf 3449251))) (node (node (lf 127004935774371) (lf 1026943869403299936) (lf 855785090444673080) (lf 127004935774371)) (node (lf 14564335817) (lf 9150548930943806783542) (lf 14564335817) (lf 14564335817)) (node (lf 136904835916005) (lf 1022435873675477028) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309881) (lf 6789095454835348815892) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 1138821) (lf 3506491) (lf 8191048004439824875540) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1080987063388209159) (lf 882806688208945208) (lf 8486322021408760414342)) (node (lf 5302214667) (lf 9150593966940080570422) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915977) (lf 1022421580158320678) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3359091) (lf 6493947550754970746902) (lf 11476787339)) (node (lf 91882494582086001678942224) (lf 8855274919476792344620) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898653896) (lf 1117004865827668044) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 909391) (lf 8191020978444014092300) (lf 909391) (lf 909391))) (node (node (lf 83418980840614172431630340) (lf 9060384814) (lf 720660608948895770) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 1035930175722176558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 1135039055815114836) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 882782498953134092) (lf 2023543) (lf 2023543))) (node (node (lf 6375612439) (lf 1080966174210916410) (lf 7969876233336327274528) (lf 6375612439)) (node (lf 12819308705) (lf 963869282075787316) (lf 12819308705) (lf 12819308705)) (node (lf 123710025179345) (lf 1022425976594284558) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178761) (lf 8191075022739054264334) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3408207) (lf 7231862348601457147924) (lf 106501)) (node (lf 12416524455) (lf 1117019160351539302) (lf 7969930293024530235454) (lf 12416524455)) (node (lf 59929625468941) (lf 8486421110491804434490) (lf 59929625468941) (lf 59929625468941)) (node (lf 893027) (lf 124806918537272) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3473789) (lf 7305631311597431685142) (lf 918828891648401540)) (node (lf 3959873587) (lf 963864884029325356) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 9150621000632472748108) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856689) (lf 7010456379322219577356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870385950048390) (lf 918833288956182580) (lf 855768597770256410) (lf 963870385950048390)) (node (lf 16711622839) (lf 123151745450030) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454455960) (lf 8486529217773582450784) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16577650871) (lf 5682263785514463297550) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960982613844475918) (lf 1080976069681348684) (lf 8560289137286418513952) (lf 10551960982613844475918)) (node (lf 42336097181763) (lf 8412724202890844700724) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859747) (lf 1022435872601735188) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 7010591488410552565774) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3178841) (lf 8560081965106489327636) (lf 598023)) (node (lf 12550774955) (lf 94563234857004) (lf 1044942872669552708) (lf 12550774955)) (node (lf 1062963875027697804) (lf 8265105217603160948794) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1663147) (lf 1044959921408114758) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 810742499986800684) (lf 8191147084731138834454) (lf 5435957261)) (node (lf 11363716797751741530132) (lf 8855464070661142249516) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232775720983) (lf 1135024762163740750) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 6125057699778824273932) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 918834388467810358) (lf 7305649331493499338784) (lf 10805780629)) (node (lf 12819325083) (lf 1135033558256893998) (lf 12819325083) (lf 12819325083)) (node (lf 8389369933) (lf 9150666050922397696102) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521933528) (lf 6051207674188580175886) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013854883) (lf 117656804573268) (lf 972867685640241188) (lf 12013854883)) (node (lf 56630687948871) (lf 8264979114614571089974) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 1022439171270885398) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 7969885230639977381902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646725) (lf 3359079) (lf 882786896999645204) (lf 1646725)) (node (lf 11879686285) (lf 9150395803058917769260) (lf 11879686285) (lf 11879686285)) (node (lf 62127843434573) (lf 9150620990736868098106) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177901) (lf 6493893502061884063756) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 1080958477495304236) (lf 882787996511272982) (lf 1543675923)) (node (lf 34638441930791) (lf 1135006070465789998) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 1080981565829988436) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 7010591487311040937996) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241345557) (lf 1135007170716205110) (lf 7010591498306157215776) (lf 6241345557)) (node (lf 1564735) (lf 7896044232040197341236) (lf 1564735) (lf 1564735)) (node (lf 6510338141) (lf 1022424876948422668) (lf 6510338141) (lf 6510338141)) (node (lf 991345) (lf 6789095451536813932558) (lf 991345) (lf 991345))) (node (node (lf 8412490009117514285188) (lf 1008923973335646294) (lf 7674728336952530599984) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1135007169977630774) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1022424878290599968) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 6789077440436839301140) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 7010483405318030360596) (lf 1138823)) (node (lf 2751782949) (lf 1135030260326170720) (lf 936849883737489464) (lf 2751782949)) (node (lf 1663171) (lf 9150611981338590085174) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 124805710577702) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3506547) (lf 7305604289999667413014) (lf 1155085)) (node (lf 132503030833321) (lf 918828887621337132) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898621072) (lf 8486466156383682871372) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16108085478) (lf 6051207673089068548108) (lf 16108085478) (lf 16108085478))) (node (node (lf 810731505810817156) (lf 123154362794030) (lf 738675007458410522) (lf 810731505810817156)) (node (lf 31339772813353) (lf 112155421147182) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 9150593984532266614870) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147447) (lf 891789698207891468) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127759) (lf 1135009369739460666) (lf 7674737335355692335136) (lf 1812127759)) (node (lf 1450145) (lf 1135006070466002996) (lf 1450145) (lf 1450145)) (node (lf 123709958062288) (lf 1022439170734014478) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293449) (lf 7010501416418004992014) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3211601) (lf 738671708923527188) (lf 1155205)) (node (lf 15637749925) (lf 1135039055815114757) (lf 972881979291402302) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 1008908577555464250) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811051) (lf 972881979761164350) (lf 811051) (lf 811051))) (node (node (lf 79174434898054) (lf 3383707) (lf 8191075027137100775446) (lf 79174434898054)) (node (lf 12550840499) (lf 1116987273641623596) (lf 12550840499) (lf 12550840499)) (node (lf 51133264076869) (lf 9298276018015710412876) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919587504) (lf 8191048000041778364428) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410071) (lf 1008905281503756340) (lf 891797394789285914) (lf 3825410071)) (node (lf 136901614280857) (lf 138546787287086) (lf 136901614280857) (lf 136901614280857)) (node (lf 14899888282) (lf 8855473106447699329120) (lf 14899888282) (lf 14899888282)) (node (lf 8121032793) (lf 6493920524759159963662) (lf 8121032793) (lf 8121032793))) (node (node (lf 270353) (lf 1135019265209892940) (lf 7010555471708161441828) (lf 270353)) (node (lf 46734412161093) (lf 9298167918430513791028) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280612) (lf 1044959918052671508) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522845) (lf 8191183109130111352846) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598033) (lf 3293529) (lf 828743701471100948) (lf 598033)) (node (lf 837764100167843978) (lf 1080958476085477420) (lf 8560262136579375169606) (lf 837764100167843978)) (node (lf 52232238784583) (lf 9150548933142830039098) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 1044959922079203408) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 837764097751072812) (lf 7674674279463350894614) (lf 9731956877)) (node (lf 101716973740197) (lf 9298194935630231552044) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1135030259721961550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 7674584201973245181964) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 100064618512438) (lf 8191093047033168429088) (lf 14563942553)) (node (lf 105015911211163) (lf 6863008549512073887796) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338127) (lf 1022395190134030348) (lf 6510338127) (lf 6510338127)) (node (lf 1121531562716496056) (lf 7010438366023221690382) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 55528894275619) (lf 123154362794068) (lf 792724800056721446) (lf 55528894275619)) (node (lf 963880284776317062) (lf 9297996782744185028662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798886) (lf 1022418280818081818) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 936826793993306126) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384601) (lf 3178857) (lf 8191246162823429537812) (lf 1384601)) (node (lf 15906218125) (lf 819749695819005996) (lf 15906218125) (lf 15906218125)) (node (lf 101553310987325458780586000) (lf 9298276008120105762874) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 5534689831825006821388) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 1135001673023848492) (lf 8191291199919214952470) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 100061195714606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1035951066443415636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566549) (lf 828739303424589836) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241394701) (lf 102263641718842) (lf 828750298540867616) (lf 6241394701)) (node (lf 4228341807) (lf 8855274923874838855732) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 76972458475532) (lf 53332689952801) (lf 53332689952801)) (node (lf 8389599329) (lf 7674539167076483022862) (lf 8389599329) (lf 8389599329))) (node (node (lf 1368103) (lf 1035945571099918422) (lf 8191291214212866113584) (lf 1368103)) (node (lf 13490512069) (lf 1035927976699134006) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 124805307924512) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408183) (lf 7674521155976508391444) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 7969714097152671875092) (lf 1204363)) (node (lf 3288670245) (lf 1080989263820882020) (lf 999900278654992440) (lf 3288670245)) (node (lf 51132458688581) (lf 9150666024534118629430) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 1022431476434206768) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 8191048005539336503318) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 8855355984270085161004) (lf 16174686377) (lf 16174686377)) (node (lf 5704933443) (lf 8412724216084984234060) (lf 5704933443) (lf 5704933443)) (node (lf 7584161841) (lf 7231799293808627335180) (lf 7584161841) (lf 7584161841))) (node (node (lf 5838921751) (lf 131950321729582) (lf 7674638252865355120666) (lf 5838921751)) (node (lf 11511025036863824265240) (lf 1026932871938015278) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043033) (lf 9150611998930776129622) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798679) (lf 8560226075896518934540) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375563279) (lf 112159246417996) (lf 7969930276531855818784) (lf 6375563279)) (node (lf 4765294659) (lf 1080962874132299828) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 1022405086275698708) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244301) (lf 8191093037137563779086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3424597) (lf 7010510426915794632724) (lf 122887)) (node (lf 8560118009301034123428) (lf 1135043453861691397) (lf 7674737355146901635140) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 1135009369000886330) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 1022435875822960708) (lf 1941731) (lf 1941731))) (node (node (lf 9597698182) (lf 3506559) (lf 7010501420816051503126) (lf 9597698182)) (node (lf 12282388643) (lf 8855401020266358947884) (lf 12282388643) (lf 12282388643)) (node (lf 51132995510293) (lf 131948912214094) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085497268139327664) (lf 7010483400919983849484) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972893717) (lf 1080962875541815348) (lf 972862188082102298) (lf 5972893717)) (node (lf 1531963) (lf 1026943867054456878) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 9298240000213807661152) (lf 53332555767885) (lf 53332555767885)) (node (lf 113643491687329514818043960) (lf 7305577264003856629774) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15100813457) (lf 123154362794062) (lf 8191183121224739258404) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 8855473082258443518004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 1022408384944848918) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178789) (lf 855762000700489742) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1106053) (lf 3490145) (lf 7305766418486741418004) (lf 1106053)) (node (lf 11068532859376786292772) (lf 6862999537914772619308) (lf 999913472794525776) (lf 11068532859376786292772)) (node (lf 52232104501263) (lf 8855446063959214129210) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 1044959922616074328) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 94563637493767) (lf 7231979443291280621590) (lf 10805715085)) (node (lf 12416622741) (lf 819754091852234798) (lf 12416622741) (lf 12416622741)) (node (lf 122610110882003) (lf 1080990361923141710) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 747674510131773452) (lf 2023635) (lf 2023635))) (node (node (lf 483355) (lf 1008906381149601846) (lf 8191102054232423186464) (lf 483355)) (node (lf 2072763) (lf 8264961099116549947444) (lf 2072763) (lf 2072763)) (node (lf 6376054863) (lf 1022401787203895308) (lf 6376054863) (lf 6376054863)) (node (lf 1711436585663037532) (lf 7969669057857863204878) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88255274378863047984037892) (lf 126452897726548) (lf 855775194840023078) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 8265060179407863906358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805324288199) (lf 124804905271322) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457327) (lf 999877188910809102) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006739467) (lf 3391851) (lf 972858889547218964) (lf 1006739467)) (node (lf 34637904994319) (lf 9297978762848117375020) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461164236816) (lf 1080976068271784012) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 100064484048942) (lf 8560289131788860375062) (lf 14161207443)) (node (lf 105015642841239) (lf 1116992771199516718) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 1035953265466703956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852433461) (lf 7305766414088694906892) (lf 7852433461) (lf 7852433461))) (node (node (lf 1279072873453092876) (lf 963872583899070522) (lf 7305766425083811184672) (lf 1279072873453092876)) (node (lf 4228309039) (lf 918833285667848244) (lf 4228309039) (lf 4228309039)) (node (lf 53332555800609) (lf 1022399588314824718) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 6493974567954688507918) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1135024762768031830) (lf 1044931877553274928) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 8265105215404137693238) (lf 14027399365) (lf 14027399365)) (node (lf 108807751456828358694338600) (lf 1022418281489170468) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211577) (lf 8559964871516177481748) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597587) (lf 3440973) (lf 6125057704176870785044) (lf 1597587)) (node (lf 7046832169) (lf 1117018060974129252) (lf 7969876249829001691198) (lf 7046832169)) (node (lf 44535388872717) (lf 918836584202731578) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 1022421581366280248) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 774698310208405636) (lf 3375485) (lf 6493974572352735019030) (lf 774698310208405636)) (node (lf 3691421747) (lf 1008900880974069804) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8486529206778466173004) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 8191029985643268849676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 819738705199775878) (lf 138547525812270) (lf 7010591495007622332442) (lf 819738705199775878)) (node (lf 12416639157) (lf 5637783598) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905540248) (lf 9298194958719975735382) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130775) (lf 999876089399181324) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858199) (lf 1008918473160097799) (lf 972865486616985632) (lf 6375858199)) (node (lf 13624729795) (lf 8412679166894570913844) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 1022421578950361108) (lf 811043) (lf 811043)) (node (lf 3277077) (lf 7674638246268285353998) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3408215) (lf 7231916391796985692180) (lf 1171591)) (node (lf 3959808043) (lf 810742494416715820) (lf 8191291225207982391364) (lf 3959808043)) (node (lf 130305886822541) (lf 1035930175722389562) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958091) (lf 1022431477910601798) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 100064484048903) (lf 747680007689912342) (lf 3288473615)) (node (lf 6863008549520194945170) (lf 8855446056262632734764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726246480931749908) (lf 1026938369496236110) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 7969714092754625363980) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 1135006071070359604) (lf 6125057710773940551712) (lf 10268893333)) (node (lf 1414162721943142426) (lf 1135030259721961518) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8389402717) (lf 9298194966416557129828) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238745) (lf 8191020979543525720078) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11208532131) (lf 136348368306254) (lf 8191210142822503530532) (lf 11208532131)) (node (lf 1026930679425286276) (lf 9298239976024551850036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 1022425977131155478) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 7674728318260832927758) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3424613) (lf 8191210134026410508308) (lf 1646727)) (node (lf 11611234469) (lf 7896017206044386557996) (lf 1044953867785830488) (lf 11611234469)) (node (lf 100949364644899552838074382) (lf 8855464078357723643962) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 5682236762817187397644) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 1026915281966759980) (lf 8191210135125922136086) (lf 14027071633)) (node (lf 12148056213) (lf 98961684070446) (lf 12148056213) (lf 12148056213)) (node (lf 135804653084887) (lf 1135043453861691470) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 7674638245168773726220) (lf 1728691) (lf 1728691))) (node (node (lf 2214813717) (lf 1080963975187660854) (lf 7969786161343779700768) (lf 2214813717)) (node (lf 2072757) (lf 9297978767246163886132) (lf 2072757) (lf 2072757)) (node (lf 15034212566) (lf 792710506875322380) (lf 15034212566) (lf 15034212566)) (node (lf 1720439936224313406) (lf 5903651735997144842254) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 125905692565667) (lf 136348368306260) (lf 828759094633889840) (lf 125905692565667)) (node (lf 5973286983) (lf 9150503894947532996662) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 1022408385615937568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 5903633724897170210836) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10403029131) (lf 3539307) (lf 1044916484390486036) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 7896044227642150830124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085556881) (lf 1008918473160163404) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584210991) (lf 7305577262904345001996) (lf 7584210991) (lf 7584210991))) (node (node (lf 3556941843) (lf 112159112134702) (lf 7231844337501482516506) (lf 3556941843)) (node (lf 135802505322647) (lf 102260219002926) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603593) (lf 1080990361923141716) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549861) (lf 8191210129628363997196) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228128795) (lf 1026922978682372154) (lf 8191210140623480274976) (lf 4228128795)) (node (lf 12819316918) (lf 8855355988668131672116) (lf 12819316918) (lf 12819316918)) (node (lf 6510288977) (lf 1022408384407977998) (lf 6510288977) (lf 6510288977)) (node (lf 3482023) (lf 7305631307199385174030) (lf 3482023) (lf 3482023))) (node (node (lf 127005875314855) (lf 1035951068523839584) (lf 8191210153817619808312) (lf 127005875314855)) (node (lf 15638077641) (lf 9298122883533751631926) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659625) (lf 124805576359972) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359035) (lf 7010456383720266088468) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf143af93290b994e3e9ad8804a71b1c5c26788430b9920be4178795913a1e529c5c14f2713037403a538786e22be29c2c0df00e94e0e41a84bca70327ec4fe8074a6ff49ec3f7537d86da2fb29bdc50d0f1b01543c6884ca6ef4ddc3c5537990964dde4498830a6eb0e2c35747bb91261eea9b9c0d500e94dc60a88074a6df1444279536d85320a5c03a536b86160c0c079814302414da610b81d491431c6c4505363913221029acd3590a3a2dc29b0c85910594d669b09359178219c4533823d0cde2e043348bb30c7224ec9b1852d0a6222bc5cc84a102aa1ffc1da854307820cf43ae9244a6cf0544118936581c201d29b1c7cb10b64d645e08663177a19c4533823d0cd22ecc2cd866f1702192c04a8b9904b21bcc1da86970b594d869ac8bc10ce2299c11e86691766166c3378b810cc62ef432585490cf61dac5d6855d17462e341b98713080a49bc3af4809901a20229acd35914ce199c9afc76317794d761ff86228fe71fcc9adc88310d94d669aa88af113e192c3b18bbd0cca19845c08bb30dda4d5e2a38756a61f18cc9878804a6ab1ffc941530d86da4c329a9d28d113d20964578824a6231674988534781a602c298ec1851d392d7632186db0a65228608b82f08f030f1c2e6451d8a3a2b923bfc53d0cbe0254945477b82c605b47ff451d8efe1dec458851c8eff0d5c5e0933d263a2e34055855d17460d5c5e0851d116e1e043d988b50efe1f5c1bd8689127a24ec1aa8a670476197413e828126a606ac450834702b60e4c05b92cd1f6e05b479948a1a6a6228499a893d1276498c9a88b5d022e06a40b19346a6a74cd449e893b034a069c0aa811724c62d749a8c2b506fa0d4228ec37b0d124c7499a875f0e262e8c2ae851ca69f0fec03a534d8f1a0152931c6470496093493147f991261fe2427c84f0ffb21443fe534b8bb6187a3c2c7850f954d1e9a38756a64321ec319531da6960d1c99a835717824c8498e9232a6974d2c2088530a6974cd449e893b0a62102c5c68b8106aa299c0528ae5016e02540558e6ca6571b7c15d82bd265614d29a4c52f0dbe0d429a3c6ef17314d163bd88a0a6734ce442053438d124ab29a0c06d267f01c40dc533d8eca2eb242bc78110ad4bce02a92f306394cee0558fd68a4303cc093451d975a0d5c3b28bc089ef1474038852089e313dc36b84f0a673226445953378b3a174299ac55b17194cce11482230b814cc62d185a7040921d63c288750c654cbe3ab8633113e22bc43a532d811a0564995c40f00454ca698b88b2a64f16942d380229043220c41053258ca6119c202809508594c8e33992d4a64315145cc531f8b421bfc33485c0a63b0dec5725301a60222b298dc59d0c6621dc3bd87d310d222c413f85d108ae1d7a3ecc59d100220143bd877f0fa621a443d827f0ba2115431947838f061f6298cc35702b91f563ea9317913221aa98ac23f04f54c4e11d828304f549b69368632a6230f1c2e8484390da220c421530f910621ea986c2a706714c2e11f82a706814c260a2811ea60f12542675305893614b28fcc69b0d2a47e2981c8b10ef6200419c5301915e227a97fc8830fad4bf611f837104fe1d7c97dc7d7110622d297cc0d101a60e4a97bc04304054bd618d805525e71fec3c6c8810f194bc61cc83d0a5df010c2ea8204a5db00cc11181bf03d14bae02182250405027e0178267013d4ba624d852ea5cf03c407786e0a5cb047c3938120a5c70ab4182410b80620ab415c810aa5c300c437e811289af135c26f86e0a5bf00c40a48074a5bb06fc0f3439f808a0e7c1e752db8086091410251958b4216941de518fa2ee0f848c05183a3060f741ed9184a307463c1f19182a31b4b6c8ca83db23194b6e1f083e723054b661a781c5049d4b5e1f783f108814b561238648a5a703b408552d182ba0d3c967c52b0c914b36076814902154b2e2058648a5930fc424752c7808a0fd403a519d8d2e1a6c8ce52c584d64b02961c34702b94b06017809ea57f1f6c3dcc89d0f714aee02192baa57b088c02181bf040d4aee103800b00e9205644d8814a57311e403a52b7868206a495ac80111461ec2959c36f01560692958c1d30ef94abe198833300e94ab638a83790ebd4aae1ff8074a5531bbc3898495254f4a943ab889f0f0a1ffc44383390c5e1b2a952c6270c564a8e36583392543222c44c8802a53f03ac088529d86e64a0c94dd27d0ebd1df62a183b50de602542cd85b310be1df43e6881f24f218c4217529980d2147a94bc8230c661e0443e5295812a3c52949c71f0a2a13ba948c49b0a6a4a3e20783d0a51b22bc3ff448d856e0c8c0fd8302890f121c036848ca5171194202842c8c37186c29a52798cbe49e293ac59b0dea196493a52898b4216fa943c7270dc14a162058532a5070dcc0ab9281847a0cf293fc3f90e8d49ce08b81a29a8f351c1b9927e9a8f1da46a3927324ff31943b283571a9149ce93987651a9149f6458927b91462002939c6f924e61ffc3c287cb06c20d7c5668bb7047a1d6432586690cde34ec65281d324f3025412d527382ae49ca93bc2a1067149d60e985b2a4e70cf419d823d05422b341b18bb6a4e30fec310526f8c6622c4936c8a310ed49ae1cc83ef0df60efa934c8af1159499e3c088b6a4cb02540ba52638a66186e25084a30045186630c80730c35) (ReplayFast.packedGroup 6 0x22bc44388ad0d961d7c24985490ab2256a7c8c59b10b61f8c2d782c50bce0c343a44f8d8dda166c3688905129622bc44388ad0d961d7c24a854912b7154c484936f1219252e37686550b36216c3f1889f0b660b2425b8756917f1c54003806100ae02bc1b390b30066230c46288e50d1207cc7c585d108ab115446a45d1853e166c45388a51106226443687f10ba2173c17783c50bce16ac161903888ab1bb432a875711b615049e188d083e300cc01793cb0012018c02b811f000e018405780650016080c0188025001a00d40338959117e248447b88c912b6074c7c581f112960f440558f911e8e3e4c7958385070204ac1ed845525ea3e3289fc19d0ebd42ce2d193ac9f1742cc7c58385030644fa9e5c293048e09c29e4c721064e0ad41be8827060a4cc410286010d1a1d3c2ee84e5079d4f1e3f493c591061f3a9e1c02f006a11f422553b982ca372a93bc23f24ed4eb6300871d276d46ae22488fe84bb0974324501f8c023b1e34686ae9057220c415488991120a844bc488992f22434400c23f067112b60188033275902ce76380b30c0228ac2f38035275e28842cd803100ae002c0198065123a081434288012772259438c81f32356407c2e788691146222425686fd06560b8c1578385131a0da48d444ad8c0228ac4b28719006a4ebc510859b127e1bd414f86cb095a278a9dfc2bf0dc14ee69dc893f20671bf481953b9864e1c8448e806500ae02cc300800b040a20042f38035275e28842cd86f5070a0c0c369829d056a1d2c4c6823f277223bc32c85af10b6217c43088af1132220c3ff87cd0fd20cfc12d816505914ee60318061005e00cc9dc48018166180451586850bce00d49d78a210b3600c401993bf12ca1c640f985cf10d2228c40093c3127e1bf419582e3055e0a744c693c1847e4f029e1c02f0066074c14f88ef052609c411c8247131a4f061b48338a77f00d49d78a2100c6018401780330e420c9c1c283030da60ab43a5893f03a623bc9dcc29304e21904359858d03714ece162930390c2220c3f44ec7816618045158031005e015c005803300ca247410293b3278202cc3008a2b006200bc0198ec7006a4ebc51086f50166180451585e70b360c9c9df9303072623bc1b3837d0cb208ec4c685af05424ee443253bf8dea166c140829311de196411d93bf0b5d4f0649f86fd20663b1e4b281f3203e3b1c0b5913ea77f095c42f88990f994ece05986011456247434285e7006a4ebc510859b006200cc9df893f0dfa0cac81982e312ca0d741a9829d0e3207cc477898d0b9e08ec1b493b2a77f02cc3008a2b006a4ebc51081d311de0a4c98153bd8b9e4ece9c78338a6071a143889303274f156c4e1530f8c821aca950c23f05424c3c19c51ada5fe2012835cf7905863ca2831d2a10d9540ce0188033055a4e9a059c033016640cc36785a31456015c0058065123a08146fa81f3276540ce059863d0d5e00d49d78a210d9e1b543a49033052623ba819c1d3065624fa731c20f1c21209e193837d0605115622a802f0066398c0618f7488ab00bc01984548167209c0598a2b235a1bf449f89e3006a4ebc5108057001a019c082906307a240ca831c93f03a623bc14993baa07300c401a903920c6172c83553bb805e00cc95dc6af0c8209c2413c0b300ae002c032820488ab02f405d8eb0816702cc4b291ad0d9a1a3435686af0bba1b4c00380570016003403389c3079e1154507854f064e209c149874f0c921394127837d0609115628883270e9d02ce8d686cd00ae002c03282e5016628ac10193b681671bf449f8035275e2884030806500c60b9403385c92576001c02b800d006624749dd86af052623bc4e183d1016611529ddc91d00c2019403182e500ce172495d802f000e015c00680330c82270c1e880b308aa23bc149827088ab08ec32c81d308a94ee64048338a76f1a342ef51ad938646b42a78555141e27dc9dac71f0a221d1a8d6c687123a46b49d889650e2a0a4c98151ad806a4ebc51080570016019447791ad14561c7434685df0e920c9c10153b3a76225928d6c06500ae002c2e4820500ce00341e887110cb2247411d800700c202cc3438033276225941bb81f308aa1f640e9930d127e0d4c4c644558e221a1c1bb81f31f1646b422a931aa7630c9c3908748a06700c401990332052172c80f53af8b424eba981c02f00660d7449f82710472091c4c683710ebe0a849814827938611840178033006a100c3238643275e28842cd93b30c021aac13888ef0cb21a1c48e823b0c6621dc451882711624ec422c486b90d6226441453b3806a190c9d78a210b3618fc20186870d5e0a4c477891d0cb208ec319887b10fa220c42c88b5105a11641e293b10e3a17729d8c91d0d0e015c00580651456081438883c70ebe27dc1b3837106ee1c7c4c68965064e0ad418153af8df6182c2df53ad86560b8a9d5c88310c1236e3b288daa7531d9449753a7864e0b8a9d2c6810b991e2e449878b00a911d623a9377a6ee01529d1c85f113222929c4d38b27121d2a3d0c89b0f414e8628d8074a71305349c4539f914622243654849899226d23cec849113a1e729cec7f90fb94e6e28d9399890a01d29c3d387179d4e5e44c87f0a72b1bd49c9c89911161b2a3f2c8a30fc9212e449884a8f37226c3cd53918e221a0427a84f30a92)) (q (ReplayFast.packedGroup 6 0x230c1b488cc8fab1f5432e84ab047a0ce43ff8805115e220c44f886d10ee244437687570a8a241243bc87712b2284c430c59d10c121de2cd86ed0eae21dc430854513a92186342871910c121de2a2894c89571974017803512fa23ec4a189810b361bb411d81f30d0a1c642e7886710d222bc451885b113e21dc25585ac8fab239446488c3119a1f3e2ce86850e3207cc11f93bc88ab02cc0f88035275e115447989331246166c32a86ed047e1a249d487cf118a1f5443dc89f0faf22bc9aa47d5806a4ebc49986ed0caa256a3e7c02f00660a4c13886410d6611f449489270a8e10149974455816607c43e7888908a912ae3ab86330806105c224896888ab07c401a93af08aa24444be88df05264eec1b88689203e179c93b8a13100a1674388888310da173c0f987d512b1115637881f1005e015c005803300ca166c32a845505ca0a7c10190b30956230c47d891505264eec138836d0d02179c11c864106721acc3ff88050eca22bc441890d10b6227c43d847d0b5a1d5c319841711fd12ae1bb805700ca002c172820321660a7c32a859b0de212aa22ac02f0066019422a88c311ee0a4c1388721064e407c32092db07261acc18186d30e9616343b2890c88ab0dec32a859b0de207c40178033006a11543448293277609c42f382390c8e1f5c93b87ff100a22bc441885b113e21ec2d687570c66105c22487d5128d1f5e0f887d512851f3e05981f1006a4ebc02b800b00ca0d9c3e782e5040642cc3eb88f31266248c49a8655047e0a9c19c81f30e321a143ec89288faf02cc0f887cf0fae222612883648faf015c032800b05ca080c859836703e200d49d787d7122225f446f8a1324ee0a4c2ce81f30e321a1440293bb1106179c43685ce8faf0a7c378836703e200bc01980350caa1f5c46188fb052609c411c864706721ffc457889f0eae151c8d547d78caa166c14f86f100ae019400582e5040642cc1b384ab83e200bc01984550e2a1a2414993bb04e2179c11c86410d661f5c23e888924ee1ffc4028803115e220c44c885b113e21ec44585ad0eae18cc365841709562652444c6890e2a26044b4896d03e6101498d47d78d121c542cd87d724ee20143b2888313fe21b4430c1f30b9d1f5e3b289788f9f07c401a93af0fae19743e7893312461bb494187ff115e227c4ad47f1826a4bd23e7c367006a4ebc3e7891112fa49dc3ff88af113e1fc23e7c36703a61f3c47d82a1047a0ce43ff88af129624123e7c1d30b360d9c378865d0d1208ec44489090eae229c44f8883115e21843e7887b0ffe16bc2d9825704b618cc93b85e7083225a423e82810d6d242611d81d30b361bc432e93c312120a8493b87ff115e216c3e5894b0b66096c497c425132924264b4854112e122260e983670eca25e444482a10ffe22bc4a589ca8f0b1e143ff47d786ce07c401a93af005e00cc3eb88f31266231449186550dda0a4c11f82710c821acc3b28157125e0cf423e87ff124e22bc48447d786ce07c401a93af005e00cc378845505264eec13885e704721f544a1895911ee49dc2cd86550d121ffc40288af1106216c44f887b0fae16b222ac035275e230c46688df24ee1ffc457889f08a91f5619381f1005e00cc032829304e2407c32392db0fa9242644f9356917f156c3af47d58012001c0ae872100c6015c3ea8307024214cc456c6d109b61d2a3eac6df0a6507c60f885d18dfa0abc25641f180ae01940058067001a4f2410190b3006600bc9e58035275e07c4456805700ca002c101802f006600d42e88715117e23cc49989350d1208ec1bb859b03e647548d48ed30b5609542e787d504f522fe02b80650016080c018802f006622fc4888a1306ee07cc8d48ed3206e095416191cd0716474245fc7150cba015c032800b0406018c0308009000e074c057811f06f20a7c378803323523e3c85b82eb058a46cc45f838b04ea46ba45fc59b0fd21fac441880d10c222ac44885b30eae1b2c25589048ba300c401780331186231446f88e50d120ddc38a86f10caa07cc8d48ed3206e17440b88756915b00cc01793cb00ae0194005820300c2001c4ac892111ee232432a81d30d1208ec4568257015e0dec8d482751f1d22b60e986ed0caa166c3e687d11132203442f88ab10fe16cc3ebc7570c661d9420b89532786251a0f8c05700ca002c033800d2792080c8598035275e1cac0f88035275e019c032800d0016015c9e48033005e4f2c10190b306ce22fc488893311be284c11d829f03e61f5c3f8c90913a11f5e3448715114e229444f8883113222bc3eb87f1115a09fc89f82f09213197437887570eca15044fd93c3134522fe0338065001a002c02b8063279200cc01793cb040642cc38a8009023e001c03080af06ce195437688bf121223cc49a868903e63e2c4f68883114e256e4ad892c93db08ec2cd802f006a1f5c436827b0b9e09542d58ed492b71d5c9d485412786249a484c715000e018402b80af06ce00cc14f81d31f16242448a868912b61c7c4f681171e8e0e0c13a90b492b71bb432a859b1d1e3e444578887115a1b2c3af84930a9215644ad4e8f8dda166c36889d5129622bc44388ad0d961d7c24a854912b7154c4f6936f13fd242614f871506ce00c401780330d0207cc4ad871f1212045c7478fe1070a05ac84d495b8dda19542cd8f8d1f22) (q (ReplayFast.packedGroup 6 0x1bbc3ab51afa7ce46ba9f5c65d0ead4c6e98d8af4a7d304643d08778a7af304c5f1868327ad4f9e37f86690eb14f960429346a7c7021405853e18c721d629efc0f302b94f7638b88b511664d6c9b1888f099e179c27d874ea7b70a841a05265836249929ecc5ad097220ec43153d798261c449e993d58eca4da29e8c23f27a14f4e2a88be2a7a31d5c9a9833ca79f035405a52618e6249829e6c7111f154f2e3378758a7930dec81c88b510561c4434280ab105a117420183c7274a2fea997c23f265d4f0e10e92f4a77b08ac0f653bb8df21d22148c2330c390a36148828d00e93e467c893b78ab62f8a983c0f3023d3e469838f90a75f1e243ef828a893f13c4277849f023d4eb62f385aca74b1574982530795ea304c3888685260e4e6e60b938d8ec24da67c58c18a60f2bd41bd8c13207222c49a287110d0a3e2c9838c18a6431bcc989c3b50b594c1e5f8871f0eca1bbc60285110e961bec2a28c0d239b19543ab4f91a39a3e4460c5267a4ce2fea8e6d1cd260d4c2e11f8340a39b2fec93391cca3ab034c05a51cd95ea47342f3874f18262fec8ea8840a39b2bd41bd8c13207222d49ad8bfb0d0a473297ec23b11054a461cc83d2a4cf155c5f14f9198262bd43428f90a35f17ac60650b58eee1de27c8cbfb0ab2304c38b8f8b86ae0d844b6cbcb253a29d2420c7631081254e37a8f908fb31a2c3ec48bd807a499a457c03d235d02be01f80ae915b16847c547ff85721ffa451c59d27192276241939a91370dd485a45bf8b4216fa3c0c7170f01226634492fc912f0114948477d8cbe1df22e7c59d0b9d224e36b88ac912305b44b6488f8b3a4e92446c6672795209e15a8826910f1c7c4a9488180564da233fc67f262521e61b4930a90cf01fc96145ad8b3616b22e6c59d0b99075e01581d683b300ac0ec41d5805607521dbc02d076d025e0138096823300e408c41078052041a056c037015907de01d81f683f300ec0fc41f5807607d20edc02b03b50f2601e83c890bb228c42e4859915e21e241ec8af10cd2046457883c8fdb22bc3f6480d910220423e3c8810f8d1ef644087bc8f8b224c3e247a391261e8a3f5c80d0fd51f4640687d08f6b20343da47af901a1eba422c859108920ee42c883a9047216441147b390b21eca3d6c8590f59220e441932090bf226444b47e791321f9a41bc899106d204e44c885e9017202c4094873901621ca419c80b106521c640588bc9037202c40d485190a221c23efc8510fbd1f2642887c88f7f21443df480f913a203a3bbc89b0eed1f0644d87c08d972244365487f911e1b2a43ec88d0d9521e644386ca8c6721fc319479190fa18ca3c7c8790c6501563c880548f131e3c02a47878f1201523bcc78700a900163bc8004a74322e43af45af8b3616ba2d8c59b0b6116ce2cd85b2a563197c958528f808a4a3a87fc03f21fd4c260209308895b1bf42565347807e4d1a9b7c5a3276d4dae33293c2a5cb0104972409f81b2027a999c5a126654bc602292f08a43010429052dd84464b7296cc08b25b14b3601892cca5a700c4969535780fe4b12102c0430409081e02182068417010c10543d3808a0f4a1ebc04507ad0f4602283d0879f01141e743d5808a0f52104c0430411079e01981e6814b00bc05240a1805e02820e4c5a703910e8e2d283a2822300c4088410d8062043205bc03f016d17962d185e4a53f00c494f412180820482091c0410245049e0208126824b010409240b5807e02d2058c03f0161028e01780a2814f00bc053410f8062043a08fc041023d044e01881128b8316842e045c58b4217122f1c5a30bc517862d185e08bbf168c2ef45dd8b4617720f2c03303c907b601981ec83d300cc0f441eb806607aa1dec03507790eee01a83ba878300d41e043bf806a0efa1e1c0350785170e2d085c28b8f16842e351a9807e46a29aac661275d4cc60219330a32b00d48ca526b806a49aa8e6c7170b3a473298dc37b0ab240e2983c761182d1dde3bb8004a4cf03348d751d5878e2f8a420c37b1081474606692f4908313ec38b8559207222cc44c8841260e2fc28e6c78117c546be1ee8474815f02bc04380890c9146ae24e849f0045173e34085ce905b1a1c22d875f24ce20b28d4c0d521fd44fe36786d50e8d43fe04480b0a16b1a242ad80ab255a4bec13f509b8ab6156466350738df6182c3a350578cb2074c12b43a18742011427850398d0a3e36388875e9f17169c32281e904e13df62cd859d1a7d3d1e202846508b53a3e747854f0a96331a747cccf0aaa34422dfc6fb24fe16fa4ffc6890d022d1a3a8d1890b5645321d0c71f09e213cc1d083d08e9f1d3c366875093db272c2cc49d59dfa41740b5917c939714649d0496d82be05ac756495b828a050c3a549538a2e13d23ffc7ff003a03cc102830a86531c843ff830b06064dac08d832900e9250e4a1816d02de3a1a4a1d07d02d63c7a49ad14f20360b0c8b849299d6e2456807890982e245f2445cf3320b2114482b4877a0e63cfc228906e90db45dc7bd845122f11ffe020804306151f567be90a5031e43fa255c543076a07c222acf731e7e05947364203a20e42b40c78f8483e3419c89681651e0d02ce0598035275e015c005806503e2115437e832b095a40cc14e86d904060d743a490b30bce1f543ff84ab06e20db447b47ff9192) (ReplayFast.packedGroup 6 0x50baa16c495285951de37793eaa89b195ca2654758b361bcc9c95473975634a40e98abea8e3140c27e8d04a8a71c84a29482f905e025aa37c0f3024151b611d941ea8d730d42328c28a8d30ad437054538dfa514aa32c6f728ca2e5aa33c1d30dea16baa32c6f31761518e14f9392a8c31d94678545f8d861d7aa2ec76518ad516e37d85c6a8b30c9c37c874aa8af0adc10254558c560cfaa29c3210e9551463158756a89f074c16254258cb65092a26c3b50b65512e5bf8465171551261a486e0914307cc45054478eca2eaaa22c5112869510e39186e0a8831c0c94452938df64a4aa1fc6f127d550f632d8c98a87701f401154398e3a1792a1bc681284622cc95653d18df64f42a1ac71f285550ce3788756a8631a1c956542f8cb61d5aa16c11709a314042685413854e504a313c6f10c4e21faa15c6fd06561d2a313c6270ead50a608b83c709a91c6638c871b1a35509e09f811e83c7078c2e054258cba2a5a81cd039265221823f9c7f305dd508e2ce8719272534d63b087651a694bf634592fca8430a04a0fc0ab0d1609f2a0ec17b02fe436aa0dc6e50dde3412a0cc859113d505e039806f0a4d5056055868b1e8d504e14f8b6ea80b0a9c19d53ff828a04929eac0d708894f4e035806f03714e769ce828aa76f01a4248538d82ae0cea878d0f103063f52136c26d0c914dde0a0811ea643078c7c5c66d0b8d2fee33583be97c7125425c496d855e1b82412d37708e11d6e04380b68b7f020496044cf829a01d21d0d3b7104a0e8460c86f9182e2f8c38486871f150e864b685bf104a1b441d0933b17ba1b343b08c170df630345f886550a820ed49c684fb0a224c845fd86770eb6133a9c6c6fb181a2fc4368933b17ba0ed42a086550dfa2d6c371938d17f61254a07538d8df630345f886d126762f741da86fd16b61b3427984ef24d64a7c0829068a677102c29653218df6303432a859b0dfa2d6c5f886e30da216fc2888bfb0e2612549ea4825a76e209460c93cb17ba1d641af83610cd250145ad4841876a150c92248258ec22fc42a28bf10dde305c1d0871d0b7e25b44208747104a17f44098c0d114a4732420cbf10dde0e844b68be30d0e168c2df8c170e3a21045fd871309f64c845ee933b11664ffa99dc495106e4d8c25c93d1076a3032990c96d081614c45f18af527ea4cea949c71d2719210624d85110dc213cc420874a904b1c74949895f12ba1d1c3a58825279a4abc5ee847f0b2d05d63d68174904b17f49908657181916fe1d08c050eca30643b48c170df22f8c34393cb17ba1be438e93d30b462fc44128c0d0cd217f4a0892890b7e500e37093c9873a0eea99cd33909a14c862f385fd26423032408c3b50cae133e3798495097220e441a93ab102216b426785e7078a17729c6c5fd26d317742f1863526664f224b6cbe30d0e15244b68c170e124e324b6cbe30d0e1524a018c190df24da42ae8bfb0eb21c4c4b65369a806306437c93cb17ba0e8438e8be30d0e15242d18c050abe126c3709411181a2fc4412c65708ca101429b83b50852207441293691e8d504637c871d0bfa19a49dd85c106c20d7c198940d83860792a01cbe30d0e15243b28c050aba2fec38994030da21b8c37e86fb17e22d6c60684950b3619549ead3d5179650345ee83b50a82503e08284bf0eae20ec454540d96b62fc4205853302aa14840ac81110a8a04147f98757068e22a482e87ad030a05caa01c765180a15745fd871317c61a1c2a493ff0aba2fec5f8849507421c4c2a488b311624d8c9a293d1181a195437793d78a8a1d5a9e8c71d0bfa1d1c3a484fb0662133c1e285dd0bc618d49e4d2f7037e170298dc399079d4b960ab93d0a52714643038746a4cf08a497b484181ea21027edc1c725ed304e07992e487432f8c2ad8c1317c6499c1d0929317f60f1c98d8c1717c601b457a80b501563f2c1f98fdaa6372f8c9498bfb27ae0e846099267263611849e48af4a63714642cb8bf1071a4c6a949cc1317c61a0c9498c170e164e32949d3d70742143c24d926725260fc41fa8597071a1d3a7edc3f51faa1cbc7ed480b876e202c02a539b87e60fd43a3532f8c2216fa933c54918261a04388926727350ee633583b92511499e6098be3265e2fec1d086810e22499c28c854917e24c6c1c69402a7ab0dcc150875f273e22c298dc495078e4f7498d532f98261a04388855d24cf15249ea8c048743304c1d093b7182e1c2c340938c893f101499743a1893e0e849334f9181e621060a1811e893f304c1d08bfb10823e445f183d5078e0cac1998b5b17e2044c082906e87434f5c4208f910a221c7c1d08143023e127ca05c01f07a150260a88526a7af4f5c602540797ba50166068a7525622fc29e6c1b7255d46be11a861c9083304c9e6855d1082305c3b08c190d022fec2a48be3078e2fc42808495235e228a9b4c0ab15e9210660993cd1f2215745fd86810e2e15245f1884126d125b6338835712d92106609855d17f60f1c4ae895f255e06dc2a4884128072bd49e484610b3121064208af4a803052408753ff8ebe0dec57a53fd85420cea9fdd101099244129fcc2bf003205729fbc1d312a54fd604280b6a79b304c602876518322f8c341854927994fce973810ea7e31e243ef8288a7df17ac989c6572625486e399872f243549869309214a7db)))) (q (q (ReplayFast.packedGroup 6 0x9540018909201e52f41149153037a076c024804700a61e5c3c987bb1102075c16083a9021e0394076877700f243f23e1c46d04aa000c484900f297a08a48a981bd03b6013c02983d9021a044c00f80ed05820eec87e81d5082601e43dd87c2a97b00c40ed83d900ea00440864833846a0e4a3e1c797012d1e662ed83d08ac712dc8be446da31e46041f3917507320fac8bc81cb03ee45ec0ed83d9077e0eec33585c10df6148c27284dd214645fc0ce93cf1ef5000e0e581f722f6076c1ec80032302463c1f583e722f245d41cc83bf077619ac23f85c10df6149a001c46d201e000c8ba83e322f203547bd807707b645dc035825503ee45ec0ed804f07b2158c1d880970f2e1e4c3dd87990002039c44090a3058613948b387450a45158e001917507c645e406a8f7b00ee09540278049008e014c2b181d70f4a1edc3dd80e50eee1e5c1d380968ac7000c8ba83db22ee01ac2b1446d800645d41f1917901aa11b47bd479987b645dc024804707521ddc2b1c1bb037a454c2ed820488db076c08680eb01da428c0c790fc8007076c001807921fa245417cc0ed02190bd617a82f30dc1000e001825503ee45ec0ed8051009e014c1ec83bf0786007c1cc841322ee025c1ee879722f21fe423f85270e561d148b3831d05820b0ca5e400380d6095402780530b5216dc3e18413012e1e5c3cc87bb1066075c0dd8001000606f48a982f90ac211fc8bc94bf0d3611b217cc1f722f6076c1ec8de50ac6147c85184db05f11f0e1ec83bb003e1e9217cc51f0a4e139c2fe86e105f2081a3d2c08f03b6043449447958b0e1f0a2b1c1f722f6076c028805307b2147c29384c30e561d142fe87a522ce081c3fa82e5063507de1f491790ac603547bd879503ed1f0e0ce917e8f2b0fa48bc856301b63adc06a8f7b01c2456c03583e522ea0f7c8bb839907da46041ec8de5082610cc21c83d10b92174c2ed864922a61e543e181bd228a53062dd83be8f2b094412a91450b7607040f345638ac6428c1f2917507be45dc1cc804507d245e41f6918103b60f646f2934f045208bc11a823322a645148b3915b037a0baca648413087610cc21c8eb704aa1e547bd83d10ba6021c3244795809e014c13a80770f2a07d20fbc3ed23020f948ba83df22ee0e641ec83bd0b7645142d483e922f2014c1e894c10b92176c06d80e122a63adc8ad81bd04ea07da2b1d17d07be45dc1f2917507b2158c97854b187b253222b1c3d907be45dc1f291750732533c27d85930ac507de12a81f72962075a3e1c04f00a609d403b81f70f2b025c3ca87c28ac70f7c8bb83d907ca45d41cc94cf22fe158c1ef917707da46041ec83e922f20f948ba8399299e176c8a9917f008a076ca6880d501c23dec8ad82750ab62c82a68d34f0c0a123aa67c4eb079d530e03f80a0a9830f442fd848a83b7076c8bd83e522ea0f7c8bb839907da460402983d91bca0eec1df85a90b7616dc1e783d1228a172439185db22a606f4a60900f027e052497390a322ce0bac0fc87c30f7207641608110a983076c8bd83e522ea0fa48bc917d087605c475b4087810e02c2a58c7c10f6d4a46674876719cd2fce0de81f88f4b014402480470f421ddc08c81bd05ca081c8a945d787324a442fe83be83b71e940a89167028a428c1ec94cd22f2076c8ba83e707b646048bb83d50bb6175c8a9830905d652c40a5900f00d25304247851b22fa12dc5f9876717e1530623e94c2a963054403492bf0915076e3d294cd22f2052c807815122ce01a41ec931b231e530424586910d5652c48ad91450586076aa60c7a5299a45e40a594c0a99b0f641ee83e322ee4c6c8ba47a580d20f6428987a5091245e41ee83e322ee45d4a64c3990775530621d89288f4b53248ba84c3028a428c0a5900f01ce05448b3805100a60f64a60917907ba0fac8bb918107324bc41df85db0b5216ec8a9914505d606f4161811903b21efc3d254c1a99245d42898151028a01a403783d9086610e424792bf231e138c1cc92f1077e530434685df299a071402d806300de1b4c2e092f705720ab4011824903c953360e2830525ed532e0ce8f7aa993144c0a8806907b20f9c1f1918122f2123c95fc6ab0725076e1ec83c3077616a400d81db04a209540518eb683b7013c02981db257e0a2a056c0770159531e272819d214553163a28392a987180427b54c187b2379424784890cca192434f868d07a2463aa5fc3d91bca0f741f483eb22ee45ec8c092f107320f3c2e984dd22fe114c7bd80b70112021c32485b58b6a0efaa5ec10f201d52ee2db83bea97301f406780b0a96f1b7436a8306a96b020406d80a0a9671c84181534f806a4d3aa58c5bb078552be24d84f2a95b1bcc37a86e7173152ae05f80bd22b9409e06580c11eed11ce014802d0056409a236c46d009e11caa54c3e91c9d529e7208e0d0b96395a8d5d1ab09e5503e378940e84fb08fc13e529187de4a42a52c1bd03a9528e13281e6a9430efc220549f86de08fca4ed2b3256a0cf2a4dc5e70e9d52660f9889aa50f0ad494354978296044aa4ac8b3290d524e0a7851f00da06e2151c49510b1073615181cd059152468518e95291f035c053548d82820492a45c0d10169522606780a6a90f0deca42c6890ebd520e0c78f7aa9031f9c163547f853e51f608282c6a8f70b0c75a54798dde) (q (ReplayFast.packedGroup 6 0x3806ab18e3d07c6393a10ac2151cc63802ab9c13b0266369aab8c07d016155be9a687350ff60c72ab6c14b0a4d55ae06680bf1b1155a61fc83be860316842d18d210602345aab3c13f01d60432ab2c2eb16a5085610d82151be9558e1f583e71c69558606180cb1ad506ce0d9953caa8f003c02c80a085b70b6caa34e1daac238741088e10aac3087c10a8e02aabf379c0af8dd0aabb368c2648d92aab716842d18d131a3a17c468d5559898a32c2aabc147022555560b995538f5a201aaa8c5a10b463414aa7ccfb0bd23402aa6cc87190617ac640554b81da0442aa4c44f1049551e2d085a71ca9551671387351ca534beaa28d270be234baaa2c5eb0bde34a2aa1d28d0fc5550600b80a0aa7f16ac6f3553d81924ebaa9dc03d007236faa9cc0a1002e043a672c5a10b4633942f58ce2aa6f1b5436d85a30b4a0f4427a4e299c521cbc3988e249c5338a43998e56aa5f54aca9755358b42169c11781e8a7b3195c1da93d8aa670a5435955318b4216941df552f9bd615fc6f6552d90a21e22a95c5810b063922a94c3f70779549e1758db2aa2700c4a8955259c0236bc1618e28829305240895523916249ec19d5521aa4235c40b58daaaa4305b40b78d529bef37dc2d58e20aa2b396c0b19514aa3f393c34d8e1caa3b036c244551b8c2a1ab29cdc6d50d9e4e6a3e0c7c10ef154662ad8cbc9cab08b40f44e459c8a39542648dc6aa2f089410248bd88a222f2a8acddb1cb605b40b78daf1aea544e076807f264d5446038806f0c39543e3678758aa1b0ffc355950b81c2123a0f1c70303c54d2e1fa934a8f1b1e34284550987e6148a9a5c2292695287639a85ab1439541e1cc83be901b20344265505837e0792a81c0d92581540615a87250609499e2f292670bb953fe2e3822f251153f60a592d2a7ab037c9ea54fb8cca120406b8446a9f33e1c857819b22fd53de06893e2a9eb1aa43518648a9e7102c298532b8dbe4caaa78c6470496093430d54ef822e43caa76c597036a06dca74861529d71ad41c8874ea9d34abc03a86170e9d5396288871f29ca121424192af0e961d3c3688601251e13baa72c63f0c72165c35986ad036a5392a73c7210609539630a936ca9c7538c3a785190a361ade9b686b58d6e18d435a54e3890a161c24192af0e9d5386332847d0d591e062ce8780a9bf050409054dd8dbe14a49318350a9b71be49e554d9822e42baa6bc143024920f641e889ea65714d4208932aa9ab126c27754d38e4251a2a68c601276153362ae92e8a997081418154c98aba4ceaa63c7230bb953162fd868d0d5952fe43a87caa97b220c43e54bb8a221d2aa2cc72128b152c62d684292873208c431527f87860fec93f5333845e07b2939c3fb0785463e2fe874c9fb70c3427d874a925f0ab43704915847a0ce2484d333037e4bda440c37924e520ce2ae84ee90370ffc247466d8e420c8497141e38cda078a3efcd471a5d1f0e3048fdb0bc91eee3d2814502424c2426d82f70f2d1e9e30b80b300e91e9607a80f70f2f1cfc39c86e08f2b4b9c29c479385860752352c0f701ea1b822dec0e7020d16d631a863f0889158e30e94390c45112e2258639088514e60a3810c89b31a9434f864888db198430f44398e06171a219c81b0f4d0a1e3c487df050d0ea606d848e874f0fd41ea439f8c6a18fc22343098612141c2818aa686132abc27e8ab8860317a468e42e1855a52ca0fbc435087a19220edc219005600e4097934c81cb0c2436c830080070f64001915b01ca03848bc83dd07c645dc8ba839907760f640fb917b0006456c07280e122f20f8c8ba83eb23020f748bb839903b616d406c8447073e13742ca41db8006456c07280e122f20f748bb81f722f6076c1ec82e109ba147a170c00322b60394070917901a63dec1ee917703ee45ec8bf94c729990396001915b07b203948ba83e707c646048bc86ab091e0b840ed80e522ea0f6c8bb83e72302000c8ad8233258e00341f1917903ee45ec1ec8587079e136499d42e183b603948ba83db22ee0f9c8c0800322b608cc9638031201e00bc75b8563125e45f2072c00322b6076c01a80e522f20f741f59177230208cc96340e5806a000c8ad81db07b2039411980750086454c1ec81f722f60054a5d8041214645f40ed83bb08720b8428f85270e3e1d643a2830922ce0bac4a7804300820c34175830912ae14e44b342e1807e3dec0208795214503960fb917b07b2463c1cc94b108660f3c26e84d90a59000e1ec80031d6e0394170917707b645d41ee91790876036c14081db07760054419934e85c3000c75b81f722f60ea426e84e522fe428c1d380031d6e03940ed802f05c10ea60018eb701ca0a040fb917b03b60f64a628522874f033ca6542e1a58e08d4140839281cb0f648c0918f07d60f9c8bc917508765322001c0031229025e07c86e0809303540584047838607a2001c003228a07dc8bd81db07b23794023917507ce0f6c8c0917700920434117801d25ce0b8403cc5b903d1012639c84e30a45011e001914503ee45ec0ed83d91bca0b7c087801f077e16ec2de918f25ce138c98d400383b62424807879304aa014c23680031212403ca5e822922a606f43cb82c103aa1efc1d487c322ea013c024804700f2025c1d3800501ca1e923cbc1db02251e4e08680ed21f90ea63e1917508da) (ReplayFast.packedGroup 6 0x1bec4849628ac772fac0f7862b0ec233d41af8b93053e58ec1ab8339187558ee38a8803272e0bbc188876117260d7c67a56398e4a1792b1bc0ab0d160dec2ad875f116a4bfc415827f0c62117ab1ac4010a4d58ce36b8532aab3115caac537184624dc2b18c3ff0d5608cc311562fa73e1fbc177480d8ae62032b16c0db014d58ae01c81310f1551060f2944103cd58a637d85c0ac4f03549f156258a2213c2b11c5bb03d1588633386b08a1b04f439a850cac3f0364afa561d81be06e2b0dc14f03715866348848aac2f00541df55d38296574c086561583ce0084a60561387360eeaafdc71f09f14aae11992aaabf30234045864881c3038411986ab0535124606f8490abdb174c1e855b181b656c2af1c2b10045578630d938582b2008a9bfc14127090bc615382f126fe0ce2406c3e3095e10741dbc80d076d56ae06980ae97c715045f14429880a10a2a0cd433053e5062834c6d10dae1d2a3dac3f107a10e6635f8632834b06acaf1839919ea57ac20595e7164e0dec0d28cb320524fd42ad80ab02aa582c0b88e69293e035c03f8c3b06aa4b023d8c7212bd90696af5840b03560dec65990290ab602ac0aa81a50f621ed493d88b9290e50c43618beb06760df461d50298a6214cc24d855e8baf0d2c32444439faa13247e54399abc656ac2a283990a5a126c68884430aae333a221d5e32b5640a42a295e7073214c429686d10dbe28442a18c9d0942110c034814d2bf2126cb028d11268241e47fa84af0a0213248348d3920de175caf055f98a8a05c42598105175e0b8c1c2835326ae316c1b98efa8733578cad595e720520e642a285490a863274667855f093614ccafd94fb27c6584c25983852bf22cfab09d4fb27c6055466786871a721c240d5961306ce1d7c45b87b3034a02ac59f5613967e582e1bd80ab1e6557ee2a28d39267f1d9c69b4399abc615142a18c9d1422283cad590292bf60e642af488191021ed445c92aca4d710f4443c07f16ba02021ccc14d028201a49a0849b0e3e221c299839907a2583499f926b02b2056cb0595e8ac1b18043a74399829a01a49a0801b0b4a57f41cc95e9267e55dc960874f0d3e4c8aaf4d5e9088157ee508934127a606e4238844301a2037c06e94fb088e583400f84a12bfa34dc3398ac3199e157c38f84f5023e0df4afd8b3e88874d049e981b908e2037c2215605828258140909611894614b2221c4432c1f2fec223526ba4d601b406b960ca4d706e403883d10b46583403f92c102ba19cc04b926b0881583622184470cd6541ab05d32724d60e6437082bb004556ae2a2854308163272814c14f037201b429380d701be0344a4993d30a8a150c64e849b2bce111c221852d0c6e19ac33984dd1a5a0efc5618ccf004257f40f395ab175e04140e9902b2052114479555e38a76578ab04c2b506fa57b2b00d6010349581e2d285a100e20efab02c1412c075604a378532abc714fcaf156018f6622daaffc31f25c5579e0a3810d05f203c429955e3835614f4644840b2bce0d9c1c483870aa61dac68394fb0cca06e465d814f0d0e578c29981552bfe1d7c38487111a12407c68155ff99760d9c45b87b3034a02ac59755e38da21b5caf155fd8036007c250815d0a65579e2ba95e6abf702ac1bd82831f3957ce3698304abcf14f4644840b2be614ccaf38cbb081653ec0dc814f2bfa0214afd55fd997602c4afdcb2f2bf302ac1bd8fb4abef035cafac07f258157ce24d94932be54cfe06f933f091d57ce36b86d1071a578e3a595e2abe33bfc0b8905eabdf1d8467955ed864e0c12af5c5470a8a31fa926cfd524aa114492655e98ce64b0422555e78ed6341aaf2c68d0bb9578e3b48d08abc31b5c3688746abbf0f1c2f588a2909b4d34426850aabbb19842e0409781f6025aaedc72b0a4d57660de81f4abaf07dc05055d5805a0f8c9a655d3802200240a583fd00e957461f98074863b0b0c18e47a18f420462219c11908660f22ae7c14f08e1573600b92c0901b203428455cb82a21d1419a55c987e20f3aae3c3fb077d57161fa83d2ab8705443a284010a45570606b80a0ab7f035c96055bd87320fbc1dd55bb87f2147aadcc23500e956de30586610d5d56d6352812085ef0bdc17f86e0ab670fcc1e740cf80fa033c05055b188760282ad7c0eb024156b6046815caafb03b4abe55ab8dfa0abc26b55a98012004403a55a7800e003c03a559dab3a0432ad2d2e70219568e034806d0a4d56861fe80df09114cde9cf8869266d567e087959da5c24b9aacdc03d072e202aaccc2350c3d565e16b92cc810302040418648ab2b1384417559387fa0514270851e909f1434427831cab2316ec1de54c187f65302a82c2232a0954ce3339532905f0514a374817819e4b02238c02f01ae01d203bc3e30182107c03b882f08e1203e1db880f102d563e1ce83c08147036c21a8083014556360348071091e19942444e638426398aac5c14509c20482ac4c03b2b0f1e243fe8316ab0b1f240fc558380da01ac1df802103d1560627480f7024155fe0799308aafb052c086529980da4a62abdc20f037a0762abcc235045a1702abbc48f091255d63328448a557038495542dd85ba0522ab1c4c91b91554605e8d8899ef17bc67b4e6385ce0c5a71ec5a31c7a55441da8cab194f17a46534e3d8be217ac65283b519fd))) (q (ReplayFast.packedGroup 6 0x5cb61b9835d15864a0c40488b9199e5c4cb95c6870ebd5ca62fd86ae8d171a2c2028874a54738bc95157279006201c3f387ad058e05cc18681ab07255c963338270ae471b7c15c840f0a69597eb2e965f0a595a862f59466aceb5a84452567383ca59ccb3a5721844a0a6ab8ed71d16f50ae615b82b8ae3f0e6cac78534ae3b2eac2338b88ae370294b3680830a655c66b1696830d655c5e3318758ae2b4d4c94057138ab6333a0f0c5c103c15c46af5854319395c3e1278648ae1b1b2419c4909a2b6430c0c18f9c8f6f1a342fd890925110aa615582a90eee1edc0ea570ba4e60f0c1fb86acae131a1c94e56f1a4f65bc2b66c1632d995c1e392936eae0b088c10255198ab25462b80c6892e015c0e08280ab1e515c063438b20adff0fe429356fd8da213e2993c15b02b24c9ab7dc6ff0b8d518e5d7946318115be65b49463178d5a36153968cadef1c049e556f588f60efab79d5432c99527e0ab949eade318bc9cf56ef8bf61ac2b76cfb721ba060c8be56eb87ee0f0ab74c3f907854a5e94b84288b8300d401985c683c307842e056c1880a5b02268c49509a15b9e0df8270adcb11f4b71c6652dc3102c22356dfab7a4a22b5ac4472d6a1122b67c2a70dde5b3ab6ec3ed10995a8637784952d4118be31786c706715b3e24a96cea95f144438f94aeadb7048418254ff8df653fab6cc6d10a655b5e0b28ec0adab0564294932728d15b4e38e85dcada3063c7eb449f8cb61a2c24f56cf8e364a9ab66c15f09795b2e02180450bc919fe0f9867ead431674b5056c980d25502973d2e702214efe00f8021277d5b1e04b815cad8b12d48cf56c3897221fe41d887ead8316743418882ad7f126c37056bd8aba535215cc2b900455aee00b810c9dd73bac20e8ee8ad7301c40378622ad67057c89056a18e2e4e4a002c7bf000959e61fc83baa0975a8482596788b8310e4b5985c0ad6f49ec19e470d8036007c0ae44d18e1a1342b5ac479077d4c8699081e32d670fec1dd56b1a41e107c77752cb8cca4b2aa31c70f28c512a62548858ad5f1c8c9b7568d8b3a5a32b56d1611f42060c86256ab812a197c12c56a9a07a44540b28edaad4f458c87c8193213d5a9632f8882ad4742ac0ce8f82ad4359e425984b7240958fe7c290ad033a468a8b8d63f22e1412e82584af209945c68b890a1033a3de2b1fd63f21aa062c7a6569f9fbe406c0ce8f28ad3b3b0c730819d1d195a6e0c58f4aad333534b4bcd430bd63522b4ac5f11a955a4e2918590ad2312dc82d443fa08644640b28ee0886f10dc21f8648ad1f167442c568d83e658bab45d12122de0584777568981020282b41c0d9014d3fee31a863f08810e6e1cd83c093ab5a0c7fd816d13a95a1e38e85de83c307840115685a9fe59cc1dd49d59ff6059c87c492993aa24a40b6816f1cf53fee7fd816320155a0e8b0904302be4462b40d04f22420594777567f808a0f34011567d844e0812b3dc0db2be948560a28120a417485486884cd241559e6909904f096a481a9a4d3490c8e14c2b3bc6df069214ca2ecd5050bb21702b3ac6210b8159cea7f807307f607942e056718ca60962938c5c124e2171a995d4f126560d42a7fc5c729fe07928f8d1f1208612d48f4566f8e121c4c674566d80fe0292b35c2932cd3199c35956678ec21d8c6825665990e0254557566385021ad2b30c6550dda16bab2fc41100455976250840f0a59596e3398448a647102c99156598b46275c99352b988fe4ae2b2bc6630ce22ab2b2ac23b20ad1fce0f987f32ca717ac430565187ea0f3ab00c6890ab602acb00875ea993126ca6454bf850608eca5f8258ac9f1d3c2c686b4a733120c9cc564d85424e32b25c2a11229566e37a880510064eac3f385af0e620b1267bc5f119ed4cde2ce9336909f04f442747a78c2a1e9a9c8c59d27210ede1f283b6a85b0f6cacd47c38db21f0a932c53d24c92f8e3778be29103156444052618e3650b290dd21b24c122b631b88acac830a9cb20450d87da14329bfc04126fd4bbe11492eeabfb103cafe479384321e4aa0ac551282959263b18d34ac470fe4291479987ea1e62af6c22f2c45572e1fa95ec80f308bc03c55af827e56baac9c5872b25568611a95caab230fecac854a58b1a5682107c20f29490b8619082e08f031a0c3c054c58cc25312a67c3f1299d02b605d80acac8f1514a3b54a38456528aa55c0c12955409e0669026a84b193ca1254318ab650c22e7c7110b9d223e388888e904f1c84413481780fa205aa83c14705f1021e069808687df0fbca83564587f254c2990c70326414c6e1f7931aa51f0fc4947564387de4bc296ec03325b9590611e836d067158fe0c181871f5d578e15995e2a3b34a3419c4909ab7a17721dcd63f19da0ee4554865d0cbe33d463f87558dfe4f2a1dcc36119ea193c678963f19da1d84679860b0df64ec45f58cb306aa30ec1b6871506c233d43278cf10cb631fcb1f8ced1212189431587610eaa33cc98690b30c161bec9aa8805101233bc1dc92f125fe22e4593875f03e609fc22b91d8ac7f196432a8aa906c233d2484c90919ea58fc67686592c7958fe4848cf506c2242467a86ff1552197c9e58c7eac7b0d8455455ef837e0812484c65519da193c678890917d657bcb1dc60b0df64ec2484c65519da193c678864b05ca0de4b1d8cf30c16) (q (ReplayFast.packedGroup 6 0x47f2600cbaf1a5a4c8c9658ac30496074c0f591b3029240925fbc14d03712e761a9827c956700d401784488bb319842fd85d892ab520445245f5a51256f49b4427d84fa04642fa876718091fbe24d94428d971b4429645f584fa1fbcb9f86e9054e1d9c1b0835f157e2eacb2083110d96200a13ec1192e7e0d8413e835f0fde1ba42fa8b57180629c4150810512aa2a7e9f38c0092ab17ac32c87548beb1c24b9f836106be1fbc37482a706da17d44aa872b09ee1ba45ce8a61092a140411e92a28beb1fbc1b682a72e7e0d8413e86e90bea255618886cb1006592c93b8a4a8d971f9ca3e45f58e1217d41b0835f17522dec530859d0d0208f4b2088052d4a2e222fac49b06da0a9c20585330a5a05542a4833b10125c049d045f3820a550a13ec7ef02325cfc13e86e90bea2fdc24a835f16ae25444aa869127ce0d8460085f314e117d61af8b570e462bc41b885f506c25d3c5388d9f180117d624d974c8bb35b7c2f0427d84fa1a34b9f866306be1fbc08c872b197a498414982990bea1bfc2fd974f298a1764a5e45f58e560464930970105320a4c1b682a70e121ba454f86cb092a322c6858ab30cae17d2365c3110e5613dc15386e90d96342c59b8501047e4a8a365c2a70d1a166c365962f0bce07bc35694bd8bc20fc42444a9f973a2e2424a8a9e997b1cac13e84f70fde0db415387090d1a168cb9f840b27964b2c36882390a5a4c342a4880310125ce445c972b19791b2e2cd88590d96216c40493132c962a4a54fcae114c22e9c5bd823f0cb2166c20294bc84fb126c39187ef06da1a342d1973f0cc60d7c08c872b2e025d34ba7970b24c20a0414982972b5607b413e8b8919922a7c18881d3071646ca13ec36d2ea20db4a1888b511624bfc93d964b149602ac13e575195c22e9c5bd80ab076a3ec2930c68d0d5e1acc301860524c21222ba6c68d0b46102c965853301160d84b98c24f2df300740ae526180d2037c19a83929c5f0de45e347ef82322f1c1bc87ef2e6122562ac92608fdf5cfc44a8c55160604645e3835f16d20a7c188870f0dd207cc17787ef0fca51f244ac119178e5cfc331835f16d20a7c188870f0dd21cac34696f909ee311c24a85011c5e47ec9cf88950e6e179c9ba56f982325be4ba6574f8cc61bfc3db574d978e5d2ea188c2eadf31c8c3468119178e5cfc1af8b69053e0c4438786e911664e5c42f82ef03de17949b783cd0bce17ecae3873718a6166cb7c84a7094a4882ba4c6a5024d20f641e8860ae7f0464b9f97478ec23022ba2c70f2e895cfeb9f8761054e1c3ca918cceae8b07cc430873105dd5d0e93d934528a20ce29c7d38f10c15d062a296ceae7f1d8462d549984765262b94c6612e5134d6395876d1a695ce63749738ae7b08fc345573b847a5a9620296a4ae7312542808e2f27255cde188947ca7df1ba49f7573584520822b98c76718ad5cbe0a381b8ae0b06fcb8241198ece0462ae0c07f2b811d560e9946726060b2208cc1190eaa0d84b9781192e620d7c1ab8b692e672a049588c22ae635cbc08c840b0e120d7c9e5835716d21b44540810503a614cc29686592a9615240aa8a81185e2c0c9fa823b06f6521c0559601116a3cf49e2816f04b55cbe08c836102321ba4b978a0714062afc1af8bab020a17cc9589543092632640aa9284ae5f1c24b99972f05425cc454f95238d0e055c1b9855b2a461d7ab97c11906be1ba45308b7b047a150cb9757338232198c3ac86d10e121ba420585330a5a05542a49733020a550c54f868706e64a6cb265543854208f40e9833f2a860b22b99c1190cc61d64368840b0a5a0d7c3848a610a924a743448ae0ae63041415086e903a60b243eb87e2ae5f598c4029282acc702541da86592cc55cb61b9964aacc74eac41093c5262610c4b558d6f8bce1184b31475582320d5c1b0835f1ade315c6948abf175604143aa8c992e4f150caa9c0952aa55b36343855b253935be08c83571ade4f9c6294d6f82320d7c1b08d6ead6f0414aa9c1572506554c0bb4d6f8232198c38486e927ce1d6455e8ba70da208f408282a12d6e100c31f840b07365c646648c970d0e150c04a865f1d0a3c1c6b7878f292e4e4c2538f18ad6f1c2429685492e1233229c1c49b250d4beeafc815ca0c321649c14d9f8cb217d6150964b03a6566a2f9c2a1047a1c242cd865903a621f436593ab278a1fac404946720ae096c16283390bea17cc062831506e24fc23d1d2dd01c90d06946885a85570ab418f830282330b943b087090ece367c1b3837d18b62cfc11f8157023234442ac94872d6e22c208cc157167e08fc34484c3199e5c4c83080ab2c02521c94e8899035a06bc45888b704220a2c93d87b30fba0d040d487a305560462830cccf2e26507c97d94869b3f1d84b938c5b06a62cfc5d781050e121ba4395837b1b3e13dc68884950a02156482d94872a96555c459912522f620dcb664d9f967e0dec1aa8ac306a61d9c69b8a11141e1cac24d90612e5a05246cf92870e0a5cbc35a93cf2c16333ab97c37b207a16e48128255199e39eca5c960aae5b0e4c0d2955720b941861c582970e4e0d4c15a872b060a0c0cab3811b266241249b692870e621c143069060ae4f1d843b38d370e121ba419b837302ae5cb45d782a1020a5934b93829306c95c9e40187e7058e0c341c981a52e4d) (ReplayFast.packedGroup 6 0x5d4c62a93e718ba5d7461f86630eb20d8437c8a8518ce074c32c92b1184e10240478b070e1208ecbaf948684a7094c217575386be2db433887590df25d82338d3e718ba30fc33786712ea55d863b48c66aa5b54b42fc575f916a4f1412d575d8ab630cabadc08527bd5d66042815cab6f1c9c27a53678cc2182cadb9073265e1ab49b38748ab730ffcadc5757874a0ed49aa8c5caeab0c9c390874aaea72a149588c26aea34ac4542539f853e1bdc9cf574f8bce4c4aba6c2632a095d1e092811f0e3e1a92ba2c6632e7f1be43ac57398e86136c370573784ce587ab99c14725a51e7e15e8350820f1e7c083572b814a029cb369683291e005c034810f13a95ca675a817120195bce00b8069021d5bbeb0f86b4a6d319949b456c3a63e54142ef56a18cb25a8239bc6610e6d167e389859ea89b1bcca2654af8aba52ba989c6f32625519e32c9466a8331bc4a0c558980565622b55c06b0c454ece32c946703a64ecab52c6650d5d594e2328cdcab37195c65a49439286468c80d81711d85538631f852ca8870ff4244440988fa111c225839f0812571ca7053c1881619bc365538d8aa24aca9b4c47d0d654c8e359966b2a054a5e2a2854319292e960388ba48b8319a42e04cb5876a32d27dac5fb0b851e163c292789acb01a42444cbd880a4a5a65ac46508512e96034848a970f025477e4b85854e0dac9c64abba2f6060c7da485f854e4f0241fc50319d51f9634396a48f6f11a465647378d1a5bba387c689047e220a0ebc46b16e9001600281d68dd3045c55d42d9a4fa4c320ecc76103b20b6438782a72a4632ea216d3e70eb2198c5d842d986c20d7c0ec870f054e4f9c216952305b110b6153952317090b660ec82a7153a32d4b2081d30cb2566a0ecc1d90ed232f20ecc76103b20d7c16c836d054e1ba4a6681550676200c3f387670e1e0a9c216952317151ba6374836d0e1e0a9c39b9405261a18bc0aa862d0f6e1f6e29785310da24f8216cc3372bfa0d7c33187590d9a1b443ed855d299a4e9431f841102ba0074004801101e646ac27c850f0a260f449b686af05b21aca3edc6630eb21b44374836d0e1e0a9c39b9405261a18bc0aa862d0a5e1ede2a4875f11661f9c9c984950f6d1cde40187e70e6e1ede38782a7085a1e1ea918b868e6f200c9b188948b3f1a1c2aa875e83b31c3c37481d90f0e0d742cf836d0e6d1e1e0ec86e906da1c3c15387370fca5bc424a842d17491cde458883f0e1e426c3af8687112a331a2cfc36d054e49ecb789641092a2aea0ecc1d906da1c3c153859f2de610b22cfd523171d10b637482a72e6d0b66302939883b34da4a64835d03b20e14a47870f054e10b42cf83130dd20db41539641012a510c40288031aca4d6cb9d93970f6d07661ae870f03b2532414082a7085a167c11e96c32c8107669b4873706ba53242ae839305b20b343f7870f054e10b44ff81d88e6f0cdcb85459faa462a92216d52318f50c4e344965283b30db415381d914a62a9411f8405261a2014401935b272e5d14567868d2e524c8c56541d98a860b0434886e906da1c3c153823d2c82025432f9443100a200c4048821278a4bfc9ad939710be22e493c96ab0ebe00ac10b87b7080a5cec217842d0b3e0ebc23080cd08a6076435a85970f72179c27d87db0e6e0a24189827f00761e1a3dbcb2519aa5d14330870319b21c8c3db536986da5cac3b386e9054e4da45df572b86ba1d9c5699641101222e4b89d43119b95c4631c863f0d5d05d60ba8806ae170b941bf56df80d601a419a56c38f0a5aaab29c687164958be23e86b4ab571a342f054c78c061c8c34683cb0bb952f623e8594a903166c1da96c2a8db0a0ca364a9f8e4613ca13ec0ab0ab63ee208cc6e9023209f41b38cbd29020d5c1b0835f178e29c45ab964b020a0a8440187e70592074c54f549584760a0cb555481997a0464ba352e58a8a4b92a3fc66103c31c0c0f05463847e025414183390f0a59c2a21c5432c8208f4b3188048fe71ba43f95289847e46ca65eccbd06ae4a223f7c5a30fdd4da618881052de60b1a99fd28d2c994a8eb998c528d971b2c3ac4cbd991609f41b381190dd24a8c3b08c9d167e1a2465e8ccf2e2650c40558405116a22cc9d5882b26b64e5c22f83c526d234b4a218d330b3a5d1499f8860a8871a3439185fb0bb94da63749653262634cc2f3868d298d4c8e2cd865711054a8e387827d06ce046437492a30ec22cfc6968cbd26465c4c69994870b3a22d4459935b272e5d144308ccf267f1b242f3949928c6078c56153238b421a3439185fb2596333c9b7823903de226a951c27d25121c3c3b08b3f2e26521c45a935b2ca634cc2d1868d068a4b2a65ec70f1a2232f42ac936329294a2613e811906fd30060088c00a4c3199c35751b3867240969a987569a6b1a34b944d0b8c7214ca65ec8951a21176611f8a4a84fb046413e85d90ec20d5c6044c0180b6043a2ecc27d06ae17625cec06905351fce188947e8fdb041483e45d984fa1fcc6458b9d0e1e1ba43b08baf167e0c4414f810506ee0b1c3f487e326b61fb4ba282ef1a6607bc34685fb26de300436685d8991734d499f4c018816168434692cb069640a23f9cb9d0fe525564aa94328fe71c3c13e87610ece34b45d78d3706220a7c0828b3f06ee1fcc69985a30d1a3004b88905d0292))))) (q (q (q (ReplayFast.packedGroup 6 0x179c398872f19b217741e58fc29dd320442ad870104b20d4c61b81d917ce0c7c65a8c3325ca0ed42a486d126761c0c29a870d07824c8c40293ab26260d743988aa52cda025477453239022156c3808353186e2c942a486d10a6a055498ac23f14754bf6408870121354b9638088110a921b4499d855b18f5223e2f5888ea40b152c6284fc3ad5e0c7c0ff92050a264e6435b4cf78bce1e9a62ac1ef18a932d612c87610e0220442ad8cba98d330ec0ec8bea9637096c062825690f7141c08c481184b21c0467b8b1b0ece20441a98c6c90232c6c3808cf706a632d412c887b023230dc343870918661b44366881108fa53249428b0d18a205541bd94870a021254b0088b32bbe06ac9b18c690b322254346882f179e4da41c195fe90232c6c3808cf706a632d412c887b023230dc343870918661c0c3688c2d076a4b944088c510aba14d4b8f8411161a02dc0558fc290231c04616825918661b3440852e586a61c0458d8cf7185a32d412c887b023230dc343870918661b34972855d18a2204628084952bbe31a4346854310214b9658d870119ee0d4c65a8c2d18660ed4381870d07824b941ae8a8aa5cb094404a966d1e1149b634696af0bba101e0f784069adf1a1c3448afc90671b44366883299ef09643b0837304b21c243808cf706261d7a67bccf7116249ec941870106ba294a67bc2590e1232e634482a9847e0dc43af88b124f60aa265ac2590ec20d4c12c87090e0231141ae8ab1253a1a245974c658ece341a58dc76104b12a2633d8689165521ee3b482588fa748cc0c48fd6880f0f14b1b4259880e1d9412c46fda87232d219ec36f06790a162a096472cc6229a12cc7d30dfa0d741428ccd0dfa1f4c1ae8285167a1bf412c87d306ba0a14371840718661954679855b15821a1c1a98c59047a0dc43af86c30a8a46ca142c2850cca11f436892850816111c220870306a65bbc38695c68fa730cc20386550dfa1b8c3e9835306ba310c557889910f61d5a3e9cc33080e195437187d3114e4f5a528caf706da2c2a3e9c821275630cc2038655050a1b8c3e98b1b076a513452882532cc529461ae86fd14a20dec5448c33262a101a544c3531511094e3188252963730cc20386fd0dc60d4c615865506e64b9458d47d3880e1bf444c4259916a22c412c87d294770dcc19e4259a68a30cc2038655050a1c0c37e86e30eae0d7444c866508fa102404785450cca4f149d5859b155e32e459692fd0476100c12c844105020e949d686b4913315142a38c868fa722c49a28c33080e195437e86e327ae33ca2d7c0951e0d116e1da86570a6e16ba203c6fd0e022d34203837119ed101e38086fd19ee1c0437e8b4d1a1230cc2cd86e30da61b342038d250e2612542ac9487116622dc9c987b3054e306c0ab889919bd101e38086fd080e116c5a68157299234e466f85530362527222dc6fd0e022d342038d09050a30cc657845b19bd1a2e30f86b488b7195c344859b01561014345855b0f2249b442d93610fa64c4c22d8d6f283d28de34384051106201445a945f067116be2328cbc880f1bf43808cf70e021bf463242858dfa1c04991835318de3194142885b0dfa1c04991928d06a631bc1b982a982ae0cf2142d54f0dfa4c8c3808d4d06a631bc61994510ed634e41b9864d147628dc2cd82c10dc616b42d79313075a32bca648d2519be1c4c24a859f116a22cc97f9393169a08fca0f946d0e1e0a1420382a8aa9f1bf499187011a9a0d4c6378c330ed634e41b9867b0c9a166c34b8b4d047e337ca0f8783117218cc2cf84052a9d1ef63de87faa0c70a9c831930ca6471d8c37e8b4926461bf461986550e0251443718c66accf13f4692554f995e53b6a648d24a8a3599c684532386a631aa98ac6550dc64b9267bc35318dd127e2a3849e98cf0dbc97247a78a821e9c9894c65847e2d32630d27b268a514419e4c4bac8e055cb8a4c338dfa312c3818cfb18660d741a98ac918c2317643d964698ab0a0498a4c4b8ec230ca61fc3fd2a1530ce380870319aa2d0c38186fd0e023514384835318c60dcc343855b0ebe22dc3d9815703b2304436986cd113302ac44c81a903de045418f8306984f1d9c6a14b6d99f234142f58cfe950b33dcaa749838bde17a46a2498180e201bc30e874e885310bc63484290ec2319a214c42f18d210a43b28c548ce3204c9894429885e31a4ba8842916da51146258981130619c42ac8a850b2a53b40da81b71396146430b86b6950b10bc6348c3f0a8a11f42418c272eae4914afe83ba8ce35d742148b6d065626044c194e30bce182c62e8a850ce2162c2c386ab07262c1ea29837e950b10bc6348c3f0cca199c6138a8526264e8cb234671885e31a461f85450dde19c43d3c813114a1d5a338cc3f085e31a437785ad26260e94613844b088218fc2069322885310bc6348c3f0a8a26044c186712ea63194bae9433114e20842148b070f4d10a661f846108fa30cc613975708511e9e2ca94ed036a06dc28c87a70d6d2c1e2178c69187e1514ba98c652eba50cc44f92690a9215746258713290e2c1abaec42f18d2196c32e8655184e2a1462e847d0526182c35a5753885e1d8c6344671885e31a433897518ec63192338cc3f0cca19843338c272ea23172217c35f16da10bc63386f90ce21d62217c42f0ece3192217c35f16da) (q (ReplayFast.packedGroup 6 0x4f2c9f3875912d60eec4bf86350cc60ed44c3856308ce178491b83c70851353602d805f0a4534864b785871a421624022803f1a823f242ae8977078e10a466d89729a83060c8c8845123313486022803f008243a48768d0588a23d6266dc97700b60114021801500be13ec24a85230e3a178c2f285e70bfa18d44bf95c70e021bcc9ec896a970f1804b694b3d9e6e4bc479a417999b605e459e83570ab2348a59ecd410eba156c66e94c9196e31dca668543068e0d6c551966d170d1fce08a94af0be505e666d81791a821d741a987f29377010402284f88fe753242ad87f30a922e2c65b810518ee26ec4de835506fa2a8c99580952a9659b473d47f38a921fcc59e8d05093614d40ac871f295e256c08f4b3d8fe60e842ad94c90936190c65b8c77167a2e2c6a6896c967b1bbc69047f3874209642ad8b8b0ab632dc2ad94c918ee0a7c371855b27ae229c45293ab0fce1fcca3e8b3d061a144437d949b2626334a6a6c71f1a0935062a9855b199534e61a496be82f3156466d817902b2339c2a28d3902222e84082834720ba067c0c68ff329be406269cc35319b534c62ac855b198505e61a9854929e615646488ce7174215049eb810506aa22a455b87ad012a05e40c081769a434f5c14f88a50fce1fcca3e8b3d061a1c7ca5d4d0f90c210a2682c7610be516be1da85ae99e70ed48334cdb8ab630d2666c3b50a862b02655d3e1274931ae39382b70dc1312e3b485f297e70dcca43927d26152ef61bd960096930284053866701012bde075942695a30114ae84ab38c8e18ec559477f86f20dec57b45f38be62d246354175812a05d494045f398962fcc24d8d050efe32ac94293cb2dee4f9c1b081550dc62ef46a085f315a11f5e0828e868eff312c3bf836115a11dfe66d83630efe1f5c40e4c9b843a54f262cc5372b352fce1b18bf306c6158427b8d2128e2341429d8e51092a1c4c9f38d4106be52b45de82a1020a4182625cbf306c5305e95a81a296930d8c3b28b4897e71d946a645b3828651ba12bc8b124f622cc3f388b5278a4eac32c823d05421bd40e99467261a095c1628b1b059216cc1f3821f0fe12d261ab8d4c86c70d8c35d427b8d0a09ea505d45528650d8e1b1837b16910d8e5058bf31a9a15242ae8d210e26336c343859f116249ec1b1835718d50d8e94e964d06c52fce68285451416157466d8bf318d634842a48c4b06aa2ef43898ad1182e50fa625cd051416157469087130a920d645689647182f227c934948716912fce69086870e2622fc45883732836055c6304bad86da5b3a560c10520cd282e59e8bad1a9a282c29894cd0a5e53cc3238d21094634146558541182e4d445f98c6a94172eb46a68b3d189632ac2a38ac1274a1044505835502ba03b483e835d1a0a04145de4ac1975a35346258ac11a09282e6558a0b15a12b066908cab167a2fcc635815b06aa2b045684c4b975a353459e94c92676348407d8d050a8a2fcc6358353177a04443f64c179a42305c09394ee97e715141b98c4b25522b44150835d17792eb659e965d27ce4f0468283c11a8221046554b3d8ab6336a1b1c36315a12b062a18a0b812a029478f436386c62ef23c8c17d1f711b0e3b286bb8d8634e435d93cb0d761b0c69c8a0b18b21b4437182590dfe4a145d68d2b19e60554082954306c22b0235dc6bb19362b0404a8a0b18b233cc2a187912d6e2eb23c8c6c30f211aee36186ba8f8b0fc41e946c785421bc48d946c3967a282c62c8157262a202445c880525fe4eac11f86c726222b04a2686c30f661d8cb248689052633342cf80ab117e156ca0f92b31a1e09fc38881af03de0844698828b2d5e34d43ee85e71a561f145f996608d8f282c62c81570d8e2cf2988ca0b18b251346258cf290f31c5c98846c79416316443c880911725bba0f0c4a1094618e40f046c5ac9649f42cf46bb86c234e2218c6c50d761afc36392a6885710c4314842aa8bf168c2d0861ea35b229c9d59466922b121c740479186be34e2361cb3d141631641b88689047e22dc40391ad1582592c48a8bad0d8e1b0c1af875f1a72152432e92810f2205542018530a35b282c62c91ad05420d745d651ad941631641b888071001301e38985590ebd09ee1b4885f03e646b413d4a0d845e079a505ca0d113e49a45054a0d86ae34e41aa945f1581282e5068a0b2e2a301caa7926326a15c56aa78b3d0d125c54a268a0d14161c543af854926555c7e15d824b06a15c561be8c072ddf50c466656378102027aaefcee702c2459aaa7c34706ae34e41a98bad289a33ccaa5949d8a8a041482e53118d064c42a2fd64719e551361bd8b3ca7df1bdc08282c8a7af151c32d9432a75b01fc01148bf86e622fa9b0c259006600c417141e18822102c0f04f839f06066c85553238d06577a22dc59b08b54bf65ff81d918a14b9632a87a6a4cf1a349334fd387ea0f427e1c53b0362161237ec657262614dc37e4ee982ae4c5219ec23b02ae0cf265ac40b0e02112423f95f498670704127481182ae0cfa381c66508fa1c062058440850b08ec14243cb9f0a16247e9425984b21d8438082591022156c1e5876719b90f2e97e8353196a30cc97283b50cae20442a486d104b2154c08c933b0ab6166c38187010d9a30dc4e189c506262c940ec823f17ce3ba4201863f073621d442d931327de) (ReplayFast.packedGroup 6 0xfbc6638825268254c2412c63d006e168431b85a50b1254c41e095c700be0f64a1384130d5a4eb40798d931b9236fc6e08dc3005204dc34a845101822092663c63d0daa1b6c2d086370b4a0454a9883c12b8e59141ec9341082613d42b097610d5a44fc71b8cc71b4a392472584b309924a42663d13f006e0304228846f1062212c6638da71cae00a409586951049331e08a8131099238ac2848545198d38de89f8da31c82391c72184b30e5e5142669c7a12c8a334a66bc5a10b4a571a669c7a106c70d8ca9848258b42168c6698cd70bda20921b1c3fb1be637b46f586d50c7a18dc367952f06c538d63d080ed1c4138ae72d8dc50e5e13241804e21aa6201c408643638e8e1ab4397869506c5379e36a86db1ba3010402284f49b7b00fca1d4da187fa147a6c2c0d703711e863d08da11b0a379c32195e69b0b1e846d095671b7a1e846d0817b030637446b38d849c2b051cb0e4d2f8b42168c69747c7ad764b020fac12f05d607d418d87c70ff5382631b950e9bf3190c36d852c9acf00fcbb547c58b4616943e247a19c761e84bbd8d6701ae190c36d86371c725e0422087f58b1614b23d0d77b1ace035c6fc94ef1c2a38d471081350daa1b741c28e2b27a606e49988141029e38241818dbd1c6e09cc1738e6301ce2bbc57887f509fa1e82bbdc1711c71557e9e99330a9df53bc6b3816b071e379aa77c38f2e6e557a6fcce351c4216842d382c1058637e413581eaa75b169c2d2802f27594f862d085a729dd38d671a8e3ba7c2379a71ace3501be0e1c7158bf70b161d7471d53e182da38e271ac0292efa382401d977f07163854108838d1bce04cc71a82751b0a52e4bbd838d27c15dee1c58e152efa3824014803b2efe08441c68de7026638d413a93f51b0938d671a869b2ef64fc2bc0c16702e23744a618d66aeff38d406680c1018e38546c296011acd5dee1ec977aaefb089c998577b8b42168c71a83e91c0238dc3a2959883ab0c643de81d480fb01f405c80b0ac0301f404f41f584260bac0fa54bb817a03246c04d458c7a18dcb0094bb0d5d34ae69585f30ed234a2695c7670ed634aa613d23b184e3512bbcc22925e15dde2f585e90be55db6bb6817b02fa35da6dcc2ed1b715dd636a86cf0e921d2c0a585e0aee7190c36d97718b0e14b29b9c6d50b42168c36793730e915dbe2d185a7044a081aa93d5271bc55db66d9818f1af55dae01885a70b4a02140768022aed30a9cbb3c23d23655d969468952aec708a41034db79b6e37242e58dbeaa4f549c6ef57618b42169436793cb078138ce7198de8a95352a41f683eb1c9152a6a548e569c67377c2e58df29bf738cc2d58dfa9bfb37f425a8d98aebf359c6b684b51aa55d7616b81489b5f12d46d755db9bba37ca972c6f325c94e2611a86d50b42168c36791af2712576ababc7d104b50d06a3383412c955d4ead392c0aea31004b7753b9a7725c560b581611b295bde11a92f0addf08cca2f54558b42169ca2a56d38c7a18dc1c586b29b6301b423d80a09af336c46bc81831b954ee69dc8d96ad9f1004a2f56b7844a4cc2b57c06d00d6517ab4bc37d0725598670d8dff04aa35c2b00c5a30b4e5802b24c2290409580614b8204abb718f431b86b2aa6b1b54367874aa9df53bca9a55d1843a0324145559b88760ef26facdf50b563822a9fc6d50dba0a5c998838306054dd631e863726e952de2d185a72a2e52da6eed53f1bb9553e0798866aa7b162429654ef86ba2832a5dc229266152b62d085a3293701b4035861c9fa7168c2d28fd2a8e316842d3826328ab08ac0f342c585421bd411e81d320ae4f1c162544d9bfe16ac71c54278c86168431b85a507ee506e22383c0a7c3379c6b381611ba14dce3a584010521474610e91d0a657100430e531fab464c461fe848ea5e30ffca2f4773a5e2160c2c092528edf1dbc2f987711306352a3b7c76f0ee65a5a978d19f0afe4662954c63b0c821aba94ad0450eba40f291dc7610ec617ca632cc651a11322e64592378d761dac2f94c8b8ed2322a830c76902321d8467a4fbf87fa4e642934e5187fa4dca66dd14d22c209547604cab82321aea53dd05d245e12d49104987804208041e849778e86135a4b9c55b14f5178630a861700e9158e4b98e5112f617842b18cab0d9a1b444dd45639a9a25cc728897b00b2017c28894db0df225dc4b785632e2e122a4b9ce5112f6263c4b985110ec2262a4bfd2571fae1144928497392ee25fc01f80450bc225bc4c789731f7e336c21483c724a23f24229924892ff25fc728897b08fa261c3b1898e9f7f15144b9497f931e25fc3b1898692ff25ac728897b0bc20114021801500be25bc3b0898b0a2242cc4b983bb12ee10a49aa8555078e25fc1da923a9ca315842f08059001e017c4b7854f0eca263c1b088cf25824f044b5848908ca4a52690c49b267517864b785e100b6017c2938d210bc225ec3b2898f002601743b589870c160d841af81e5263d3486728898f00be01642f08d210912016ca6d85269a4334844c78e518bc21d944bd4d2192fe17844bd8549002a00fc020805f09f634844c586f9279625cc1df896b0a6e1194acd83b51f7e2084872818310ab21542c24d218bc2016c02f95da8bc3161c690896f0aba25dc02d805f0a4625cc2b18545131d158e4b980450086005402e805f0df2))) (q (ReplayFast.packedGroup 6 0xd8c1d285ab1bea37dc1758db48f7f0ff42f680c5017607e405c8363074a16842d18d7b1bc200fc6ed82912d6e377c71987bf26e200ccaed8a128f7f37cc6d986d50b461b3c6f194b70e920bac3988c148d6317b406280c703f20d8c1d286430c6e168c35887bf101a16343e285871b6637846f48def1be20a44b5b84cd084a38cc2248c8e901b031406381f91bd6385c2c48e4d0eba0e2471647bf86c60e943218637101a11143df480d8daa1b6c2c38ddb09f11efe287851106c618f42d086370d9e385cb7787590d5a309c72746b18bda031c1b183a50daa18f432186db0b4218dc2d185a50d9e1ac427a8ddb07a23f4c2228e4f0eb24e6c65f46b18bda03140fc83630d6220346608cc3102a36cc2c58dbf0f7e3712661c3630b4637b470c858b05225adc6df8e53294e10946474cc186c60e94423c6430c6e112240ac561018a07e4025804f06c616842d188511bc237a414896b7072e132471983c9191e344c40a83b5108e1422428c6430db61fd2406c6b10bda031c1b183a50c8618dc2228dc11c7e39242648e4906c6392c3dfc425095e31f2358c5a30b4a0f5a2f6c1f91ab217b46b487bf101a35ac06086b11a9d20362c6880c8d6335542f68d690f7e1ac41b183a50c7a190c2d086370b4616943678ddb088a35ac0668d6110a20fcc1e987590a225bbc6ba8cbf8d5a309e71e8c2690a30d8c1d28d731aaa1b5436d85a30b4a35b427984c72b8a35d40c98d571ace5d7c67246b183f2356405c858b1ad603046a793e30d62355a406c7c50f930fc4a9b47bf8bda35a40fc8d590b4616949a083d08d6302e40c780b51a9d17b66aa85ed0d621efc0ce8d4e8f7f07e4a7b8d588d63064c6ab45ed8bda0d8c1cb8d5503f2356402583a51ae61ac46b580cd1ac25adc6ae87c90f7e15842c48d712ebe35b420e84c9076d1f266a98d5506c60e9436e86cf029a053ca388d63296e5d7c6ad82e3058655923dfc1f91ab202e40dc46b19ae607e46ac80b90b16586c1e286d50db613d42af45ed9aaa07e46ac81470bda130c26684c91ae635b42c486b11a9e03046d08d6a8d63190c36d8d670a6517b61b183971aaa0e9432186370bda11146b580c11a9e359c6ab86b1032635ca358c0cd1ac25adc6ae81f91ab2355402583631ae2203420e8d6d0b120e446b194b70af20bac5eb45ed83f2356405c87bf1a9e02fc6b086b1052235d46a78031078a0d8c36a86db0b42168c2a4845709f232fc4da8cc10b5617a42f585ed1986331418697748f7f07e46ac8d551ace355c0c986b19c2a35ca0fcc0c303f202f46a793cf2ac107e635885a71b4a168ca8b80bd00fa07e46c58ddb1b0e0d8c6d282911b22169c2d094a31afa16ac36a85a30d9e35fc2e587bf0e8e34f23dfc2910e5e36422fbc7351a7907e605e807d1bb6361c1b18da5052236442d385a1294635f42d5802f0172168c1fe81f91aee38746bf85cb142a4dc4a5b8d8305d6302a0fcc3fd06c602f403e8ddb1b0e0e5c6d282911b22169c2d094a31afa16ac017804f0172168c020814526e201d46c182251afe172c66881f92b2620646c78555079107e60de804f009a1f243df885103f255ec18885f69c3b010cbb79371296d37ee1b183a51bf6172c6fa4ddb8b4616943da429187fe0a426d2d4bb2972558a6cac16d02c6366ca898dcc8f430f849a643638f4259141b14cd79ad605ac6d242158b42169c70e94a304290d8e3d08e3506c527d6a9a945e8bdb356c16d8d6286c71e842d085a50c6e0d8c321941a86c70d8c3d08e3b0bda1ac606580c91c8a580470b45ed8f421ac4a98806d00be16841f78cd71c760d8c01a95150bda27d468ccdd702be36aa4fac16302da36522f6cdd32ae61b6ca54952b0daa16842d18e372bea13d4a9d83611bb63394a7785451a32347c4fa85ed0bd621326edcdd32aba05b4a134dd39ca605b46d34ce58daa1b3c672874719d11ac6acd82f90d6120962d085a30be217bc50a46b1ab36044c16b8cd70f4238ec31e8637104a3884358482586c61e8471d8cd7104a058ca7748258daa335c367874d0f4238ec6ed8dd3104a17cc34c8dcd1c43027c00b8e20ab37581c3d04cd799ae1e823aac6f50ea9558e06480c31ac1556e264878ca84f509c721555182723892722c0cb2aa1387e67785eb19d9375608c8b929b9f395cab18e469b7338146dc8e1e904b37546ed87351b9d0c06180955b0bde17ac68a4363904a1e847228e3506c5543e34b950ea5bf08d496f550f8e6217ca722c7a12b3659142d085a51c8a571ca874e4581a255c4722577d8d2a547a722c6370c863912a77c6370c7a1ab489f8e4b1cb653bc729577b870a52cabb5c763181134be69786baaec313ccb5dc1410371566e71a87a0aa1f364431b863d0d5a44fc6c58d8929df1a54a28c72f0be550ee72784511c8d38562c58e14852316842d186ab052139162238e44a84f394c2648dc4897f125425f53ad8d6618621b1d64506c54cc66e58d5902d237ba715c6db0daa13d47218e2b1ca520964128b5ca5230e3c70b4e638c7a168431b85a30c325bbc3594e458b4216941e04e3b8b4216941fb959a904b20946fc4dbf9c8a38ec26284c71b7d38ee72084cd1b8538e60a0946e9c6f010407993ac904b1e844128e3587ee54c26c9cd971bde05c46ac4cd38b0e331e06f961a904b38d43d085a119a6) (q (ReplayFast.packedGroup 6 0x199401a93551346362c49381d3006200cc6c18545205d01563a9803500aa1ac43b08d171276040c38189aa820724642a0865b0206289c2ce81cd1436198411c88eb047651dc45387e5137d08e648c802f00660a4c4468271131208e41b886c6839b040c017803300ca019c2d48d7f0c3e23ac33382932575040e32d86ef0d1a01ec50d8d7f11d6199c1498cf70d5d01ee3308da080ab1d844b040258b86227c94688a50fce229c9e293ab122e1a24151895d11821bbc012800b00ca1ac449b85d1130a0d54473865d047623342cd81d328ce49d482b888304b62c6c10f83b3075a01ec91d872b104e08142e485f910de21cc02a8103059207341528776919b0a8c4ae86b1126e23346bb923a919b170c44f928d122e0a8c4ae85d1130a0d544738d7f142e48ec0058033006a019441382050df617f42e245d186e249da2e1c6ef0b861504a1745c3a4760a8c4ae9033126e35dc4d3859b0caa170cb2388e68b87245c344802f006a0d543398985047e0dc493b88051106100c22442a3854648ec15189170d120ddc38a85c3113e49a4946875f02f20a9c40045c385461bbc2a296470eae239c32a8c0f142d0a8e3b087650ba20ddc3778753006a0a8c2e182a7047e233468b87031356150432d91b2919b08fc37787530166192c40091b3101215044558d9a8b87019400582e525ee1d4c0178035131225e49aa90b301661c0c4be84290cce25a41da81f3119a025476a42a38ec21d942e88753005e00cc01a888d06a60a8c68b893b11d61c0c4d58541287e229c9ad85c31b02286a2e1c033006a19842e18da10bce218451342a38eca019400582e525ee1d4c0318009006a4d540598665023e0a8c46f8a1313f6268c49994af0a820a7c4f49675287d0a8e3a980b30cca1d9438a86ef0b3623646c5899d124e52bc14f81d313320a8c4a548d98ec21d942e886890e2a15041da88d92752283c46d48d9876a1504032800b05ca4bdc3778035295e243414f8a0f11b2239424a81f3266e520426490bc921b1bbc47dc285118917463778753006a2464486935501661c0c488864b0cce23fc1da88c30a82283c6b188f30ba223ea6d0c033006a3ed26cdc7530166591c6c5c6650cce2342509c03526aa42cc5094d87853e344a6c1c105124d36061da8a0e9aff0ed42a08a0e9afb05748144d7b8df617126bbca17134e1bec6b34d7584b235b619587489ad3519c98989269acf00cc01a866b0b8d303e0198035181d358e1b69768941f50fc9d19274940b283c3b187651409283e507876b146135860f790b29abb00d451093551461239647390b311c9356e38a90629aab19bc0178035081611222d7c02f006a353c46285af1265353e01880351a9e2b061da8ac09a9f00c401788df012a04147424d3d876a074c8e04d2f80724fa268bcd170ec21da45074d178d761d9451c4d138b364e52672d0171d7e05948824cd1832e063c8574cc39f0e064c7a24cc1a1fa520c8514cbf8a9a5362613d0192dae441a60ad1892d8a4062607c6fb1f15302e34b903e93eb0ed404a8edc8ea31d448d2487b8272413240cc97d0b82263240ac65d2ecd203637993d88f7f0f4427c474d85421bdc2a0865b0e991dbe3938259055a5afa3a6d02506751cd63b089de8b831bfc2e046b1855a0c7c9b045f78a2251622f6c5590ab626d2069c0d32e4110ce06a848a85b708a41fa85db0c39013ea4b82592b49012e3b78d2e8003012c6e2800103f236cc026c6370d9e0b6a000c1f9009636cc00088511b820304a5c8d768097190c36d804b009e1fd402642db8eb20692026c001009e0134b1680b9258218f4935404d809602e4b0d804f009a012c000826b0f921f1436786d50c861b74af3955f26824f4c18389f5070a1d2c16d43899c3602fc6c6404f80960e3c02742db902a21ec39a8db8809f000405c9571009d01f600b92c106ba555a027d56b1b02030470b404d871a012e0fc8001009a012c05c8017009e378405f80b11af5013e00b809e809707e46e5800100965db2026c1f9000201346bd80bf2e6e3782026c1f9009a589c6f5404d800207e4060807d1af5012e01785a70b4a36f2000c5ed0d62000406281f91bc202e4b9780c50176360405c8d9b02ca4f8c6e6400198161efc3e487c50bda02ec0fc80b906c60e942d085a305220e2400082e52ede0e446d98d7b1bda37cc7198de90992344c6ee93e305b64ee2000d6b70712302c14887bf0f921f140fc804b009e01341b185f7072237b46ef8e331bd20e5c26483c90866206400095848bef0e240fc83911b650e2660587bf0d6207e41c494b72ede1b5414886cf0e9a1f243e294711c5216842d18c0f182a2ff46fd8dce871352dcbb786d505221b3c3a687c90f8a549c61385f728aa38a435d880d05d60ba41c48e06901b0d842d085a31b920a4c3b745f78daa1b3c3a685a10b4632fc6e18dc91b6e20342fb4cbf8daa1b3c3a6873510f5309ea5b976f071236e239ac363074a16841758e0b1c2237d426487351a2d1f2636a86db0f9213d243dce2505d6383240ac3630d9e1b543a685a10b46309c6fe887b294e205472b4c278dba1b3c17185a10b462fb45f78b531bf6549243dc363096a21ecaae8bfc981717b406280c71c2e07e41c78dea8f7f17b406387bf03f237ac0629290902b16ac60547bf8d6202e4b0d87be901b) (ReplayFast.packedGroup 6 0x10402f89a107761e9c50885410ef20ed44fe93551412119c7e7818321d91e9e00a805f0776268402d805900ba1e9a40cce97084643923c7ccab00b6016400a805d00be1e3ca6d89a107761e9e9f39381076a150c3bc478f80b60164022803f008228442a281b91f0a350485647858ec628223bcc045007e48f47e0845124711cd62ad805b00b21cd40dc869c8e6b156c39a803f00823d6c0228fcb00b6017c4e78cab0eee279c28f84c924991dde0228041093657ea39ac0450082060c363d0eb08a243ba358c189030a3d6a34ec045007e466c7c38451232518ce2be8579233517e6003824b2709170e0a5956d0b861c7c28f45c382965674ab642e384b20b8a276c4e127fd0bd60a1958105ea047c09284ed0d4917062e08f1107be3c2a2e0c3dd07d23c322d7c6051d8d133e00392ae8983001cadc44bb826a12b61618316889b085c13995d88873009c05d8778885f173443584588837001c36b874720d208d4267441981ca515c1824417a4463edc2289228882b417c799819d1fd1013e0a5804e875b09dc13a91d6854b3e847cd82731f6d0a8e432928d0fa20cfc0b2825a850b04c40979212813719cc124809b04e109ee2358467185d0736782968323cd040e37c85e70bd21d1c38e842e8167130435e84ba80f7001c03a937104661d22033c6610c1658a2032d2291dfa107c91040638c061ab2030ce8b0306397a02bc6f1251100d61419654806706240cd909e80630b0c8a0402fac96074cbb24025847e09ea005c6f5289d002633186b2800f0024003800b135e278c012840513850096004800700ae28c4018800b135e2474344802f006600d432b806111de2234012835d131a4a8449f40618012001c00589af006a0ed432b8057146200c448e86890476220c3c78805102649d449f86b106a62594b20898c806b0024003800b135e247401a88ef0476197c0314035800e0024019803500ae28c45108661087224fc6ae891d005e2234012898d24ee202445c806080c7002402b800714623574018891d0d12220c45a80618012001c51c8709123a4e9ca4340318b361674510807b1455002e004800700ae28c401a866501661c0c68b400780ae001c00583611aaa2342005c0070b820d7c1b088d50a8616ba003c5c10206001c6aa89a2800f040c0038d551329001e0328103000e35544d34007800e35544c8400786be1bcc3448063000e1fa46aa81cc800f0d7c32c859b04764eac4418d55000e018405880310066019c6c18927091235a40e9902b089a002a031c35f0cc619642cd823b0d12018c018803300ce0a149d5888308065cfc9b589ab1b06249c6b481d30e5e4e94291902c850b1fa41af86f326d607366c1892706ae074c16482a112d1040e032823b0b8200c4017809502060dc40e689d106be24ccb258105100a35443f289b8839b08e41af81cc8473074c3c2964a839b0254018802f006a24b449b86f30a860ed4b318e7d1dea20141c2928102be3ae2081c00906be040c0e6835712450736958835712e1040e1ab881880cb0d7c4798361118624142e089112562355447f405780121d9c02b891d123217041b0835f29b6244446188f3120a4ac447f40578d22015c081806100ca0a6c0128031005e0e0c1c78928820700240178033020626bc0e688ef0ce62acc13841cd80121a4450287671472040c4d7825105060024477823b039a24fc12c86b106a651146b38965131a27dc51087150b36278c379849520c5073600480610062001c05889c313c602ac0828f2e82070024081893f0ece28e40188035039a23bc607802514420d544c69277100a4eac4f18105076a302c98941cd801224fc3288767147219ec0178033006a0a0ca4a80950fa23b246af8edd297e22140e984150d3a28842f38d7a820700243b38a390d620d4c2568965131a0a741bb835d28c623ba02bc10306be015a081c69100c201941b0829a80af1d9c02b83610b821d9c47588c529b6235446885431a9d015e14185c1006200cc02b8a1b1276074c810810513bd015e2e0802f006a536c02b810303a624b44fa8926820700c4017893313a2268c08280951ced015e018802f00663b2481080951b062652012c00906e20d544c6400d8846479a004c7630011002e0188033006a3cac2d58f348013002c4ec80250cb6104c00587530ec2003400489df13a240cc05983530dda2534333897111aa151c6b1400d8ec2009432d800b0ea600d4482892d13be1a249aa80b313a2199c2cd88d50476074c02b9275020650fc45393c5001a220a081c417084a5d5c31940578cb6216c432881310ea1f44452825b083650fa006c41904b5002602b8009000e0034a3f40558d1a2e1a012c00b0e6a002c3a989d9016619944ca400b8546009402a800b0ea602cc3338665006a4d54377903311ee25644a382851191002e3b28025054601543a980b30cce00d49aa806300c2002c0328067020615041528721064e073446f891112664e04a1f889f251a17444be82b5104e0eb410285112c19073602a803526aa1d4c059866702060a943778239039a0ed419387210a821d4c05986670c961bbc6bf88c30eae1e9c452889f0bce20dc94693b10e9e1b4c27d851117c60eb42e88974875b018c004837d2db50a964ac88c91afe248211cd3a91afe236a0e6c8fb11e5040e02a87530166)))) (q (q (ReplayFast.packedGroup 6 0x53449d8874b158a179c27d8511156a12544f18aa0848300141b38240892f2b1c24b88b124f600141b38763159659341af8a62892f19ec00283670ece2b246038ab50a2212643b38ac90cf64ab43b18a7328b22b2a002c0050e9a2a0c24b872106e6238437c93cb06be2a54531964d251a5d14563876b157a17dc55a8aab092a150c41a48e18e9a125c00283650cda0b86ab382e0892f2b2424b8ac90e121d34541835f14c60a8446ed52315411d3600288e30e9a2b241ab8acb0eca1d8c55e8ac7104e0c9c1878393044a0a6449b824312751d361ab84978ec22b2a170c2e125ba31a2002ca73000a2b240ec876115060d5c565400594e6125c563867b0ec62b2c1bc80050933156c5504005a9b62a545558357150629cc38a875f11ba23842a1835f1c62298c37b81050009125e53988e32e8a2b2c3b28abd061e0de424b430f836e06d418785e10a32163435b449794e6238c24b8393052e0a6452689370486165cb06874f0a922b142f39038892f5d145658aab0656298c0a4949c861f06dc0da89610bc2120ca754243890a120c26792bf0e9d090655582a72e8a2b2c38a88e30dde09042a48545175a4a9c55a8493288a53244ae8a63152a14d40aa874c84831c5412088b114562932120c6ef054e1c5493d97432de250142a0849302aa4a1454a4005853e1c5445988b10fce4e4c93d82c70592125c24c930d061e0904121800499ef02dc05a801900d64bda635c25906421d22634c2ad06420b8a633c5e928cd319674981831ccd089e97b822704521d22607c095020a150c7424c0b80e24eda11ac22f046a0b8a5f1d6cb14510e761fd839d077d2e1e1b6837715b110ee21d83ba95a30204aeb4ab38a7632aa528c5a10df61b8251cd27b1dd128c60a595ba94570dc4a424a27a73e22c2510c71d0bfa1bec3a44a118cc6284250dc7651a11285e5078d0294270d5c1af8b6e94231c74300901f07164eea507c6811f1920d641a87e30dee04144618fdb0979281609e958693fb1a34331864893f707fc302970693ef249c35949f5aaae523c74149ed80fe05724f4cba50b21278e34083c70aaa228a4efc559022e4ce44e149d9878e155c7e549d18a222742482c3771209274638f96bc93971a044e1c559255924fe1998331127e26142cc49bf8aba164a4dcc357085126be0ab888c8f8350e493a425ba78e096a226c02b00761f0422649aba492107c7874007800e39424d3c0072711268e0038fbe8bc3001c2f0499d800e2b424ccc00726cd1ade00386b68573001c15c4995800e597a4c8c0072e45263600396d49313001cb3f4985800e4ae24bec0072cb125e6003939892eb001c9bf4971800e578a4b6c0072bc125a600394f092cb001c9554961800e53a24aec00729c925660039514929b001ca6e494b800e538a4a3c007235524fe00393cc915b001c456428d800e0a3249dc00713d924de00389ca9267001c9c5489d800e2272194c007065124b60039262924f001c9b64923800e4cb230dc0070c35248600392c68047001c0114075800e01d248ec1312ab5003648e800d23da107c8f4400d884a003248ecee11dbe107476e4919883e3a7248bc6d90e9524160f98904922329441bb83711799243637691cc920b21e4994859e91ff1b6c36b86d12e9123ee00383fd26c923de38f973891430dd445048f38cba358a11cc23d0471015e150805683eb084c0fa48efa4763192129c62b04a523ae08c8c6891cf1bbc63347558cb21d522fcc08b0bf123961c5953e91bf1184bbe48db8b4e31aa45fc687117d230e37b88c291b309644b6470584b21c1203cc25900f12356379966291a31bcca4048cd842e5622464d5f925a110263328408918b1bd49d9427d86f609f2461c2a128f9230637b947c911b1bd4aa14885805a50b2441ce3d06c521d62a2940e90e7001c2008233271521be16f974c90d751a4b6347a7800e4c9c5ae45258ec628421dec17d1eb10abe3b386ba83c7078c15787650ed20ef451e8a1f06be14941b089e1127a26b495888ec877b078c3b2876b0aa60abc022801500be1e9c4e28a350d0e01545168711077a247c0559487116a20ac7a389b1081652821dec1e30eca1dac3d38a35055e288c4e2801500be19941de89b108ca1e3c4f247a78022003cb9f863906ae35f23c7c537076a48f23c2c189033642a23bccec123321cd620f91888a4b005402f840b059f19bca5042af83c61d942d081e3007e149412c835f138a153c16782af0e6a26c42328405123e0dec0558fd1105a157c38396be8e6b0164007866b2dc20d6496042cf83c614941af89c50a9e1a1c2d08045002a263c1b982cf12ce0764a1882a7147a22d4458929324f628b42ce873509361de40aa928513624c84b9d88f08ef34c2c48f4735938a0114020855f13f2045c1e390ea859f271402180410ede0ab418f82cf060e1c8451e452583c614949f38a3d0e6a1dac51a47358026017430580670d6a098c0f245258ed2078a167c72b00b6011401f805f0abe27e429285032499078e4db87350abe273c24d8735008a004c00a804100ba017c655871f09ea1e3c3bc928529b628443c29531077e1bec26b87631412182c03381e303ca0b3c3a441e39956182c02d82f90022003c01f81e302ba243c498834d020a582a3c2ccab29b6284420584410cca1e123bcc015007e) (q (ReplayFast.packedGroup 6 0x5dc29b827b0ac2536c19c871f06be0d5cba283610df21684334932f25ce126cb5f8a3f28b2236c27d968529fe006c20783a510d6029429a84870a92214c5c584651071214e2358839812a10ac7548e811042057c42a481182ee09ec1af97450ed62ec22c2c35f06c207b49998331277509ee0bb853b04f60a8419c823d020a12a213dc10502ee14ec13d833906ae5d142c2817729b62b222c2d2b10ed6317a13dc1770ac2536c38f835f06ae5d141b086f90b4219a499792e709365afc51f945911b613ec2b1968529fe006c38683a5132202cc2a484e118ea121c41b8fef2002214c0bd858482ef536c19c871f06be0d5cba283610df205dc33e8c2316d2315c9518095020a1684334932f25ce126cb5f8a3f11b65a1400d80a504f6245233ec71f0df219e20bbc71f0df205dc33cc5110e960e344df45f5a51a20420bbc35f02ee536c5bd8543067220e4329823d2e8a17d45d3859b076a2dec5c4971d0cfa32f22fac49b06be05dc498883929b60ce438f835706c21be4334932f0bea29445d48a3f0cf2236cb4287110036103c386861b0a924a720bbc10529b60ce437c81770a861d649f38c970c7222340aa902882ef04141508339047a536c0ab8811100e1eb40bb809506e619fa41cd4db06720d7cba28bab19320414b9347e9853e2f1a362c3c5252517de021822900e90cf65b1833d15b912a60d881572aaa204219cc6f9279620e43f484a9020a17dc1b093e7000a1c7c1af97450df249fc3628543076a0d8c9738a5b157e29c41b69055070640fc34b869b0671296e3f4871f27ce1be493f84a90d8a150c0828361000a0ed41af836325ce20e42fb974514b629d41b6835f0df20ed41b192e720aa0e041c293bb2022179c2c1833894b70ed4235848720c920e63f4835706c22a04ba2876b150d1fa62fb836127ce0014254871f06ae1be49e593b50a2249fc2f3874b061a0e04bae87e914d629e414f9313260623023f4c1050b361bdc15088c30fd21f8c9d5931314da0da438a905b20aa129e25388588bef12a437c836127ce00142fb93b10bce296c41c93ab26262b2a52dc4a9020a1be41b093e7000a17dca2c84fb14b62b2e9e586c494b7150c1da80b28d8b1b1433f4a3f91c25a141dd8aca89531c7c1af835706c21be452b8a3f14c24f2c2fb93b50a22296452a85e70e960a9c1c0975d06da1c549f3800524fe166c37983b52626415490f84a910b528fe1af836106ae295c51f8a5b1af715446bbc1b1293d35a638e93ba9acf1dac5cb487f8542518a25fc49510fe12fa6b1d2b118812606973814902261c744c04c5983da4ccc198874e8387070c0f5402f854200ba3e0cc59076a1f026afc3610cfe29626aec0ab105935562c1858124a935465b7836d16b5353e9518c3a9a8f29bc1b68a7c86d30da45364d4186da2f62162c33706da0b125e4cb0506ee2f225c3cb87169d345e0368073053531de08188c4979729cc3b58b0906ee2f2a63ac27b28d6315a13dc27b184611a460e4bc5978a1a6c34b9134978b445c34a911c95eb0dbc1b58af495df0db45774af58ed62bd25e1c69723dd2b5e3b58c3a858b2f145f68a6f058a2d4a563c37906f62b5a562ca4306ee29aa539ce2f06e20db457849b986f22ba24a9c23d0547074c4a9946705461d52362cac506c20dbc522436986d2291233fc6c5116229cc36288b527561be433f829f158a0d5c5e189b927612b161b08ac48cff0d8456286c5116a4eac37c867f27620d5c4dcc5e728ce4f9c612467f98ee26e41ab86c5116a2b1c97f8bc30cfe31d2563d745158d31de63b85f58e3a1be43348a210bfa0c9c2fa4c7798ee0d5c6124c778e3a1b1493486f915790bbe38a82ee98eb0d5c57d4bad8bd20d02565c1c30b8d2af632c93f68d8b1b1463a8abd2e8a32641ab8c23047a592c58a880505064bfca0f46c58d8a5d143b58c768d8b2af4ba28ac90df21b14343854f0ed61d7c5078c910e2a351c5ee87ef276250442f3834119412b26ba2876b158f0d5c6144abd86c22a4c55e8ac586ae29e255ec2a106c22a341b08a451002201c3d9815703624e3255ac54f146d2aae10b93ae9543154c5078a7311612a56402970c9507055c0b94a498dfa2922539d27b2c99298e10c87f0949b154ca8c4a41a2ce4514161900e86731bd4150865726260ed442d94b1251a18c419c4101820242d24f1c09514b925764ae85810b06489a4aed17b0afe45e2471c3df1099238600f8021057d237609a813d20f1208e84b81831ee51d368bf90df02f644a22e8c6810e224c4c1da809510b6218c93488230ebe15b4215459797860a7c5b0449996ca0a7c5e244978bce1d52203c37106da2902120c72108310016002824115060d1c24b8abd04822a0c00288e309322b2c3b18761158e2b241be8a4d14e61c542cb8ab51542241456290b3080e01522cbc49b0aba257429a449984820d5c54144978eca2b2c3b48ac92e8a1262120c241157a125c24cc76b158d125e1208abd092e1da4564449784822af42a9876515960d7c5088a63158a0a84388815717e62932120c49704822b2c555800506ce0d7c53182a12c9a200c3f3974511862b2439688dc8483238c24b876115920c3c0028367048229cc1938a4d0d12126412c8a630ba2202445c8c07156a52bc288855d02361d3c2cb861712f112665558721064e) (ReplayFast.packedGroup 6 0x12541b692a50df21c7451093bb0bce00bc002859b10b24f2c42d9313152d00be1b684950df25904017928d106a150c9e58ca088571be4556964110124a3445c842b19fe1c745108abd19f110ae4e58ce686d3590455b42c5892a1c6ca1442539ffe43f40b58ea6844f0ed442d87cb103a4c4c21582530d3259c2081c2270df21d64198835f06c24f9c0f6866f2eba0c9c1ab82c5020629ac24c83691a820cf4429449996c2309453c833d820a074c8174103858a089c9f386f90eb219bc081958f0dae124c1af83610c965d741c6832702ee0d5c19e85e9094e12646a345e98bd22f2219ec2c5044e4f9c37c87590cde040cac786d70926192cbae838d064e0db41b8833d15e617a61da918920ce1d740af92450a5244b219ec36d02ee0d7c1ab83610df2129c6a38be916a6166c38986f5054221649fb42c5844e040c36b84930df21d6432593e7064e0c340bb835f06ae5d141b0833d0a86129c6a3849906da0b145a9433daeba1be43ac866f06c20cf4113810306620d7c9f381ed064e0d5c535837316c2309453c810503a61d742949030867b089c37c87590cde4f9c1938357067a129c2a183731849129e1ab937d18790cf611381030dae124c37c875906be0d84325832702ee0d5c19e85431a8e0dcc24cc59b09322d9461c93f70dea1c4c42c433d87160e34bae89d5064e1be43ac866f044e0cf41af8361061a0d5c2f48b610b2e129c53c45e986e6089a19ec3572e8a0cf42a18bdd06da30a219ec3572e8a2fc41b68c40844f0cc41af836127ce07b4bae86f90eb219bc081958f08e61b5c1c08635071a0c9c0bb83572e8a1cac494966d014a58b4b958019044e1f6c2a481c70bd21c642a1853d067a2a243a285df1072204434d875f13b6595c5cb825718811c661b0974506ae0d7c9f386f90eb219bc0bb832707020e2c1c6975d066207b431a810309261b5cac789292e5659b40e385e9014a0064113962d061a20842cc87450bbe20e4462869b190a51945ee8b19194a1c64b4645e9800a17a458b8283194117a62a18c3d16522e5443f8cf8838f45f482e815f224d040e1b086f90eb219bc1ab835f064e18dc081873d0dc209ec052975d0e8a0e041c681c712520d8437c87590cde0d5c1af83270c6e040c39e86e104f602942f4427b803209ea0e3c6350bbe071c11345e98df21d64081866f27ce0c9c186835f06ae5d141b085e906c20d5c19386f90eb2101c3a2866f27ce5ba4bae838b061a0d7cba288e114b6150c6078a7a94b74f9c193830d06be0d5cba2836115ad23865c38c0f1595101e2038ac48f8702547688ecf083a3b3233fc1c7040d040e1c086f90eb219bc31c975d071a0d8408189290cd359b42994103ae8a05dc1988327071a1be43ac93e7020618dc39d86e106ae0d7c470867f14e619a430e83ff14e119a61ab835f02ee0c9c37c87590c6a040c39d86370dc2238430386688cff18d42cc83ff235e19a61e787c282071be43ac866f27ce0c9c186835f06ae5d141b087470e3a296c334867f020617a62f488c596c210a46148597184a2b2453c45e9864e0c341b6836917b62f745a88bd90bd20a844624a6b86ae29aa081c67f0df21d1c38e93e72eba0e341c58327061a0d7c1ab974506c2040c56bcad716ca0db45a94ad79a8e0b14565c429093230f46208ac98bd22312162c2c506da0a845f88bed094f1a5c46241038df21d1c38393e70a86040c53d86f7020a0a84461906720ee36a425387e294f729ec1da836d16b129ee8f492470d2e3542081c5430df21d6433793e714f635445b48a5716d6166404a81032c5a3c8253dc5431a9e04142cc90672c5a0ed460780048cff1be41c087590cde5d741c6835f06ae5d141b0867f14f624a419ed62d0b320cf461d4a7b8a8629ea33fc6f90eb219bcbae838d07020d8433f85992c5a24a233fc35f0cfe2dea334c38d07022b24334853b22fa160491746698ac21be43ac835f06c24f9c3378327061a0d5cba28acb1ace19a453e8499187a31dc6204acb86be19fc5bb4ac9ae8a1584193835715ea2f2a538c6f90eb219bc1c6832706ae1dcc29d853d14d70ce460f4a5b8df21d6433793e706ae57f41e04a3f822a080c0bd81831ee1254e8c284251d79245634d93f090d73bc420f921090ab058c0af907c90430d7cba2867f1042275456d828316fd214e1b68b50907348b48dc85ab243920861af8d5e90231c54388871317f11fa65a882a716c11eae15087e88cfb05940b0900e8cf3064485746718ce23c7c74381671d5d19c6338913902e2401a338c16502d241f2334c76b155a2e5c5f88cf9067f0db411c433d95522e4c678887f164d0736150895282ef05dc1ab81cd2e8a310433e8ad6839b19a411e81cd012a197c1af835702ae19c429e92650f561ea4410928d25160cfc150833c8ce30734334817706be5d1433e8b9319e20a84593836f28c519a60bb871f2e8a0d8437c86690cf22aa2334c76b155905d629e8157036205d20e6c71f0df219e40e694db02ee19fc1ab8c1f06de2c4229bc0410086039219cc37115dd09ee00b82be839b05dc1af94db16ed05de1af835729b605dc13d81cd16c22dd46bd8ada839b09ec0bb94db06721c7c1af974506c21be4334927f102214dc2b08487107211ac04a83b50856073440f86970ce120e62b0848717161e3e232878e8cd3))) (q (ReplayFast.packedGroup 6 0x1c846354a7fa15206748cd4a7b8f0a45e253ac183030e3e8a538c139025a3f9a535d4ab204e3e7a52fd15d0d2a4592432d0470d2a4102410c86510423c9252dcf77213e06748b140bd818602f473349df93be1d9c51e4a1390221d7a4efc6912475276e7f3900d03063cc24e5d3f501c521fe099887e93873c9c7fc81831fb926ae05f8f8093333dbc0c19090930300dc7a9491d817e031473048e180722472468c18b03063fd2462c1831d3d21fe09b812b215521f6096813b1fe121960c181891fd121660c28f5c90a7060c0c490e09073169c31b86dd28820b8a3d0c03d0f4120d6079812287db0fb4ab74821830a3cca40fc27304ee3cb240ec69b1e2d0abe3b582ae901b1a6c83a480b805a202a3f4c76b18951f462bc856d1e3d1f362bc856d20f91f2e3e591df042e46d23e5c219043a46c218ec21906391e1e38989de8efb0dec1bc8aea8e7b32ac678446b8be611ac2348c788e331c8c27a46f9a11643f40c18f688cd319a40ca817f03223d12334ccc102fa05ec7a7433f8ca60cfc0bd81811eb5194e329833f1985194e7af9083033a4422326c423083e3f022d4c4610b5226ac91c45a98846107478145978df62662121c2430906121444e84cf052e0e4a2c2c2590b461c9449744c1829a037c2604007807e001a0e0c1c103c912fe09b813b027a4032254d50d0a262592253c6a529bd12660a7851e885b0e8418885f2867f05f4668425b80de2e72113c2a1020a08fc25441cda5fe51b20bbcf6521f2060c843410394ba0a0c56f40359fde40540c18f38805f536c0e68177092a096c113802f02060d7c1ab974506c210b49f384bf0f9a0cfc2a18a79184a00d457d433f86c25d141ab835f020600bc0e6822704b605dc24a94db085a12fc40f86f90eb218dc9f385a90e26041437b8da9094e126419f933310b64ec42cb8858894f04149f395fd07821be43ac86370b52419c2539325076a30c225fc6f90eb218dc9f385a9020a1bdc4098837067e150c25384bd181e13eca47962d0b310cfe53c833f184910b601782270ed6536c12d835706c24f9c6a74177a9b60d841ab825b02ee29fc11381cd18424ac49f38c4884b7089c0e68105005e05dc37c82a1279610b4329823d097e150c9f38585191a074c44693ef02d2096a2c2c02f0cf60a8c21644bf805e10b433d82a3039a089c21681052aa61be40bb81cd044e4f2c216810506be5d143ac93e70c6e18e42d48c8d111a0cf40aa96330b0910b637c93cb044e0734082817706be0d5cba28361085a2a442a184a78df24f2cafe875927ce0f0431b80050b5233ca216c361085a1c4c0e68495044e0a8408286f71a2622cc25386f906c24f2c3898a8d0aaa28ac52244a78b36150c1da84be86d308a40e442278df24f2c1b0835706be05dc0e684a7044e19345a88b6114b21fa424a87132c82200c9f3947516f9089e1ab835f02ee129c1138b5516ce0a9c38a8786844f4f9c1af836106ae0da452b8095094e2d3c0e68543005e19ec5b5877d044e49a44e1436986c20d7c08181cd094e1c4c24a854306d2295415393e7000a166c37988d110fa13ec9d5974f0e9d0da61b4802e8c9b4f2c5bc44a78df21d64337802f0cf605dc1af835706c2129c37c836106ae0d7c0bb81cd28b200bc33d93e70eb219bc32696e90c724ec42f384fb0e322e7c52f880d076a025424986691e0d1c661af81cd28b213ec37c93b10bce4f9c1b08357005e19ec24a849716d60a8c002464d8a86129e5b08a5905462de20e6c02f02ee0d7c1ab8361039a2d945c8836914b907360e684a68beb593493e8c068bd346f48fe82c320b916a6a4b8980894f05dc1b08aa70e260d5c215ca7d0542548c54e41cd885600bc0818357039a0cfc43287d1006a2bfa19fd46718ce179c6b48428839b1be49e58103005e10ac0e6871d0e4208f40e9833f18ce2eb44328a6b0fa249e219fcbef067e320a0e6c64d0df24eec2f381cc88570d5c21593e7187910ae1b0842b085b4f9c002442b805e05dc1b493e719c50da633d82a38e26156494e402f86be5d141b086f9005e0da42158bf1172e2ab439093b10bce0a8c9f38cf8854708f41508659054510ae017817706be5d1437c842b16b62e84a2c93b1092a13ec2f3842d092e4f2c5bf44978a862032216c6f906be10b2215c369005e040c0bb974506c21be415086f70856125c2538a75156e00143908713092a288441a968f1599129eba2842b005e129c9f38c0c894f0da411e86f92e8a10ac24b82a102ee1c8425384950bea20d224bc5430eb24f9c3378ca088570da4150802f02ee5d141b086f9092e4ec42f3842a892f16a49e59406885704142cd86f70eaa2adc24a871310fa4eac98994db152d0da637c974506ae31045098361150e4f9c62f92b1279630a2017c10302ee0d7c1ab974506c2504c0178c41142631345438715020a1bdc24a83690852167442c87e327de074c9f38c5e86d31c7451093bb092e317a017c35706be5d14a09810302ee0d8437c802f172e29945d0823d2c8212544018369176e2884a328bb10b36356a1b4c49528461bcc216402f86ae0d7cba29413020605dc1b0842b005e2adc1b488030fce4fbc0e984a7a7ce3452017c71b06c25d140bb810306ae0d7ca09842b092a1bdc1b696f1116200bc4e58495159a08f46ad859b27ce34ea017c71b0dee) (q (ReplayFast.packedGroup 6 0x100439c85229ab335649604d3b81ca17dc9d84bc3a3f22f0c92d4ca79b96495c78f841f24891e6e3cd9141043245625e4cbc91a7517be2f78ca68ef3254c3bc4dcda972370a211ceeb084610949014dcb9b963c2420e8f149b97108c212923e9b035414a06830292a736044a94dc39b86372c0b1816f1d5d372e88481691d8521566e588552212059c80d485590aa05b48034dcba27241f40af91a29b873c7c89c8161234536fe1aa85bf06a10d361a6837e9b7b04cc82747358e6a3b026dcc9591be534ee73f816f20d92ca659488911a763a840b88ff89a7705a40b38e72979734ec5e5816b02da3c4a6dbcd592cf51fc601487f09b6b3cf473581651ee133066da8cc10302061c84a4db5a20e42b40c991a280c305bc0304ca7994e328a6d9d5410a7110ce1fe843288af115c9244da981be16349884da586aa57d2406ca5f101a05b46134da1ac220572632cc652265366e8b982c320392eb64068c2702ce2f125cecbad234a2e7480e4d9584e20d92624c81d101a05c46134b6396c631226c5c1f3182129d60b5806090eb193c43a4a5b94ea296a05ec91d017929d653a969b218d31de4a18c772c7e061c5f44c7798ee062c0c3816d1e4931deb4e81712d3d115e22b8fce97df2fbc0b0815f1cf12ede5db900118ee440a5dbcbb718ee05847404bb7976e4052134c2692d4d360e8b290c903063e926c0c423083a3ae20e0c1c10c91334e66983929aff0d541ae93f89afb1a6c5cf4d798576008a6b4d7370725359e03f834902b92906018869b1481357e33483831331356633982610c9135568ea886499a34a1422596e109420fe45fd4bf994be2f14668815f17f1354ebb68d7894d737846ca8e1a91232244594816302de39c248ec0c9123910e6535843892a304bc175895125e9344e63290911ede066c8914c659a2631947aa4d13832a063c86c4cff9f4243140c79118947f275434d83bd877a28fa03dc0d900f533ce8ea8668954f297c5e28163184d20765538697103921961c18668901b219434b880c97b311a434b8bd899c70e2c9b94c4b8d360032613ccff19e52d4670d869b1c951f563ea8b5102fa05ec7a8499982ee344c6138ce313310ef61de8c4b2029354614683649a8f099cb414cff8d3633fa6a0c6910b46168499588de877b0ef451f4d3ba33240540b88ebc9a271a6c0bb4cff8d2a47da679d1ed0d2e49625cad1c5172a41c2671c17d02f61a6c7aa4c278d36309a0bbc17719c605f40bd8f4a99c73ddc0c7909e984f42a47c0818f22052fe6432869910192ca65fc8c26947f44cc838815f23310ef60b681632001080e5948a3f077a080a668cbc514be33440af869720e931960c88fb2875b182403a42a5875a0a9463291e291bf547c46f86971c2d334688b904102be4572661d0711e2605948994a5fa33a297a660d13902f643ca168c2d1281932f6856819b1f092f665ec912b02f64382655d179215206448814c6b8896006c206960e975b2eb483f816b1e412e7e5cf8c6b02de05b473b4c9facee0d9263bc15f02d63aa25d4cba91e7931ae770816b2085319e31b86430881319613c91ce9897059c8814c49a162469c0c9910a96ff0f745bf95d503063ef24c0c039130130f61fc9612981b01cc6064c3185620b8a612c06d00d2148a606c06f0a452ca651f9094906b051441a42699652061c0bd911a84bb09a412e4bf9912240140b08e8497df3a940b58ffc97db4ee46ac97151aa6057c6ab4be99d3a05ac7f94bdba15a45f40c8910697b305fc0c29098875b0eb41524bcb9d0205bc8384bc982d605b47874b9fa2c22e7c8054b6b82724bca2f8d5e9014117be2f885ef193d26ae4d58b6a84db0fcc1ea425f84be09b25dbc1651d792ec63398446975b05b40b78e88975305ac0b68e6a9743038cad34b9f82e23aca5cec1711d8911ae23586ba972b0b0c9074a41972a4052018d00b0062456249aca41126a06848358f749307260cb4a8d3e972b45ac1619148971700f401d80371f312d9e014802d004e39f2546ca8d16cd2e1e0c281831f65260601e898096ff0f741f190e296fb087410b902296d72b2c7ef812f201911a6234817f02f6430a234d115030a421a0ebc6912e3a11a40eb4a8d81922a325b3ca8d019a031475e4b65805200ac0138e7496c72d8c0bd818121ed2d8e84c818722792d6e7c490b1033646025accfdf201e066c794421b8436086411091c896ab439c87a85ab21711be617482ed23a519a637c866894ff29fc7c04b538b4a4efa58cc03916312d467b5818321192d3e0c58f428f0b3d543c290d894d703245354669998219a47af819b210510e621c8a6a9653421c0c090c694e305ec0c28187225126ae0998a708f37085c10e9142887303344d541c3838607ac2d386e0815b10e43cd80ac963300ec01b8f48843746d410d921895af00e456b4af58086089403a4af3a8f63ac2577cfa7030a3d32575c0371eb12b7e56f91150336421a56fc195031e430a562c5711aa9270e56289c295af00dc7a243ed84420fb243dc4bf10f52b368498185224914963b58524959704d4099812b21412b266328eb2958b2b140be817b1e492b167ef818f1e511be633486f9031206147a14abd826e04ac74d4aa79dca1a5476f4a8d951a030c0658ede951b3acc063915c817b02f47bb80bb1d6529ee53d8f809513) (ReplayFast.packedGroup 6 0x4ac460784bd1a5202942498a510106327a0e8c175013609ec064835d0b55032613d84fb292e5184017836504a215140e8854528ba1d945018a0717563264150810527ae196c4aa90432032229409c821d019220dc9d783af016505d604d871f02ea013c0d9417584f600bc6838d370a7632b463686c906560d74569809502ea0e14a478d5f1df905d60178d3707260d9c0ba46c984f600bc6838d370a7632b428a9497177e041436490190922594c83846c9836234da04dc02f0e3e09ec27d809b06a60d5402781b30f5a06943b28bab19e22afc378943f020a229441b87e7016612f41d286c90f524fba3d6c62b0eca30145d58cf1157e1514a1f8105053e229441b87e701664fbc1d287a983961ea4a39462b864e5a5a0d9c35506a600bc38f827b1a6e2efc6838ad30a7604140d98385071a4f4c47b855320ba0de460c96091b02138473e9044836700bc68381051a6e14ec0d89018813709ec04d835d036616aea2e94610eca0ece62e8abe8367026c1ae802f04f631b45699283101222e43b797131831026e13d809b0366518401781a503a306aca2e9447020a055c0b941b3813609eca30827b0136511c13d809b0a8a517415081b307260c341938765180a0414460836d12aa1f8c31591d883670e041b3827b0136517438f876503661d2437d8d291c9224320d9c4fb04f600bc04d945d06ce1d9408282a106ca1cfcb268803101220dc3f388ab01664fbc48683a503963e2c694409b805e09ec69b8bbf1a0e14ec04d81ab020a00bc63681b3100e1eb454141b3805e31b46af964c813700bc6838bbf020a31b41508a3506ca0944a4b871f0a2a13ec04d81b307260c3419384cf1182382c04e87e3201e39ec9468161067506ce29d81050dee0a840178a2f14660e043d7874910061bec41b87e71a8602cc16483b303a216ac6cd81b3208d026e0178d07020a1bdc150871f0e7e1d141c987af10061f9c16481cb013629040d881571ff11ebe1b3964c8f5319aca2d429d853a5afa0b9c2a102e61ea43d7928d1156282a724d33f113d38fe1bd8b0885a3019c37d935505a2500a71ac60b2c2e1782705cc6d06da30626afcc6d06e22d2a46fca090eca28d213dc27b11be1a441c59373055d345e11582d099ff55a47fd48df91be09ec3488361005e33fa3dfc1450cd1177e2ef87be99ff345c67f4c3f85f219a246fc27b07060e2c46f92f90169237e46f8515055d237e46f84df09c209ec1c78c3f009e357cb9b827b07060e3c15785251afa1c7c28b8e2f0156382c1ba89092bfe58246a84e0b9cd23ccc0b58f7a91bf09ec1c188de9afb1dac3b18cce9a7358fc73890f303063f5a61fc691187e09ea67fc25b0a4d335e0cb8f7a93730dac1bb89b891bf1d8c3b588de99a35aa434d8c65a2463be40b2905895bf2b7c71a4c4b8d76046463f4ba19e8a09d484e4991882226425a7c6531efe208e853818f2201194e3298f6d0306423a329c17d02f63d4a19fc33f0ca6208c0c38b4e94eb057c53a4b51948201fc52080851741290604b8d3902b9237e667827d167d09ee348827b0b46168436e83631c120e9462588df1a82319ca568401235e08bc5a88b5d298655f411a81a506c60e946338d7d19ae2902625c27b0d220ff45ecc363074a0ea4423848684f709ec15748f781ae586a46dc49b250909ee13d84e109b6010447b873f0a2e1e94ba388db132909ee72488f70e8a0e4c39f802f04f6145c38f8515034a06e406b80d117b2126c6688e3f18961dac7054c4b80ca312c876819b1f9d2f6667f869b18c923de13d8c271c9200bc38f81a50726297c24d83270e860cac47b86e117b20d2404b93f8948329043bc8763170539261c2827b0e3e126c0278e810e7e28fc7248e879afa2f2a740c38504f6203273fc2b9060922460b6882090f706ac4484133826621ea19fc155067d0c7609a831c8977086425d46338ace18ca2dec12b0b7936ce06b8db29acf03e46b34d85828e361243ec13310f910ee1fb843a93fb168c4fe4e458dae013a46ac54311a938ae89f8e2a9c4b1c8c936442f8d0610ba0eac21903a925563788954931b056c4c64cd199a231ac722427b8a2a1a4413d84870752389273ed03104aa3a1a71acf9d1e9606447b24e178ed61d8c67a4cd3868e0e4a4bbd4b9165109ee28a8691090e0ea470b849b1c6a102c942844904f524263b5976a889359dc1a3897719a509ee38f849b250a102c01795fd1212135c04b815d08920c9c195827a8893126c942871f012e0574afe802f08160e4c3a4844906ca39de3b7837e889319cc04d94c10891242612c86fb06ca55a4b2d4033921200cc7a581851eed39d61bd8373137139c60c3818b1eb1399e1a38b288fa71f4c8d148f78e86145c47b82f32e8d39460b181611ae139360c0818b1ee1392637080971acd391604b944902b938fe8ca9679289257f271ed4d32e8d2d6e0fd830690b32d6c42988589ab302046ac4e3badbe57d271acd21090d38be3b58763167d38b601e80371f913896b2288469c431bec30987489c3b08bc0e44e19a0da44bc0b28f0e893b55a41f7849d09f1385e1fe8e1581be123a708c6cd2df93836ad1931f0be123ae47586ba9c171d8c64e4e078c2649ca6fece8d02e23f7a6fdce6102e23ca26fbc2e905ce42fa6fac2751da537867e283e11f79377e87f85309b97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7445c18a6917762ed45af83790ba1074629d8105205e410c83381d120e258b47428255000a0ed454d41d1a09e40bc10c80cd07c6160c3e6901909c2135c1c28ff30cfe17a4097903b1bee113202bc09b057e1ad4332800706aa015c0e8901f0a2e58743158765155233bc6598beb29322c9a15fc00706aa0d4c017871f0e7e0afa0e8c665203e00bc28b8ab11a0632ec0e886b5165e00bcb0e94990c562fd20e8c02f1976199480f8d030e7e05d45fa9499165d015e04d800700ae1ad4b8881d0857f102c64f96be80af001c1aa80570136182c0f9889f24d2229441b84fb0e3e1cfc3a283530cca15140ba87650dde126c20596bf28920d0c29a970107261524b0d93d5074a02cc25c81050d822b1c3af41f38a8a591c486800480af026c332901f000e0d541a9802f0a2e015c5618baf1a66333c08281f30d6a2cfc017961d293218ac60441f3805e179c305873f1a5a05d43aa829f1811074646d84491a41015e28b809b000e0d4c332901f00ae5c4435a84610e3e013c01784fb093658749e781d10e860e4c1b383470a6a152427081f3141e22dc42b8fc283e71bcc5dd41d18e92512471e83810cd1015e04d800706aa0d4c38f804f0e7e05d429d860b2666185c332901f005e082402b8a69159e294c53b810503e640ea02bc665203e185c104860b005e015c0e88105067a40ec6c58b4283a300bc5c78b5f29322b9a02bcbbb067a34fa003c71f013614540e8800706ba0b4402b82bf0eca2aa461d95eb19da1bb4479876f17d50afe38f825906561d24300802f19ea32245588c4519fa3df411e865906e62ad465d405783a2145438f809b000e0d74168825906561d2430085e700ae1d94af583390dde0afc54988f30ede2f5a15fc6ef0cb64b943ab80051992349c453823d2d81015e38f825906561d242f3802f09f6015c64e8ac318b634b411e88d506e62a5424b40578e3e096419587490bce00bc29d82bf06e61c7c12c832b0e9218042f3802f08623df402b800519aa08f41dc40578dfa015a218c71f04b20cac3a48601005e32a454d8c7b0d021c442a7929c8773197c55a405799b217445524007805e074438f809b0a2a0d9402b80070862127463f8b9318760ee467693d70b36227c593973d196512763b284318a2a1c7c02b8667203e00bc67a8c89188a33f47be8657165e32ec1b8823f1569001e0e8871f013600bc1b2804f000e145c28a84bc80af1bec9aa963b27922d4cb3c4007813600bc1b28667203e07442f3860b000e1d94af5833900ae2c549728b3680af1bbc1b8843100ae325c24f8cc880af1954972805716f5116e30586170bce17849c092e513410ce661192e518a5001e30596e9005e1c7c0278007044f32745d78ccd1a59001e01789ff0c165ba42f3871f009e14ec15f80072cd618fc113845b06722c743c78b4288b731ec5c78ac119a90ce611f83710672283c458927b24ee2e0c22d8bb4867332a422d8d3e844f152498240078c1614ecb74871f009e001c58e8ae715822d0a003c6170a2e001c29d871f009e529411342bf985a318c37e8c3683a3026c0e882bf06ba199480f8339155230ec59383b919de32cc11e83710e221dbc2da8bea86731d9404d871f03a20afc12c832b0e92182c1ae8665203e00bc5588c451976340c67e823d0e2219643b78b2f17ea0ce42da42bf8cca407c15f8765172630ec67782d9893a32ca15fc665203e00bc67a8b9b188a32ec68182a10a9e1c443d48b2e853b49f451541d185b2151404d871f03a2096419587490c16179c1ae86ef0cca407c3b7876514e60afc14e88150bb220542d591b2857f10a45408bc7160620f4b2341d185b2026c332901f0e3e145c28a81d10d6a12043ec874306620c9c26795a900260afcb5f47d98a8a1c7c3a486fb2c360e4c1b387650fb21f8c5908b39093a2b8242dc2a12a451f8e2a286ef0fc62e9c41dc65511cd1f8e15080572e8619544588cc91a4e156c50747d9885230bc629855b121a4c0450741d1805e0d9416c809b0e3e013c28b873f03a2010401f800f00b2586c52087650f5f24c4379c10513850b6604d8665203e1c7c027802f0a2e145416c835d0de6074435a97110902133c3a486d10f5e14ec29688db175e316c59f8d330a920554150871117e51ebe017835d2c364f3c3d78227175e316c699849d199d1ebe5868ae7164a12745a342278f5e089c6bd8b8e8f5f30dc5b981b12e051ea61b88a2b24fa2002379c9c5128228b42b1849d85421c44a9142d98136199480f802f06ca12745458acf15862a94388854f0ede294c53b823f05b228aa24ec09b0e3e00bc1b2825906561d2430586170bce199480f85170a2a1ea4240876f0de612740d28b5111b51bce6318d3f18222d0c9c79640893b199424086b30cee18fc38f87490c16179c017851709f61964379974706fe0e4c9ea83a5093a16b42a4885b10c649a441d84b90d821d7c3d6c9b9270d1ea628b85e10eee271451685630a921c44b8445b583e61f64b2042d18df6198416895791c4116ae32a8004897b199c35a92a92c3a510ca8e806b165209c438683bb26aa07a41d7c0192df10746333860b0bc2120404e966b0b6a1904ac1827082eb1c7cb0484db250d026e38f827b09f6026c0ba81d1009e51841aa942506a600bc38f86ef0a8a1d5c45288370eca2eac55f8c99020a) (q (ReplayFast.packedGroup 6 0x11025a9cbc92321222e0b6888a96a30ddc3594b21a33244cc0b08f12962b34646f7429d86e20a7493b4acf8ec6315a327c64f27d92b1e563859e8cfb37c46d6816b1ae5094e129867d1d6e057c73d4acda01a3ad40b290fa958f49f498a4ac5881655d2132c0d904ca5d4a40ecbc514be058440e424b84960aec0e440ad806e02b2560cee302e247d255ac6390c7e1ab2558c35719150fce1f9851e954b1b643a44a9b8da21b5c3a44a958e9a14ca457c451115d2a0e2008498950309ccb54474d8c7218fc20596888cf319e43a64a698a0643f40cf9082948314dc73f4a3390fa21fc80b4a2f8526498241fc94d0a65141e41f85072ccd28ae11680e4907f20fc68444fd845a0792113c4fd044d26e60388069091d06160c28caa844f31f42838c92832306447db90dd031e449a0c8c2271ee206447ac495592aa44148bd8191215526864d08ac51371268656291a10ada465a307c7690eca2b52306c60f0c1a01d233cc9a10cf1286e300964894171b5c36f8b5a94131c843a14a078e421d2c369830694070fec2fb49ff818a02fc73446fd8dfa3e0a4a7c94f022e271a3c8c3e707b6493a0bfc9ff02fe1e424ffd12903123dca4d0c9a114e2425c0c6908a8e83193ca1e473b8e821cec37049b98afe15ac8cd45038326066485144fd8a0613f46434185830a05fc0bd90d8830b448c0c29090934305fc0bd90de92ab5074566495191a23cfa462cec3118a39b2498cfb921be060c8bf492fa0c21aea48ac6bb0ece1cf20e1c1c3197a5bb2487c761167d23de3a7874b0df649ca479c7212c112356af58c9d0a8633d2460cbaf0ec62eaa436d691243d218e0988862907b036c41e962c90c704f48504857827204b4868483d8b7e07da33cc6792211207e2578884902b1d943b48d248fc73e5c85d8183229d1f6693592c08f9b19bcb7044878816121a3d4c53f0a76341a3c7c0db29851dce03696aa8eab0de41d046e98dd229da3a1c259125d1bf60c281891ead0fb609e83ec8de704bc85546c9864e1d3a345ccbb0d162cba2d5c65d0b551b06324808118651a2e6758bf5120a340a33fc325064601d232fc37306f62c32315c5811ca5176631587728acf159c2ec432f8ec21aea02bc32f00ad1206240847b00e9195e0388d648bb317642b58571233d091612280228c6715f42ba917a8c5715e42be8575232d174607692fa8acf159c2e845d9a4ba16048d145d18aea15f48d045b58c2a38d22a7d05f23fe0b0c8df44bd9f0e066c85744b98ade15ec919449f928657d442a449d97d242b224bc2612a3a10d4324445b97523e12226d05d224e059477e44498e46499a1dcc3731c7d09ce1dc844904e609dc73244499bea39a21dcc3b902ca10c6218827304ee3d8a218cf6904ea44421dcc81f206e09d479943778d1a0dda1d9cc0906222eba1bbc0c90d150ce63b48a1a865b0d8c212841d1ad50b4631e86371cc61ab214acde107ce0f6c7e6428fa1e65b4489c4227832a066c84a41e3a1123d9c0c190fa836706cc5ed41c3838606140c18fb6838743740c48f58836706cc0c2817b224d06ce84a817f21b905d60a596fe819310041fe86b4804b0d8c1f383db1c8d001e01780250a2a001ca9886430d9e145c38f80c90e92185c0ba83550f4e01640f197532aed05d6012871f000e03246a2863d0c861b7431b85170a2a089c359961d07260dfc18384e1260903263a29374804b009400386db0b421b3c38f827b06a60d540e19497019233c45d59473020a3662064c007004a0d4ca4b8ce30eca06ca012c0070a2a54c4321863716ba2f64abe8441004a0d740038ce301921b22012c6dd0d9e1c7c1b2832b05c64f843a44007805e126c0ba80070a2e1c7c28a828f004a23641c7838305260a6449382971802243cba9837b1251009628a8517000e05d4147828107160e0c14c89270a6e2bd42b18957121e42cc0128a00851f05d413d8d37051e05d413d871f093623645d58cf1000e0e0c02785451676041414a428f82ea09ec69b8cf1000e145c28a8c5714120a341d94175851e05d400385170a2a126c493805903c61224351928506964b2a15fcfd702fa44e2147c00702ea1c7c1c1827b066e05e428a838f009e542c8ea82bf09c2582433483a12e6e0a3a15fc6330fa50a561bd905c851f0de4494417582ea001c28b8515044f0e3c1c18927008200fc007801102ba19a20e8c28f052a01d20bac02f04f61454003838f070605d426e950b23aa1d946af8b4b19ba02ac43685831f6505d613d80070eca0e0c1c78d5f0aa606c48bf409b8c7218fc3594057865a01d2003c09b000e089c0ba81d10a2a1c7c04d800706aa015c16883530bce1d9463f8aa9172633b48d693d682eb026c003822703a2015c28a871f0136001c1aa82d12dd20d4c02785170e56179c30b86010e7e1d14999817508e61d94af5845b01725d1c15f8339020a410c82790671fe641c45be8039025e0f8c48a96bf25ea25441a1867f06ee475a19ccba725ca2dea15fc3552c5a037c733839283a3026c00381d1044f1ad4b88849b0a66112429641d18a2a1c7c04d800706aa015c168802f06a6145c39f933302ea07446448cf515622e6c67e853d012a074c7689747291e59b440b820283a3001c39f81750a2a1c7c04d835500ae0b441a993330e8a180430b85e72dd200bc02782270a76) (ReplayFast.packedGroup 6 0x32741bf82e520c21aec18d83390a7636f224bcc9d01e6565446481330d3e3a5c18d40e3821603bc21a8c9d173e157c24d854901c60d9400493e70f9a0ddc2ec86bb1b36353c08c8b270e5a0a721bbd41706ed038e35a8a8d0d2208741c9825106c259ac145863d0fba4fd41bf87f901c60b943f789ab20c20c6a21ac10b086a125c766967a892f10d408582cf8a561c3476695f506ca59b403693e7059d10d608589ed003a0e4caa78d670e1a157c24d87370f1e59ec3328ec506fe0c1c6a28497086a13d434694171dbd1cde4f6801d2a9e359c295855f1d021cdc1b089fd2bea01ac77847378d6a1cdc1bf96491db9042e0778b290abe126c08583610e7903c65fc80f08217322c0778b290abe126c085855f0936026c29947ef80820bdc08d88de8e9b026c06d874c8e6f1cdc3f7473d91b65c6a085c0db16ba2a52077d54b2aae03ba078c5f30ed2362a077c7b710ae044c94f810b06c2525c088801d003e01c41dd806f03ca218c605806901de03c41c9855f06fe3b7c3928307103a176439e486380d201bc03886631d465bec30f868d0cae1aca42bc7b70222044c07885331916195c04d46f390c6215c379916c862b0c549f8481d8abe123c38c85db10391fbe38287ee821739b46458d8507261edc71e837f1bc2042c5c1868d2a3a59a271ec06b00de54e252bc0ed13d9042e2af8ea5253e0dfc393810b292e13d2085c37f253e295c76f810b00e201a471e4ef19dbe157a407c1a5101d3bae05a86689dcb1d54771c76b14e5344e56f869b1a253b7e1bf82051dbb1c9c1834ed980d2044a755ced91d5605bc8824ed982c605a475f4ed5870a0642767d2d707a13a4e17a8668922b035c5fb47e98fd2245273fce7f0e663a4a766c36119153b2600b81109d8f0484092801d01ea532a762c72706fd3b0e82f816b22fd11be228846e9d7b176448a4eb98192149a487ce79121e1aea759ceb314e51ffe00883230e4e1ffc34694c72cd6036c33f4eb584ea3dea759c76912213ac61528e789cff41343979052912f4a7caa59497022601c444b44979d5e036c1f88e7f092d3abe35a86b307ea39fe34683d099cb1c9c73f48df8c1a1c12123c2470b7d149629288de897f12fc6724ea982ce3d7a752c6d10dae1b6c9734ea389121ad274dce890bd2183c5304e978e622e72680c71f20d213d25dbc16b1e35160e5db857f0b063392596cd010e222cb2749c73120f53a268de91e304aa3bf2407c80f0ed2348448885e88417082c97b4e818c764c3a1d9c761076539e63b48765169939c677d91e104aa46ea105c5af041539be0b08f18965b310c5cc829d165939b61b08de0838b0714b734df78bb659226f0c113022201a4ae6480f9bc229cc2f446f98df237dc86943c9872e0f6c40783c89b7b39b409c8dbc9cdb45bc09a90189cbb05bc0b68e5c9ccf336c3a8800497b72f6c5864ad181b62b4244bc49b09e213cc39188969cc73f9c81a82ed20911066393841890ff00dc731487d90fa21fa732c16b1fd1398e13b93f09c93190c3a64e3f84c209bc324494789e201144a34e3d8142006c1e84e35a4a641c425a923c9c4341fc92f84b5248d382eb408e0b02d2059c73c4e0b9d4a05c47fe4d9987b60f7c9204d8b823233c2533c6bb023227244e68d8a946743f40b3900e943b0fa41ee924a88af05b40b78e6e889f113c22b4453805200ac804444f889e114c7e4487f90fe28cc0988fde807b00f401b8d991f8e3e4c7de8a1d1f9912fe25f8e8302c2400a25fc16b02be3aaa099c133097e382a431c13b10c5295e010801d07a201c40874a5594ae299c0ec8a549c1745b46fac1350272405a285c3ad2d0d11be1f4846f26f2142a303c21f2db9145628b851500e90eb630383ac9bc31aec5ab81d916d136de11781e49b37375435d4d99807a00dc7d44d8b87d21e32285c3e90a15075e0eb971c9b0f179c3c08bb883af15840eb944a886b10d46db41c1a66608bc33581c09b03051cacf4d7b82ca41da6b9c5750afa35ae75f8171202d34063b48d009acb0b949e14d5fa49213248764d59a0ee467c0b58f188f6f552c08884a32509119623287b69a4f1da455c4d218eca1da45e04d198ed61d946914ce38eca2efa66ac15f1e79333eaf89232999b41447788171242d2b06560904499930294b7980a6997b3b648ac816f23bd32ae6558cbd02de058c7514cbda23205847704caba1f245840b48eb299335a2c64c816f02c63a9264ccc9921f5327e64f8cab02da058c7fe4cabad66413a64fd0fb22de059c8064c9d993a413c8b7816b1ddd3276b94816d02de39e264cc1691d6931e6594834712510f4e01083d298031c4c60046e58dca1bc45d14c638e36361a454ccad0ece32ba313c8a90c4d317623e8665088d0386070874e98031c546004a6d953207645364bd198f207645e84c33a5fa3492608c2ad05c5260e4c1969880af096402b874a98031c245fe4b5f96be07645e04bef9a1207645fa4bdb95f207645a64bd98ec2324a563c371158d2f5e03a89270b5d2f1666e876719bd0b86336835d05c12eee38d9418976b59f41854ba9878e10ba5d3c02f12292e6e91a8f0102de46025c7c72f0e6247ea5c1c68d0e4a180cb1083f12bc92df638e86fb231d2b365f78acc96f757e4b8744979692199c1338d59092e026a5adc0a7258220f421b86650106))) (q (ReplayFast.packedGroup 6 0x9341a9835f10a60b3418f881d049a09642af83b32cf6135c2c048538ee60e4a40ec0a72c5a568c2ec892e90370d7c645480f8e4a57bc17146c18ee624a4126835f10390dde2408e80849f1d943b48c1a83af2fbc6224081849a0d4c2bc825903ae16fc034808114ae191c1bb8532810315e40eb863b0c8258dc12682590102093c17a8392849f15e412681d7101e020440b86688103190431d80810c8e0d4c1c086c1049d203e2bc81d70c8218ec040824d06a65cc22e8c6410c7617423cfc1611dad093e618824e8ee709341a9824d1cee157a0ebc24d06be09640eb8b292ace191c320863b0a661b5c72295a500d202bc49787730405075e320863b049a0d4c2bc81d68cff3c646bd91368af30d7412643778dae569216ec363074a59b4b3d8c66849b09341ab8082849b020c1aa837705ba52e412683b391b6157a126d48f1992029c052962d077a01a400b824d26a25b7c08f81e3040615e41d9437785ba020c1bb83552bed16deb6f8da486ef020c1ab8c8b05ba020c1bb834706aa38ec6b4437786aa59b4b0f95f52cf61994036806b00b2026c35986b50abe1a3430f8727131a16dc22042dd85ba1b741bb80830c8a0d441c28bed253e1fbc6a9446b88d60ba41738e91210a058484e446b88d60bac769915302c2444216ec2dd0cfd1dce2ba8eaa88d7428c74a816121150d0eaef911e85bb0ddc041834305ba0e3c2358147021e587415e880e88d7020c1bb834305ba4d049e9838f071a11ac3cf83570ee51e7e4ba81411d021e7c08f4773a7a6522cb8f890f25ee09ce1398ade88d75c7c9a8846b12ea3a0216ec08306ae0d0c3b983770abe206c94f940105ba19a400b93832dbe02c240dc81d04a5203e74083508ee70d0c1c9808306ae0ddc487877306f6094a3b9d29f19e50d0e041835706fa0d0c1c083850ee5078e0f1880f1ef2063c850480f82fa05ec7a647ff8eca337a3b9c37719320ddc594929f0ee64b9c36b85330822157c05b84d70ffd1dce594929f0d9a013c3b98411016e1ffe1018eab0aea0eca3a6cbb506091cdea908d9288d70394a80820487670ecc35d437786ee53dc0418377071a0e3cb99834706ae0d540d287372a0a11aa39bc90f06f63a6a33fcab10105195eaca83e086ef020caa5834706ed18ce1c994f50bb1116e5c78b9a87c30a1c4948189033637f40e143779252020c1ab881c850f116c72e8dfa83bf1a5ca2840e38d421a9cafc408381064a7c07181df0226044400b8069071e0e0c058866883bf552c04140f19f76214c8c0408381060e3c071408381c603c41b281df2e6e027c6a38083101d077e59480e3071632741c18929075e14ac078836503be3b941f089110d423a5a0efc0e3071632740788365070624a41d7852b03be0a1c5e587cd06e631d2143d3e72c622e74398923683bf0e0c1c5829707c25c5c34686cd0da6532a078c2931d99038e0ef80e3122a05240ef80e3050e03c4b6f8377014e102c40d42cfadb21d62078c1df050e038c192837709fa0b3c07896351d7913f6051902886ef3b34167c1df050e2d743a69028850f077c0718287059e5b7c76695f4859f038c0ef852913da00440798287059e036c964867f07fa56dc2af428783be27b4079807f0a56038c1c0828706ee13f435a95a10b03176447544fda97236c4a0488eb03863acc3194287abea59ec1b2806d1d021ad49f3828686ef1ffc2af41df81c60e340ef428793fa56620efc0e302922ca4071838d01c64b341c08929173e215c1b293e703be3b9419183b90d361a5c5e5935d1739077e07192cd070214ac42b836527ce0ebc27e89290e1a1a4433185810d6a002422395c706ee077c9fa82868b031a4438696270e6e54a40ef86571d720a1e05e8b65173e35cc6ac845b0b0200dc13b914d2032336c8c48217026e0f941434857a59a0e044948361103b0dec487481b86ca203eb6c93ca8ffb1b3436b8d0b0eb11fbe05b96f301691e2675591371cde467a3b9cb5d0a661b44973446d8d6a11b435943db87b60f9472043e18cc60d847048b7a83bf366c1b98d4e81c7038c3f440ef831e39a2071c0ef01c6157c81488db0136195cb0e40ef81c6077cafb836103be038c07789ed0022035cb5d807f0e1a0e149ab83e10abd1066ad1961a83bf077c38680e326824f4c1b293e70cc60efc20c873d8d661ad4396c68d0c3d1066295934101be55da0ebd2fb2bf2075a0efc0e30832199ca7b934127a60e141b096691d021ad434682710c3e077c9778497834a11ae152890e886b1144587441981c64d049e989750a5653dc33380ef070a0d842af84350c821a341388419257a069475888ea886b0d841c2961d00b64d049e98975115a199c386825f2bf20f86672880e83af0074127410b96a62f2480981711d75038e0778549072610d45cf8c9d01c6322ca87836127ce2e743b9881b2a1e322c1b38bcb0f9a1a6c0eb8c7508d634ac384829d0682293a071c0ef021610d4295870d0726157c07196270e5a0d949f38e092e2e1b3436987372dd62d9c3319627017a2e7c64e821d0a920dfc172873d01e6565427582fb092e23240998b8b0ffa1a7c3c48b9d231a0f845e4473d86fe198c64e830725b2541432489fd0d3e2e7439886bb165a2acc22d849d0306399a39bd6f515891cb605e8691173e327410e839304a20d8414587dd0ff2) (q (ReplayFast.packedGroup 6 0x9403d813b2dee38242ba86bb11aa394c3998e2682770094a97813b1c12235209dc02500f654bc62585a30b4216946f78e531c9607e409d815f2b8a0fd49a584c32dde5664707821114cd057e1b1802500f61aec08c8def083e35c436a86db02be338427a8e371bae05f4a5c8d8c82bf125ca13402580f61b5436d815f043600942c389bb1a99009603d8489008a01042b083630b421b3c6f382b1004a11f42f783db1b9e08542a083b52e2e288a10ac011001e01ec2d0897d13c217ac4e94025856201ec2448045008601041b183a50daa18f43cc8773108e0854012862b104a12bca538be2804b00940008363005a395c6e485cb1c8d0ac66f3807b0912011402180410b46396c7078e43284e0ac210dc07b02be122431e86370d5a086a2f7c045008201ec2448de707b6373c02185a3135a269439b8501294d086e704815f06c60e946338799008200fc3d3821b0bde10746f58dc10306362210dc03f008a0d8c1d28c6700f612247278d91083a50ec4c9415f9c12086cbb9815e8bdf01ec2d185a10bde3284bbb8ca48437057c1b183a518ce01ec3218b5d274a3094abe821a8f4f1e9c31e863705f31ab417c47a780f618f42d086370b465d449d6473780f616842d1954c8d67086c58a43019cb201ec2d185a10c32396c72986d50db613bc72184c5060115f603d85a30b4218641b18e531cb636ac25a862a89fb01ec2d185a10c320d8c17c84fd095e1acc72b44fd80f623ba17cc07b0b46168430c86b31cb5086ea61873682bf16646ed815f00f616842d184fd2eba559c000953b0f4e203c2418b5d05f2552c03782c105be187c7148579043615f2407c07b0b42168c30c8e2b1c5215e23d3c6430b4218dc2d296b52a262d722bcc899195e150c68444fd8b3213f4242847d0af20a4427e8363074a1e9c14b829326ea20e41b2457989fa01ec31e86370d5e0acc978822f16ba1e9ca6185788f330104022807b0912379c1ed8dcf0b421dcc4128883143d1dce6f3807b0912011402085a10b4627c450c8a252eee373a3a3d3d325e11b7603d96ae8c670d4431946458422380c10e8e048af3191436e86370af11c6603d80808d830d7c08944fd80f648ec2d185a10c320d8c477898309f91ace91d89828cfb48ec454463385c60d92315c07b0b42168c542807b0b42168c5b645cb895e238213ace1b1c1e09d46c6456f8ade0d8a2bec363005a37bc5b58e268af30b8c6ca40078a22001a108c2130422384a2bac5791bda15d46f745798afa18aa2b7c4af096e369a27ecdaf1cad0f6e1b185a11336271c1da89ea82bf0f6c1b1414989fa55446f6407b82be052403d80070daa1b3c1c68a830e91116e6f48da302da390a16ece591c9615bc6f7415f82be1b5436782dd0e920cac2bc42dd829201ec200815f0296147c0a4807b000d057e0a482dd00f6057c33e80071499057e0a482dd00f6001ca5c8a4d1b1e37c46d6815f1bb238dc22d4579a92e052216ec14900f6001c2bc41498daa1b3c3a582dd0656052216ec6d50d9e1d2c16e85cb00da016406f89a7227d172e03d86d50d9e2fdc3a542dd8c861b6c29682dd0e6e2d7471b87c90af10b7639b8b5d05ba0d8c1d2807f0c8617c436a863d0d9e1d1ca9994ac8af301ec2af44fd827a04ec6f1407b80f637e222dc1831b8d0f5e6e98dec80f713f422d807b06c60e941eb858718ce551c3d343d787ae191403d86dd0d9e1b543a5838106a10f5e27e85ca80f72d742bc8e370b4a168c2ae83d72a760b7412889ed00220d8c1d2800100fe13f401686d50c7a190c36785cb0a3614642c3807b0be259a4535806b295a35043a48e011b72087c1938381275e1d540d68de48b971b5431e85a10b461b3c3a385990e960ffc148878f26d246ba2bcc4fd08b715e422d93308af313f439b86d50d9e55f4acb874a89fb162436786d5071a1d2a274c0f313d9137635d81191c3d135e00884d68563172c4f740818d82020431b824d056213740a3838f0c7a587435944dd871e18f436e8637071a0b8c9f086ae892f125c71b8b5c892f559c39b42b38c7a18dc15986ae8913017c02e945e88b739446eb816f1aad0ac6126881b0102125c158824d0912116c36e88e528e22bdc171448981021b54158855f0c7a1b6c31b848908b61ab4ba88fd309e91226040824d0abe0d741b183a50c861f241fe84dd2cf6122414c957689bb0ff427e956d17d9135e02d810c892f5b4cb7b937489130204158845b8c7a18dc357839305675bdc35942b1849a020436e86370c7a0e0c35786b325e208d41ff806f0562559c29387c88563020436e86370c7a0e0c357824d0d664bc411a806f00d656bc05a82f91aa5082615692e3101e0392040c0812916082436042738e4e1d0c27492e28413157c126808106be0e141c7876f04e64f4c104849684e7157c2bc8081049a0d7c1a98385071e126c3b782590e461a34b5f82b105660b4c9bb845b0e320f3413986b50f32125a139d3772682037cb0e84892b1a20f4b5292fb0f3209cc487445b89ba1122071d5c50c0a2482040c24d09ae020416b87730726559c6794081849a157c1af8c8b049a0d4c3b7825909ae0b4c29486e109be03b40ae852b14ae0b5c040881d0706038c31986bb14e6116a40ec76f06fe0e4a360c81b04991606749839289af1b0426b97370766351a26bc5790d82) (ReplayFast.packedGroup 6 0x56bc19f4645860e054c2fb400180024b3a139c00104e5136600084d88c87000456845d1800217420e0c0010381175e00085d68c7b000471f463780023602315c00127e5186e0008b5a8c33000439d42f780020bda2fac001141117be000883c8bd700043a145cb80024bea2e1c0012b690976000825c84bf000412f44a78002129a17ac00105e910de00084368b4f000472245a58002170a2d1c0010edd013e000804e8b4300045a44581800258da2bec0012d7d15ee00097468af30004973457780024e0a2bac001259515be00088d8812f000404b453980025672281c00129e913f600086a489ef00043ca44dd80021e9225fc0010f75125e000879683ef00040fb40af800202ba244c00125a911ee000864888ef0004370445b941e336220fc9fb12f100ee01d88430f01106e1b59740841b18ec32086ac819f033c106402180360084207861a87b700042c043d786f62d321e2c18f27f50ede0798c1329aa04821cbc18921950e2625f873315990d8e6b2837e865b005c9a3423986e608e2180c2ad060d0836106866885f3209c193837d0e9e5c7c50d42dd97ba076461442d1a4fa2e12162ce8d2152107c85242b392a25a7a158cbf103b23102148d56702260444aa58069002e02c419f427584ea5a8c0c581871ead09d687891a0838b071410241498cf205245348a712115098e3b187ac8487156c6624181831a29a20bfc18102fe06640c681a11ebd05fe0c0817f221206547c341818486060466b90fc830306040c58f68848705fc8bf422786fe19a210dc9910a6908567618efe84231b4c48b420d824a5b24093420ba5d6082a0fcc83f269105f607c8d7e82bf0c3c12141518a8a193a0a4c1810a0504de09e8df481d70f943c8407d84c6345a029c05316fd01ee1938d3a809b00ac531404b8da2106a01dc557058900961b985f4800301ec000805f00b603ac2938001004a0ac2000c001004b03ac0268024800300ec72d800101d6009431e86371c12012c35686af07fa0a5c499404b80f616842d1804a807703ac0af800181d600941b183a50c8618dc000884727aa00ec09b807d0a7104de72983631b5612d42be8e5b074a211c03d863d0b42169cb5294a30e5e513467d403b86c60e94633802500f61d1a000ce53004a01ec1b1802d0076396c09b95572ace36cc16080011b8a35c401c817d083e392c3e487c507da389c1c882b31c5504de0a48d711ca60d8c6d584b50afa396c03d81370e5e59920a4c57d004a523c09bc63d145d00ee07580250dba00ecb978daa807705246b8807b0b46168430c869106c6394c1f2813702a2107c725829125e25de470d820d045e031401d41519ca60d8c25a86dd004a01ec36a86db18fe089c0409760829301ec2d185a10c321a441b18e5307ca0094016948f019e36cc12882931b1a0e246d58e1b006e04dc9d7821d0566389a075c0eb004a0d8c1d286370d9e319c2c6875908fa13f2075c0250c861b6ca9e8e0901d6009403d86430db615e45ae852d2bce57042c5856f065a04ee3b08c8881d700941b183a50c8618dc2d185a50292396c09d80eb18ce162c23e8ecf060104ee012863d0c6e163470482f881d70d8c012813b1ae2054429c950701d6375c6e2817d083e392c2c581931cb105f6012955700f60d8c1d285a12eba0b7caa2944d19450546729802506c6190c36d8dab096a1cdc20f87f51c9504ee0128db3027615f20a4c363074a05f40a88c67029105f603d85a30b421864012858d08020b420a4c07b0b46168430c86910ac20d8c72983e5027635c40a88e4b083e031c23b883106c6394c1f28025005a052429c955701d63714b15975d05be389c10c8dfe8293394c1b18dab16ba12d409b814882a3214401241498d9e01ec2d185a10c325c5c2b08c831902321c64486e70caa1d5c453935b02920f1444741499ca600941b18e43072e0edc2618e39284d04ee0678d8d006e394c0128db31b5604dc1b1948f04a20f94348802d1a8e09ac70d8389155637fa012c07b06c60e942d085a30b4e009409d805d0086011424481491bde38cc6f98a01142a37740f383610a7e28b20a4c13b09ae04ec02d805f004a01ec29382b10ade0f5c2bb89ce82770d8c1d2814918ce04ec1fe802500f655b41b181f9042237cc09d83a50292319c1fe841302fa009403d86430c6e168c2d28d970a4e12dc0948151028a378c0008221110a3b3c22d4211827600940afc07b282e057a0fcc13b029200940fc807b06c60e9463385e7108e036c31e864316ba49ac3ec973724c238320fcc025027601eca0b815f12b10526012817d03f201ec2d085a309ba14f40a441f982fa04ec012807b2b46505c0af8df303f2510c72741f980f60d8c20e857b189500ee707803b1c360d8c01693af27e20944b30948904e905f66f781f90276009403d8363074a13dcad194170986084403a83fd18ce05f2108c36302be396c1f3802d0b46169c094814b02a205146d58e271b8a039c1108d2f05ca0bac1038e0e82fb009403d85a30b42505c0af8e5b09ba568c35995d30e320b720afc07b2d9d052629d87368277009403d85a30b4204ec2ba84dc827736e4012807b06c60e942d085a30b4a186409d841318ce11ec14896f72ef20f442ba81490c8a1aec08c8cef1966057c1cb8885078e07e41db8dec82bf39043998e228277)))) (q (q (ReplayFast.packedGroup 6 0x16c008800f02ba043c02c8043007e010412892c106ea0cd447c836f06fe19a41c4c38f15010cd61af8059001e0944960837500ba016c19a801102ba043c021803f06fe0e241c7836b1502165a1c4c043008211ac566437580ba016c19a8011001e0574087803f008223f44a28563131624941ba831107120e1441f48cb91e2232c01788d891d72a6cbb848e58ec627e2470d0690a65237e3b2825691b3233c0ec88ec91930114020922521be1324918432186422712456c045008222a62ac90f324a2132492e43018e420c02447c045008617ecad5481b825e206a0e6c1cd116922164b1802f12cd220e022803f13b10c06021804106010c861e38a2c86030c84180486386fa147242bc04500861a34b1c4853808a00fc0208b4e90a3126c38f8a50908303e46bc815c889f113c4bf47978ab61e0e91d8bc48e1f1b7c18f804f05c5196e12c897108ed18be3448c068a3b02dc13e43998a3a2dc40ab865b0d762e341cc855d17462b1c572439987322f0499a851d2bfa2e643178bb327822e041e088408cb71474afe839917822e643178bb30ac214ec12693c117020f041da8553248918be1cc93e717810e6691d8b8d267a18bca648b81080a196c343855b0a3a2dc41b993590e1e2b9411f8399177216749378a0e873308fc34383730e4638943cb878307311c3e99e862f29922e0432d855d171a4d6449e870f1772531c34686050ee61f6428985928e1f10142ad851d16e20dcc2ce870f141d18be5c6851d16e20dcc99e8ba30b3e22d497f935b0c5e2e049af847d15ca08fca0f828126d21ad43468d868c5f196c28e8b7106e6167c458927b0c5e101428e8b7106e6167c387c8b50e1e2b92423c2a70e2a2fca421c11721d11e1653d8b870f091e4686e8e9502e23fa21f8c68d0f210ea61f883a8907f447c865818f1f4d20f600394349077175c2e546499b9a1922218c43115bd1e563ca84e727fd20e62a282569063179c9c8482598d2013ca154621805e04621c3c825070e0c1c3908620904b039418583270c431c94310481d81e64dda40dc21305d634ba407d5a3000e4a622eec99d0bb905d60ba800714611e862e983a68bb70b4c23b43d387ea37dc2ed83d28933001c24c422187fe17da0edc2210f41041e38695b281cf039c0ed82c3020d131e263920a8d8f1b1c7ad47f5810249723ecc1b7036a01d23e2c6ab0b3115062a0947887230d1c10142318a221c7c3e293b50da237443a782310d6a120c24284ce846314443e2874f04621c7c9da86d11ba20ccc4bc83908f9332a463d8b1d0e222ef23e2c6150c0227442ae87adacba0f422dac55b153910261bf83da84cb199423e87ad0e0210242cc80d704ca06d42da47ad88120994305847d0cca102c380839d0a66359c24b440984ca182c20447a7864e01040218a0684cb1e9c187962f08fa2ad462e86650882017c00a82652c520efa132c05b00ba017c13247a7ac5e11f455a8c5d0cca11042cc851b0a321e9c02e80152ad2099403347a7ac5e11f42cc851b0a32074455a8c5d0cca110406c8937045658a41df801b2a050e463a783910b311e5627e930882331aec08c82568b2f076448d44e192b6170a12bc79504ae30ec1aa825718760d5c4978aa9164e0dec12b8c3b1966156c055859717d658ec1be88f3104e0c9c6768353253e54145c9854f03a6157c2708f8f27ea0be22cbcb270476226ca4c859684af095c3cac7a719e1095e3ca8753125e095c5c982590f5a33bc300871d1ad91eb634087ad19c20dcc60388b124f63ba459347ad8f5a095c5c982590f771c7c003874a8f5b095c1958b928f2b33d412b835f1725165e6b08cee84af095c67085590e260a7459342d98d02009212bc37305b233bc39187a719e2095c67a963d005e1aec16082510f2a367c67642578f5a0b6467787a719e21a3439189cf139227343a9892f20c2165c3008ced145e32cc5548257117d1eb616c8cef0f4e33c438a870917d61aec19380072c191e9e3488ba71c2d1e9611f836f25664ad49ed47998c3e32543cc8b7904b25c5c3d247998c3e32543d3879918421c2442d8c728f4f00bc64947a59922187c64a802f0ece324a3ccc61f06ae325230fc7990f4a308430f875306aa2a443b08c93104e23ccb1d8c7d06a64b74ab38c8d252e0cf45bc47a58c3e1e643b08c932c762c4c63e883b19191e665ea87150f323084153952318e51e661aa8a9116262f543b18c9118e608eca4c889b191e07bc8598bd88c3f1d8c64840898eb6022405b43fba79611f49b486ff08123fec35a868d2b8e0fec00d861f00d64b023cbc68d26de315435747958d1a17ecb6147918cc64f2c9b486ff0b0210223b9c97913ed1dbe3b48c6e8e930dcc6cf46498c92215228bc2590e3e0caca1587490a2e1782122c2490489131e26484c724191d1e2878513124d1d0e1a994968e7757d46df4737816a0cfa38ccc4119ce2cac3898559197119e61a98ae286071b4c18141818e4209642e1866c829319e40c081488dcf5c1418346e18572011c04c827085eb0bd43a54089811211ea36eca6d14f10ac615885f28207040c5cb46dbaace0cfa36ac38120d11b3e38b8ba880431c3401044f397a2307220fc49b09061c9ca6a84f307a2046c20f46b386f63572356c21d273a0c6a352c96926a1090e2ac82428c9f09d439991708c93) (q (ReplayFast.packedGroup 6 0x13c401f8d3904ea0acc0b684b306b110f60228041021e13c42f644378022003ca79815d008a010408784f129b610dc2f684d7008a010408784f1087a111c8378ff520f241f4264854513f1111e21e8105021e011402084f106a607cc3b18940887b0114020810f09e2271c4d989d7110602ac48344378022003ca79815d26761b5c205804500b60164021801500ba017c2f285e30c6a17f429f96b486b3271c8c984c9215d043e087805b00be149c3bb851e821f043c26b840b00b601640228043001e00fc020805f2676532436f86d70a4617b41ac85e30e8a17f4183839d2bd2163469c82b302da42bc8c584b7129d0d6608794c900be016c29194db03e6004400794f302ba4cec249840b00b2005402e843d2bd20e941df866b088e5d4c21b8359138a26cc43a892a886f043c02f805b2992148ca6d8011001e53cc0ae84d7008a00fc020843710ee1b1c1a988f3129e04142a28940887b043c008800f29e6057426b840b0106016401f80410b1a31dc24f843d0d1e122221bc083008a00fc0208d391b52113a0f9c083008a27c44ee8d31137a289451a83c70a8a4942087c1f300b601640dc810f086e016c02f94cd0a4510de087800f002205741ab8301810648ec4ef8a3483e7016c008810d001e010401f8059014231da0b5c9ad01061d9c4d4410f80b60164022803f021e05ac0dc858d005e265c4d88537132505ae087800f00b2028402d8011007e010419f87770f3215641ba410f821e003c02c80a1008200fc19f877709ae17b40b5410f801e0164050805b008a0054020805f03721634b1283bb0bda329a041c059008a003c00a803f00be043c21b830104ca028422480830b12163422783bb1326329c21b8301046217b2041c011001e020c0ae856e81070c0400a805f086e09941dd93550ac611240878083008600fc1aa81f3070a0e341c788a7054a593c9d589010bce4c4c489456f802a017c21b830104ca0eec26b85630892003c02c80a1007e010433f8db503e212d4802818f1fe5158e21b830104621e9c224804500aa01044e389b313ae253c28ec3c721d1112621b830104ca020c2a28547132d0c061808385021d0c0628e8437021e0c042c4844901060114020837b0ec227cc2b1922f2446132486e4563810610dc02c810f00b60c042c5851d06f61d84344844913e6301c458927b1dd2262c02e805f0a8e26b429f96e28a3b1474041430181060c0428ec76112350c06007851d060114fe1aa97528a6f151422744498106003c3b0891b089214744e044498aba10de02d80590372043e04184490a7e15142a3843704ae265c0878c5c886f020c22485470a8a102c4cb43fb808a01048c990af23421a74424410f80b23924087954700b6017c9d2847d04ca5a4a1bac10d02d70044007815d007e010446282b302d60d1ca7c410f8892020c2b1810f06031d844e0410f8a6e15742b18083021e1d844f9410f80220c04007815d06a61c4c0088301001e14dc0ae80590a5600fc2b183fb18ba091c38184370d1a0e940aa805b00be043c1ba891b145202ac5de83c702da2cf21fdc0830a8e0fea2b1c0830a8e151429b8265132d14de041844908ab14fc41c444986020044007803f008210c60ae83918722070a1a2d1a1176e41e219ac1871ef50c0619a830101060d144ab843104ca1d844b1443186020d1401f8041010625242a38202868b0cd41a28041007e0cfc2a4866906ce011404080551402283c458927b170a25ec2af849b0e3e135c12b856f0f5d0d164298041007e0cfc041801500be080c2a284310e060d141df888f13ad10c6041803f0082080c2a38545067e157442980450c3e264c1e389d700aa0fee3b089ac86df0d541bf43358eca020a180c301066a4d421a2c55d138e0f1c4d94335860200fc02083450cd10c0619a8301007e0104334833f0a920dbc1bac76101050dbe1b388571452283c458927b1dd2246a180c041007e0cd40ab82e501061d4c348805b00221cac180810f06ca270c193829304a22b2c0f181770d5a06bc05f8f5e866b020c2b187610f4e262a041c08306ae020c1aa836f147a1c24041891f0d1223c40218013008201741bd833506fa215c15a830b0a6e28b43668727063e27e44a081e5180e22d49d5935b2d42288caee85e70642173219ac91f06f60dbc51e8689008a004c4b38335089227e460388b326c622544f2433592ce23c448f833514590dbe4788083123e01140218055104e28b44b38335a9322712041c083005e0dbc19a88f086df020c017898f02ae0a4c041802f123e011402a8a2d0d0a1c4448f898f0022003c0ae837506fe0c044a0829d004a15243bb89f88107020c4c7836f11e20fec1ae894087f728f438482a12a4627121bac043007e0104218436f81060cd648f888900b2003c12892c1131e08fc008803f008205740ab836f1dd2201497f89c50156507c72f8f6904aa0e147b08f5f05be29d4793408380b60164008800f007e0d7c087815d06c24b0419a885706ea165c47e898b085208ec1bd87090b3a25bc2ad80ab290e115445a808325fe1f94a0f896b05020fea2cbc597123623d415087092a46240a2cbc59707321a24384929d0ab624aa2cbc2a10b2e28a43889523138118863b486208b2f1c2414e85490fb50dd646788ed118e0a84384952311a50cd61b088cb06be) (ReplayFast.packedGroup 6 0x2e403b81410e4200bc39582b505ca1d3c834874b034a179c52886e329360b6c10085d5045201340228350809b559c5b280f3069614ac0ad847b0f9638b4011864b07460e94144804d05362e54929920f02062eac2828a048537287414d92f50fe204f483b429ba36a484c2bf9472809b47b48d891df208628740264289851247b47d091eb08a235f2144ce2f050600142d68813114a24343b58ac284530edc9a440d9904e23cc069837d056a036411486c9000e38e41a886472c09036603b88f301a6050441383270e420df415a80d906a25c7c3208205075a177436440d98e425aec71c805b11261d3c3a58a5105b620ca03bc32706fa23cc06982b501b238e400383552bee209cb1d92dd06a60c3c0a08721005e5aec9a08299064206942f380d1013602e494f88930d221caca7d88f70a5a13ac03b829b06f60a2458b8b1115b60cf452242898f96003414487dd0ff20be45258a4900090be604a87c31d0a0c74777429b86f62c8c5878b1f15ba34f452340779dfa48a420b8e891f6e01dc91040d986a20e3c74040d391e6209c193872106fa0e4c11282f901a61b2400380d90532267402a8ec681b3034c1be83270d92001c17c88f306a6209c1c982250536016c06c929f28de2ca214dc37d064e034c3648007104e0e4c112835525320a6a069c2f911e6034c00384dd0241034e193837d0726209c1aa82f90a4a089414d8721056a0c9c8348a51104e0df41c982f90a4a0b6c1aa80d311e60d4c94f9505005e02e4a4d80d90baa2ca439082b520d229441a5929f026641a4390872b05ca51bc26184ef0002176433a8413193a24a41438bcb021611bc01b818907ba452c026901688df0a1c5e5846f0215149614c835885f3209c193837d072623cc017835500d2051408d874f0b325c8417c86a106964f942af85751342235452687d28a3b051421b40b38a8a0414059400f801e210228bc00f0cb5145600787d88a17003c28b4245801e091226bc00f0dc1133e00787468043003c010441f801e107a260c00f0ee512a600786a48437003c10d4057801e015a1bbc00f06ed124e00784c0891f003c28543ad801e0eb2245c00f0a2912260078bd68903003c30641f9801e07e2238c00f0901074600781d08893003c6a84447801e12a20afc00f02bd0c3e007830e8887003c49f404b801e012a21ec00f0bf110de00788fa8863003cae743fb801e21ca1c3c00f25bd0dd600789a286b3003c2f041e1801e0782190c00f0d6d0ae600782b88603003c4ca428d801e263213cc00f130907ce007897883cb003c4b6416b801e11c2087c00f12c902860078960813f003c4a64083801e252a03ac00f269d017e007828c80bb003c49d405b801e24da02cc00f11390116007892c8087003c4934041801e248a011c00f004500fe0078074802b003c2674013a45212e48be40118ace0462007c00f0106004401785248023003c0408042801f016401f80450986004c008800f02ba010400a85988083016c02f84d70a462ca4a6d9546807f004c0218011001e00fc02080a10b0e043c02c815d0406079404f899880b3017c02d805900ba14fc087c01300b600440868011001e2ca4087815c81430c043d3872b008a004c008800f007e010405084d703ca1d8c44289e50cf6045c1bc84950f0e12cc4e192c31fd102860098011001e00fc0208431002600fc0208202808b011402180830aba0282087c03f00822ca41a383e0808b0114009805b00b2017402f84d716520d84ba940458022003c98c40158106016402f848b27961b4494240138086162c2c481ab0aba043c00984d700b20114007801500be0c0439587a702d607943b189e5110a150c4d881f308164a4c1df95e883e7045c02280410cf60c8444081671fd9079604189dd0a8a28d20b5c3010e56020c02c8045001e0054020805f02d639242f883bf252607943b189bd12be289408b851c83cb01140208321108622120b5c01500be05ac2258bfb2dc105ae041801500be0eec0b589a90ec626c20b5c1f302d6119c0f241f3808a01046af925283cb1d8c4e2416b89ae020c022803f008227744de895f1c6a045c68285a88027135c0418059001e004c00a805d00be00bc1af93e706c207941df862325821f340b581f30a86388471a86951272286419e88e883e7020c4ee876713c1043e04189f10ec627e4017876713e5028647289f080870114020810f09e2020c02d805900be010c0dc848f014207cc4d089e683e7155c2a689b68143016402f80830086123c02d81b9008a010408784f107f606c44f38387136d010e02d80590022003c01f804103e6028421e804306ea0cfa021c1f300be020c02c848b087a0d641c3810f008600fc0208385119210dc7ad90c104f2240a21bc10f008a00fc0cd8442870f043c0228011001e00fc020924d0d8e132408b8fcb0156063c0cd9131119205741be88f886b310f402f808300b207cc24580450082043c278803f133626d44f884671fa202ac48541f3808a010408784f10106004400794f302ba10dc1ab81f313f227cc3b689f083e74cec36f86d729e60554008800f02ba10dc21e835906ae111c0228041021e13c41c389df03e50e1e0d58083008a010c020805d00be17942f18677070e043c45688810a8a259a223c08313ca27743b689e086b3135c0228041021e))) (q (ReplayFast.packedGroup 6 0x30c096853707d2031e46691d5223102c629c8ec90a723b64058402d83660e042e280e90102031c016853902c201a487f88e101010586970874a81d3155c29c95671981031e2ab85390dae06cc36684b90b8a33042658080805b171429c814b009e00b41fe8430805b14e42ab804f02961714016816109c60fca016c5570a72169c0d9804f0d9a12e42ba85c5193200b426184cd0abe370a016cb2102ea16741f1844b005a04bc0748039009e05ec7608735018e1e6440d827b09be16946e185972a9117162ab85390b8a18e49e785990b4e14ca0b0d19102c23c3a2e2c557279e166429c85a70a6618fc04445bb8296588a2cbc219043a165c4378caa8b53475c37c90dd05d647f22d2c79f22a916768c481611e0d06ce2ab81b30a71165e8a681611da115d674e8161215906ceab381b289ef14bc36b84f68adf17145aa80048ac710042fb45578a7214fe06890ff2bcd14e6a458b288a6f4f3c89944f5875e07ac9f3836489bb42e48e384c92385012600b804887ef0fdc1dd44b985ee2bda235c22f0b765852234c4d92bb910c628f871f0a4d0b4e0b88414830b03bc0c282d308d210c475b446981de2bdc16984690306084c0768a5702ba021473444699d2a10c61098a5686870d0c218818703163a54a5c8f4e886324c4a5c8efe868745fc8518eb7033a52e47bd431989e21e62169c0ef15ee06141698039004e1cacacb83430006459c097957d22f610c4089884d269a045c3fd954b05820c62089c21902264512218c0bb018e3decb1391788687009c0b781c32c4e48a4abe959723fa06bc395922f07d2552c16082df16d608648de42d3a14605bc86e421386a6552a103c35325a50616a8380ee821b47fc0ce8fa681df0464086802f01de0694893410d81de04640869567038d043687e81ad035e1cac334908b29723a9c12980272eba0d0c103810d07b24f3c2d2818507d22552103c21d0432084c234910d10de4442086c03925ea2dac08b82c1109a525c4aa40ef81de10c41298af7021a3baa089c21d0426456c4379152821b10c40778253023201a457b806b02ae14e408681130e3a00741958353040e0d0c2358bc682cb1b64169862a81df10c408c802f01de559ca468141037203440d280ad097248ca077c72b01de0344b9781b917ee586c09493cf18ca137401c81651cf63b9c77d802907d20e3c76d821d019a13d43f841658072009c0b280c720b641241c783e9207a4f0c10e84f5822e213226ecfe902ca3a52077c0ef02d20642265c71f0abd03be0778e948863132c06b811927a64d04724891508622382265d4b9038e2bdc6c286688973065c79981651cd11146228819703263d3a228cf69033a422a056c0ad165106561bc837b15e102b69e99341023200bc003838d071e069425c84eb2d7625d406b844d087e36d470c867f1986382c50e8277032a114410e813d015a3ab225cc119005e06940c84499823200bc59f4489a50a5ad4274864488f7128c011446fa92e555c2cc445f83f6072222ed4bd0b2a250c3c7885487e31dac12b41db83b6117c100c1db04020d7c237420195b208042a48afd15fe076c23781db08ba2c04280849527ce0d845828a430ece4c8c584842907e24ac457d446f8ec22c32100c46f04022c32237cad90fb64f041b08aff2a9659b457d8c0f148511760ed845d08bf1da4581445d88ba0804586971704b22b649f38b0515fe0d8452192b129922bea22ec1db0ece2c22100c76103b72c2c22e8aff08de2c241188b01092a15641878afd1ade11ec5748327040210a41e393dd0b3e0d9c22f81db072511ee172878706fe13ec22f446f805e1d8c586445f861e057c2cc445d961600bc5868765160507960ad81e4879309840fb436daace013c089811109ea01c4a05433d9b9a1b6c42a431b8d9a57ca0e3c1c70ef628ca17cd22b097245fa178c223145508a639385ea827701543b18767191200bc64340558452307c09d835f16ee0a8402a8c83005e321c385952318e108a61ab813b991204ec114428981561a142ac83c70f02117422f85e708c218c4a1086b4827704ec1448c1f009a2f4c5888c85046231f402a8c83120a31c2144c13b190a08c463e805519060dcc2ac8a0f116249ec7748b108277237c6444055990a0a2409d8b7716220154643870909861bac34685c905f2320417885e718e20dec344855b0156521c45a93ab1056519c547966b08c220b422e8629079216b2178c055190e1c2417842f980aa321c38485fb05e33894638413b80aa321c09d8c7d06c22a3c638868705460d5c60f429b80c61a34244806b0981018e346848300c50a26642828906be3222144c05504531d846434055845201540268c1e845342cc300868d03de28bc5478bd3162208ec44d8c70844b0c3c35a859903b70a6414b805a80ab284464480552b7a4d5464086ed0b3642cc0f786010d1a28bc547823d0eca095c1188c7d04022f4c1b681db16210806187860113f60c9c364808300b216520edc6890e26217c6ad82f11012132c9d0410394de076455740e1813614b206cc9ed1395034e275855e80ef2e7464e810b0636076c3fd404d91e6209c193837d06aa013403b8393044a1474070407781be050411086c907fa163424c404d81a603640db880f064e0df406980d901ba0d5441381b706a6541447980d701a2) (q (ReplayFast.packedGroup 6 0x95c32a815706ce1514a19935327f90166333832700b21d3c30b90692c1a032cb1d8087009a1c8418782650131016606580b7010e0134193872101a6199c023901f03b601cc00380d90a360164763824080b3032c0698073016e011c0438667203e01340ed800701b2016c05c80590d6a026c740826d04ca0944390804f019258ec348832705ca1cac1c283c3014103665708b3905b22cc2069c0cb009a0ff2065c25929a2032a05bc04d005e02dc023828906c902deb1d8087005e02dc06c86010d1a2a24b5280d30eca2d0c5298b2f163a1f0459240b78ac202741b380870cce407c3b280b6813b021c333901f064e02741c940d9809a032c1fe40d3805e1d9457340cb907a0fe205bc02f016e0d7457340b7805e01340ed8aa1168d02763338087064e01cc04e4047864e021c333901f00e6011c1878385013b09040a087211d8e06e43dd80d7038a04b2023c28900e6021c333901f04a20134193963b0e420b94348872b0726011c1188265013a013c02c805b2dd209b4740809b0d6a02e4050c34b09ae12fc24b89ab060e128c10280d9003202dc0f186ad02ed02763338087008e09941448073064e407c026963b0e421d3c83480998b32164c34f84852bfa168404c80012e4a4bb4503929f1651026632382490141011e1448073010e0c9c1c98667203e0134b1d804720d20264010852f075e07a41028a072a9e03cc122972481330c9c0238073010e032c04c80d3013a157a124c53301e6091204ec64720d21c8408d811d06ee091447b83a281330c9c0238289010e01cc065929f07260bec3a7906904220134b1d87210abe046c275811d06b209240f4972501b6027404c809b11ee0e8c011424983920ebc1358b2881971d3c30a8667203e281c10282e10abd011e003855f064e0a240398087009a199c80f80070192147c0a287212c7600840508047060e08141d7880f0e6d011e02380cb1ace5c92050d2db04920ae41834073864e021c039806b00de185c05097111536001c28f80830a590b864c38d0085130cac12c808706a60a2435a93b10e9e021c1bf839302be331a144c3530c0220f41fc808706560dfc1c9830f05121a241a9835d0bce182c300883d07f2021c195837f07260c3c017837108520db41708bff054629da1b6c37118120db469944298b561d94473825685c3180440886890bce10a443082e11a3e217c2a5929a88531a24434931724f622cc42f920514250fe619582590e420ab421484e10dcd0bbe177922b0ad6489a177c57f0ada48c2144c43105120bbc3b28bc72e96021c45a88b126b64d1417086b50e9e0cac198833316d211c49eb8c2285df1a24218828906fe39d4043802f18b62f3c0d883f9116a22cc9ad939705c21ad43a7830d06560ccc5b9961d053e456c17793cf1d6910c6144837f1cea00bc00393ff0862316c5e78c510362045ca4990a288630a2473a837f000e4ffc22a8765178e311c08b90dc88531c844124289ac7600bc1bd86890512314c21884290e22316c12b854508961d7c245c55b185d112e4589345121910c6b1d80870c021a3454492612d4a095c9518b6885131d9414483270e42021c0178c2d086210a4300868d2c1a1ad45449261188a013c5b98a8b0bde303a218c02f0aa60dec50788b51056505461b42898aa606c41bd83270e42021c0178665203e10a450788b5116e4bfc415935b0f661d9461b80ab0512069c62881150936001c418874e87f3154c956436d854e1f3a1a5c4a107450b862f386011a1d086e3698aa481cf04bc073420d822a131a0b2c02d1b69048e3698164821f01040f240cb8dbe086a02ec06d00e60172029c0cb00a503d605f887e810f0d2c1c5808705c20a5c149802f07060db4087851d106a0514021852502460fe4106801d01ea4d540f38632821f0db41c7810f07060f84087836d05320e3c9f18b28821f0e0c1a5838f07160a4c6b48d47102e1efc33282970086043c1fc8ffb2a350db61a582970716052c292810f15362ad4abe853286970e3c14c829705c20e2c1a5874f07061a8435586a70bb20db45398581030a24a21b6c38f07161d3c35585d90d4e1a8414c829705c20d2c1c18581032a061463c434b80b61f143a740878716021a056ce7512b9021e14b829909161c7c839850b05c20a4c3a7960d0d421a9c043874f2e6a084462c83fd0696175c0e48040810f00bc14982990a160d941c182970532122c3a786ab0d42583410890690e3e142c118829306a205d49a4838f010e0db42c180ac85c30e0cb1d82e1009a0a4c1fec02f06c90fee332844087e708fc1b88a3687d71da43ff43e38eca1dba197c9090741093e127832f18110f4e1b9837b03b5043e08784370e9d0c0e3b587631a650b9e73182e7206e0bac7f442e785d20b9c7f141b38df216a20bac5bf0c3505861fd810f0b1d04b6366830281d33bfc734819d1d29031e0168190818718443a7402da97214e429f802c81631ccc427402d805a14e4ab390951d5a441c05882c105be0b5c8879121018e33dc17293cf22660864061812d0072009cac383e9226e013c10c80c3025a00e4013958707ba0fac897913b09c60f4a063c02d0a7202c416b912105be443c1608ead2ace444c0749137009e42541759107018604b49e79133018e0f741f1912f225a138c98d40e9a12a444c1758ead220e) (ReplayFast.packedGroup 6 0x43486540ffa13603fc45a8a0f0202347a07fd3ab26b6173c69f8d03262632a2041c03915d5005600a8601010e037407f960c802b5d1400a80831a061a0406e823119d61c5c132813b0e56158465d8405078e155408185e70c1649cc1d38781085e33f4434841d0842118c42e92010b5a16c435e86f50432213c4514103844a0374ba28231002a020c6758d030e2e099409d8461197610141e386830aaa1b3c22c85e7105220ac3a7821b26c64c5c45a84fb10f2285c26981ef06ce0bb4a598bf4810709940694015ae8a0994118830f008e037400a80830bce180401d92968203167c22d40158b2600542ca40dd861e08c4199833101ba07ccae1859881ff1ad4b8888ea807715142a18be118f600ec65440e181c212bc06c40e78e2a289c95640e1a1ae3ec40c1917481bf2f9c5de8af881bb0ccc0f9822481b32aec86d40d59cd23a540c18eb6802b12142c380870a360d64b8885190a5a005454d40d38a8e151409d40c183a2498205cd17b214613248bb40b7836a06dc1c784810d690286337806d08f24b0400d80a1110d02d6386840b2d6902861af93e719fe024204ec00906be4f9c09d94db0cde1d6436893c108164a14126809d2d6a0d5c386409d801204ec33787590da24a1404e83612cf50276004813b0cde1d64368928500fe02741af94db278209342ae93e701221c04612956925820d6c386409d86be002409d94db278219bc3ac86d1250a032c3e683612bed00261b080088123166408c824d0acd00261ab800880ef4f9cba286630141012674e818302f639acb138eac801300240d881ab08260d7c9f3802f023257f41e080910b32164c4df962d00ee4a7caa581110092003203bd5fd035e06b40d5887b16ce589c29582870312060c494838307022e7c64e821d012651bc29080f3299e2e94172815d011613645ce873100ed024e22b8be8812306ac209949700c221ec0498091105e02742c393e317960a1c0c18be9083a206204ec59518ee02668d480851b4102460d593a50aba43fc0488942812706ac612855d0b2a250c06a809183160a1a030d66d014e5334612400d8356080c0b1806080130d5c048802f06be00242a193e7001a310c5578399047233ea006c767172e2ab467c87491881002601780910a8614f4209835f27ce198cb8b835701421b4412b95fd0782024c0048953137e120c1e7966f001a026404a842b13c5026675f8ebb09923a3494f8b291ce613d42d98af3193a1ccc1cc400d987232c442d8b9080130d7c048835727ce104c017866301425c5c36885430a7a095cafe83c101260e3c1c68385036a0a6c004858b0f6a1f6c41983b72c4e13d418d8e75001a02547388ef71cd2556477f400d820629f2004c6630122150c29e971704ae06d414d835f2aae4f9c01780b7070a0e341c783570826028436895fd0782024c371858f0136002435a800d1d5e108c2a4855d016a580c33b85e726660c6c73a89ff142622d49d58099084e025421285ad0009026673d85c12922039c76540938a8614f412b841301260e3ca52858901c1024ea4b85430a7a095c4a98b29090a161cb1383af093e0c042da80f3012a5a72048c099012202749f38095000a024c047802708260d7c017838f01721a441c683852aae01640b2843f1c16113425581f1006e087413b89e3155e0ec418a40b981720302065c58b04990306556802f0ece2aba05cd3e7000a104c1af83b52aae07c41cd958f0a6502761ab809127ce0d7c1d781eb08261c341e0802f2e66026404a808f071a0e1404e80c10eb218e49d28e39019614b436f86d7060a02e2065c58b07a60192060c385071a4f9c1af81eb2e661b3436880c10b1615740328e390636101a060c52d060210440798a41017339d42f48a54813b4f9c1af84130e1a0f041d7802f049a4d0408c8419013a1b34368852d0602104407989470612349c2a687f4813b104cb8b84910aa6329a048c3570132023c1af8091005a2ca494f820281230d7c01793e701320254002808f08261c341d781eb229a0f043bc91890ea20ec41da83ab2c62458410b80950122024c01389e32a96235c0e7901901fe040204cc413013a0264760966d02ae441a04cd48f01a60d7c19b802f291e02e478980cb01b21574afe85891e320fa42b093e7075e5ccca7b8e3903d63a145b28e6b157a3b441e08037018202641c784b51dc21a6c10b878d0f1611d43ee868705460a2a06cd48f1e3e0e143ae8efc81a7055c75640cb849a1f4408c40b9a91e0d7c9f380df01964f4c5fb972f03da3bbc74280b91da1032e0da948f0b1a3c642b093e70ea60e3c77080cb1e421cbc0ef86970eea016445d838d0d8202644258eef1d0a12d428640cb86be4f9c99984931da21b0477780b91d090276209835f27ce034c04e80d9291e0e3c770802f0d2e1a6c7908f1309263bbcb5c961d0b1a162c78c83571e3e1ccc4b986c10732303c62140b9819658742c680b881b33b04b16972b0d364662069d3e708265d1433180a11d820d5c1c283d31df9032e0a6814f1dde02e678c873305860e6205bc06d00d6037c06e873c814358b4b4180a72e321ad4036806b0e5902761ab835f27ce2a1c5b78d6318bd02668c4948f1e0d01ce53980ee80b349ccb7586b4808f032c026802f06ca0164026804703b6032c05b963b005e2cdc04e8b3f15c2))))) (q (q (q (ReplayFast.packedGroup 6 0x198c36580912cba5d142c6838d071e002420f8020801301dc1af954b2e2e1b4c3668e3906ae0e141828009013a041494a86dd0f32156473e40918b2a163c04d8ab5029e0582030c02f2e8a198c9f3855d012201842cc8c0d00362d42030c0b506c21574048800902760ac43cc81052e2e1b4c366866306be555c2c480a106ae0e1400d81b50a0201841d7905b01360a6cb01874d1ce902461588361016a4f9c004855d2dd6162c2c3848500ee04ec3cc810501222ca40bd852b27c60a1c59486630312060c4948093070203cc050883b0d3e39fa048c13b06be552c3c485010141013e21196b1240d00be9f380b506c20ac401780a10012013c0308155027604141ab82b680c300241af94cd0fb604ecaab87990b120414280900320ee05a44fa404f80120284017835f06ae04ec16794cd0ffa1e6428080611652013c3c4406180c258b404842cf827604140aa82b7839a30a454b888d19410ac61b080b501421c241af8357001229645b096cd16e902d61ab83610cde102c16794c929b64f9c05a967b2bea57dc157cc250b3108dea66855d0393072418a417b82f630548c384b3202108ae1d383d509061ad20e6c7630ece028466f8767014208ac3b182af29da1d9c0508763046e31bc1aa82e1169a0dec0e6862e846f1c4c3b380a10ab619ec94e802505c20d741cc422b8ece02843b1822b18de19ec157823705c20d941518d2504ef168c01042378ece02843b1822b18de055c348867d0ca208dc1b9867b06ba0e649fe880911721d7c35f878307e62d3211bc0a10f2d08ae3b380a10d221e5c3b380a10d2219f41aa82e1012a0d4c1cc8763055e08ac692855d004212a447788972cda1f5a115c76701421a4433e835505c21d8c33d822b180e22d49e29495169908ae3b380a10ec60f5a0fed3f5005907669fa83471ef5072636f82b701f20c020bdcc15095e12dc80b402180421574a66833106b5023e2ae92e9004215742c9815900424ddc1ad402184ee157424d85110a1e008419b8357011e1c8c02794cd066205640ad84f913120aec2be870503920e3c28a838d0bfe07f40ee8236811f533404784e70aba00841ab83370a2209dca64849b2afa05649d28301039216341c795c106a60e3404d817902f633320e4c55d299216543c781c902f2250a047d4cd0aba126c19884f90a1e1eb2010c55d0042143c24d808f299a0cc427c83d103b2144c199829a83b353242888277074217cc0ec82dd24760024636408f811e0dfc73a851104ee1574a64822b099e0e4c2c6809b274908ae1d082b10be6076416e81790a8648ca047ce752eba0e341c084e712520e341c0855d011e0d0a0e4c483090a4e9431f86470c721574b2e849b06b6144c0f9822b03921b642d787b509f108ae31f864703925c441108e1c8393111c57a822b0bbe1b640e44187830e3992199c639274909de199835b06da5334a6483592b820ccca57855d0b1a4e9461e94f706ee1a4413b867c86ef1a440048ca70f06119c876819d1f9d0db619994af0d220db41b8c09d11dd0db6a64855d06660d6c1ac86911b52144c28794cd2a0e4e9404686472cba5704a578543071e003c0db85151892158c11781c9021e13cc1bf8e750ab6333a1adc55d2cba126c54f84f10f6a163a1acd4cd06661a442ae94c90b2655f41ac878f086631da1acc55d0b290cce348855d2992533440e957f13d24c1a198c81d2afe164a184c2a501ca0c2218ac7270af90c260d98aec841b083490590d5098a433217dcaef03060e5a17cc193032e3d620fbc1f70f1d0bb60168f8483c3078429842e18ec62b5216cc05b0b250ae626d8228856709642ed4299864e3e4214bc53d0a7604ea148d333277a1aba144c621014109de3b380a084db555c1484249815630d2050c24906ae00bc1af866f27824f2c1b086d10dfe4a1412680b52bee0282124c357049200bc0048c2a84930924017836100122a62124c009005e04ec9f38ca304920d7c1cc4249820a26ba111cfaf1e7e0b0c7cb41e7837e088cb828d3503cd09063d18c10847314442c942319fe6060c79e42258e72013a024c0491d81086610c87330e5e3bca10cceed0e623c72102c5730966095a0ccc451033e06840cc8f4283e306840cf8f5883d73dc40ce909483d339ac3268fce827b04f409a907683bf48cc0ce8fb683a3162cb0e41cfa1e647741759216838b034c84d417b885a48ec5df414dad3e23447928187056504fe69187651a190426161825514c9010e33284448027004c17c85650ad245e200dc087071e04241c180430102133c8ea801b029656bc61f401b871e010c084801b23aa0e0c32b8b28808747540848297027e052c2d38043086e100455a852c827f006c1c1829305320e3c14389290342127a00dc29905265a0c960840d2c3e14c414c82932d064b0420686650706587c1c78297021204fc0e380170032006c1c580870102161cac584412ad2531410280e503f239d209fc14b0f8d042614b838f010e0534040859903e60a4c354847d2c5a1a8c0e2817b021204fc9e7838306a6172c33441c5871e2ca41c5815301e614ac41d417b871e021c0a680810b324a7c9e7954b10c90536043838f0b260042096d1d5070605fa088d1d502fd043604383928207541c9668cd281434f2c36883570cde4f9c9428cb52bfa02d405083be8203) (q (ReplayFast.packedGroup 6 0x2f0c28c805b0bce0b846e586090c261cfcab48097060205744f686df18d6329c183813b00761e62169c2d307560e5c198836d0e2621dc3438105253a0fe41ae834085a715146208cb7293e2caa163cd31039a14640e2933b01f605744f68c6a833306dc29785311bbe1b4436b8e49094e05c633883850331042628894c908e2150c1b8401f82120084084850f0a2a16241c6837d056a1c9c2468305003e136c1804109870a0d540db8171056a1cec0b8804d070a0e341898353071e0d5419b81b70b1216340a780451c7203942b195050d6a312417685f31582333439891cb210204247914171870a0c4c2c4858d071e0e34a4682c705f2333c66682d30d6a2f0c1d082e921e63a7c0b88ff485a716241c280452cba0b4a17cc589071e16341898385058e0114b2e833705da0b4e169810e85db1ad4624817885a706dc0a784010bee1454117824a858f0e141aa81b72bea0112074c2d301d10afe40c8425083a3a62071c01b036a038c35a42ab951a589c05e428d851a119210dc2110802086a0efc1df21b90a3e6a3828f04b20e3c1c189a108620474aa589430eba24a2147c38f0b250a363b5846683d70a3c17c81ea832f0a348838f85032e468a146ce4d057d09f615582ad063e0c14ab3835d25ba3042121c40b2bfa1c8419397550d92166483482110df60ffc23f84888347045c2a681a283b3451485b81831f1d018612180610d2207640d681af003609f462783d506e633140ab8405166a112c0fe8ee9108e3edc7d08809070222ac45c8fad117e1ab435c93ea84fb07640d584490d760d4c13e85930c9253f422e427d998a06ac22486bb06a60e6400d868704fa1e6423e93692c5e5b8c38183550b321a343d08b35297216ec55c8d1d06f652645fe837d1116105a13ec1ab080a104c2a393d7113e49a49568bfd06aa0df455c809f008a0e4c04a971b0b664c7477e41d9966a0a34662844b293e313c1bd827d03b2192213ed48b070a09f2146cb3506f63314225949f189e0b1c02281550a5607645de96050e0e30041c6831b05190b1ea4f8c4f06f610141be8bfd180250c45de88b3116e05543f387b3034e0d541c2835315720bb41cc86e50476059c14f889b05d60b1a1eac4050a8a33a20e3c1c72cf631e21dfc58f1152120c1ea43b1876a0efc1d88905080d112e59a80ab1989080e3ad93f506a1047601682031651007e00f8017023a290220fd0ed1232439a189c313036e4a6219ac76b0eca0dda189c5a72c361624a83852e859f067419a4201842a559c49840e786fe008407380210a921d846008e7508ae112c1899487092a1404458878724f6593420f40e7980239d42a480e7059e0a7422b40e7980215241008bcd189e35bca43829f022e1254459878701ce38c46dd8af708e90b3e600829d059e2cd2101d567040510b62168cca854f0db415383a288f711ec28b4475896612c42528d9d2725075e0698064801300240eb430380120c0a09fc009027d11c6004867c838b00240e240ff801203fa01dc0090075037e00480de88cf002467143e380120f8a197c009065d119600488c087d700241f5446380121e0a230c0090f91117e004909a84c70024131445b8012243a127c009049d1166004846488af00245ed4455801239e2228c0091a41112e0048c328893002440a444780123462222c0090a0d1106004860e887f0024374443780121ea2219c0090d1510c600488d4885f002432f433980120ce2216c0091af910ae0048e2e88530024484442780121122211c009252d0c4e004831288430024696441f80122f3a208c00915a910360048cae880f002466f4405801234921fec0091a6d0fe60048bbe87e7002459743e980122eba1f3c00915f10f5e0048c5a8787002468843bf8012352a1dac00918350ec60048b4c8757002469143a3801230621cdc0091a850e5e0048cdc86ef00245a5436d801231b21b2c0091a910d86004836486bf002463d4359801232b21abc00915850d060048ad28677002433a433380123422198c0091a0d0c660048cea862b002438241f983f20c5491084b320a90c5625a84af20b907e6436922e808b0114b8f81f906a2103c20882bd857a008a17dc20d06310b860a7856285bb087410b91b6859f1bbc1678911054e15140ab8c611162167c5f242cf8ec21bbc24a871312221514953423780120e6411b876116e508de00483990ec22d7a048c00900424e94b2e823701225c44382841f090a144c2404169a10605a474640a98152194c41142cd9f0a080c7b8956719a90b267af81691cc10abe157816d1d510adea7b802c856300b410142af9e52058c793429b9ad605b40b78e82826304c4284879d0b790a462c8965d083d0a260048e8e834b00240d241d389fa48520e4c2cd042100be0a2802e831352d432140c18d1a00fc30280c082c31c8412c85a309c219b2005c00b068102d615083730675002e0e986590dea08f4150880510064eac9e287e724ea415c58d800b05920f9c10e87f08143041412b400980120a2204ec79503924852049c2fb21423de40cd916680ef036c1574061839a17ca017d3ff0e42170a004c02f00c21f6c33186cb0122589c9f3835f06c218fc148954b016a5974b8b82b10012164c049882f00ee31da049c4110c8e1b4c010851303e627ec9478e11023a117c01140098fb6) (ReplayFast.packedGroup 6 0x1f9c37d835d2eaa2eac27d82a101664fbc1d281cb1f15061e0c2835518ad061659d806b157e19744739647113e49a40bc8185268630120c2c06b157e19744738c57009a04620c0c54500d5059691d806a822b1d94035c06b0ab60e5a035c06b030a04540c083970aba0ddc9fa837b01560ff40b2837d086e3eda0c2c06b022a0e5c1d08715030205542ae83fd03622ef41bb418180d604541cb855d07fa0604022902911b6100c22c837d07421c54359837683030ddc0358115072e15741fe81659aee0db208ac06b09360e5c34381150742008495683fd116a20ac0b2853508160d64a0a837682cb0ddc0aa806b022a00841fe83a10e2a0e5c0d88bbc822b0e5c1bb811506da12a40ad8862822b0e5c1bb80ab00d6168c1fc82a1022a055c11f837b17e64adc38487f2822b01ac2d183f9072e0ddc055849b07fa045429a815503621e9208ac6390c7e102c243808908b23f42035c3770d120eac2ac871306f61d7c45a92ff00d607bc08a836d06aa0d0411d827f01560e5a08ac3770d120eac2ac8713055102be51c88b080d70eac2ac83ab0e260ddc0b283a3030e17240c283f9053a521c1bd836d116a22cc1aa882703024eac3f39363068217cc36696a1073605941d1837700d60d5441385f306fa02bc072830d06464b341c681150cd659b463c411587f217cc375927103960b2c0828330815f04541d5406b904e0ad41aa837d2e3e4d4431d86412ce601ac1918dbf015e0394ad7838904a506161d5871306ee521c1a988b106da49ec0c2418782ca0e8c1b2872507561c4c1bb9487116249ec0c0836d030a05941d183650e4a06041b6837707561c4c14e83f883030ddc1d58713290e22cc9b1816507460df415a8827061617cc08ac115030106161ae9283068105961d5871b05ca15641bc8377290e22c493d816506da0a9c400416586a606141d583f9066212540b28376830b0eac2f983770ab21c6ca4388b3022e4d8c0c0c4d10661059614f8559022e1c6c172948711664e5c9b18c63114213541cd86c506c9039e073800882bb42a416290a7086a3d1209fcfab219e060c8b54125974a19cc3db824282470fbc5be964282131d8c3b583c280f701ec1b9837b06f2116c0848047032901ee1bd845b06e60de41bd8109008e01ea084c32f009a033207bc20905e23042077c1a501de06e40a0802d03d503be97480d7070a069407b95af01dd03de06881a503d503be0b2867103421132043c0f70a5d00be12c883d005e514a03ec08700fa0e0c1c7808100360334026832f06f2042407781852e6e31e2084c01b00fa020404380cd009a0cbc1bc8383071e1dac0d8843722f903360cc876b0eca0db2043c07d019a04941b9807d0a920e2c1c1838f0502021c091810d02120a3441e8157250605844038809065e1ecc45c92ad0cf60ff409f81b10345042611e83732e5a201440493c51172415c50781090ed60c0c510842082130424510839a8247020403e4087824a048c04382930821048e096835d024504b61ab876b0681048e14683730502593440292ff02461dac19a823f283e0e5a091c373093208fc091412586e60e2c1c1838f05021d943b186bb021a2cec774823f100a4bfc091d41f085904463b086c2819b1cac040407d803605741c1838f00fa03343f48111105e064ca3740cd82ba01f4091838f27fe04944dc89a080fb048c0ae838b07060e3c3f48149019a539c336821100fa53f414693e522e2053449a82c30ae21f8a066c32f019a06c48578cbf05121dc409f4123803604b40ae8383071e048c090946f065a05fa091c12d07060e3c0a487e92e6e048c0c08343042a061c85193e5059d060609683830fd205741c58181032a0134a73821b084d06061a9818114e5048e1c5838302464b4ca73835314e60612096c12d028a052c00d8257071e0e0c0a4825b27ca0d740a681050519066656783d6825b006c3f4838b071e0e0c0ae812d032614840a98185042629ca0c9c38b04221d3c1c78383021a01a4038804d06525d54a7386fb01e654442ea825b2b5a0972096c38f0259057600d87e909360e2c1c1838f021a20f438f80070f7613bc3a786fb07ea08cc30e82db0ba60f34a85828f08164ba412e81c106c2092c0f2414f812e007c0038418826b237c1984109941e1f7a083c2bf083d03361978117088d025e00f949280f71d941f3405b871e431c7d1819b070a479201dc86b2411007e04b810700b634c404b81090076007c39f802f036e0b8402d8519020e16241c6814f039e0e841c2807a803f057402d8109020e00ec00f8097062616242c6838d019a1c84698875506fe48ca066c72b1aea34c492b921720fa033409a838506c248cc128875505ca1ab20aec38f0076025c2c491f500b6041c698405b836e042402d872b0076025c18985890b1a0e3c1c6814f184e0b846e5873f045e129c0ae91f5218a064c0ce911929ee3e820aec69b21da47148ed920f172a04bc17581bd03ea0a0c0ea41098076025c083814f0b1a54242c4815d29ee04220aec02d0213113c2314107812e0e3c0a7830f0192148a04bc589071e1444048803b0a22073400f85890b1a0adc231844f077213941c281de807716241c7814f00760c3c06480910a4500ee00f858902120c4c1c7858d033253dc08395fd1c720ebc0db838d029e06ac16382d3039a))) (q (ReplayFast.packedGroup 6 0x7340ed837f007a0b9405680bf055e0b32056c21d275e1ab407587330e62490a033c0a9297203440568669000e15741b080a904ce03442cc8067028a026cb0140ad815252e4068836104ce001c2ae85610702166403382090136066406487a106fe14cc023846f0da21b5c29189d5193e0ef40e98129043a270c1588073805205b40b382af117a4402033c3610152099c0688a3f253e2662003c0a906c20344003929f00e6020413394b90cd22664033407381520d84130826f00e5001e054836104c209bc00380738c8618fc8144007810203440b5855f008e01cc003837f015905ae1b080a904ce034451f40a981a22ca4068929f05621fbc19f8669001a0e041c1816905922b5c0f180bd02ee04bc0c7821d1d42009cafe816b0ac2157423785872b921e249fd80a90e66238a0b5c3b30325039e07393fb11c602a2073d31b2b921f541ca8425095e0f944054073808e019c03940d182d603440738dde82d7039c0b580e70a5e4ba429894f30da21b5c07795570c72191c31f84a70b1e190c0f581c50ce105ae00f80ee81cf05ac1c280e7036e0e3c2c58589071a064468990ff02e506460b58361070a039c0db838f0aba162c2c4929f291a537cb028bad003a18e43238e4904e2073403c975481cf0e3c2ae858b071a08ec05b809b0332522c29996050dbe1b5c1ce8191060a085406980e7046d05ae1268385032e011c73a83610abe1c7c31b81a502d609ac226416b834a522c0b58141032105ae9a093d3071e58740b5827f054d065e126838526824f4c1c7855f04ba522c38f8d130c6e05040b5807b19a105ce29990690399055e00583d682a30454136897729e60cf4a6681c5032d04569748a4d067902d63b2800a80cf011c1bf400b82a205cc00580cd022202d43f580470f562f1c12b8c2f0a8a4fbca1881cb1162019c9a2890d18a502d60238bc711725d2a005c15102e6055c37883730ec604443b080b5101222ac45c93d7141e0b1438a8115037206f40e78c97133e002c5494115808e045460142c58ebe189441c875682e72da40ab828d0222011c5ab884715c1054641c848b02a2156c5c4415182ae046412b810502e606ac0c693fd100620243f388ab11860544186804706fe04320c4c2390399038e59483c904de062202ac0e300a904b6348812c824b1a44092429185220152066c6910199006e00d8054857f0fec02a42bd877e015208ac11500a9024604880548183030402a422b8456015200ac01500a9037606e80548087010c02a417982f201520f3c1e700a90436086805480b3016402a4047808e015205bc0b700a90aeeb728054855311a402a428d8d220a32031c06300a90a9eb928054815f02bc02a429f8d220ea2132c26500a90a763488ba48537142c02a429789820152149cc5d00a90a3e26c8054851311b402a427f9d020152105c20b00a909763488e1484b7579402a4253956a01520bac17500a909265c180548487120402a423f945e015204dc09b00a903260648054847b1a4412d415f82be015211dc30f00a908ceb88805480cf019c02a421b86ea015210ac70300a9084e190805483e707cc02a4209acd601520fec50300a907d6305805483cb181402a41e18c0601520edc69f00a907563468054839f199c02a41bd8cca01520dcc66100a906a6348868e834f11f402a41a3890a01520cfc48300a90676348833a83331ad402a418580360612047c04d011d065615d82bc83270a5c21840f190b203c20c3c31d0f7a1e4a0c2c1cd00a9060614d8d5882f30c3c2cc4165833e0b3a09cc1e10a5d04d636b870e822b006c80f40af803658ba029c40f069501460288052815704e464d406b8aba08e202ac055015e04d408a8ce706f2045c0358353172e1bc40578355155a0cdc0bc806b196e167c59588b1116e02ac9a287b327d6069c0b181a8826b01540578c41196e0b44a18411580aa0b94010811480ab04d41d080af00aa3104026816480ab02bc2d18b9700d6055c3b280b504ae2024a6488ab27ae015209ac0af07420dc4057804d0e310456057813481670e1402240af822a02cc0578b33092a01ac91d8181066e05e405786ef009a151433c83a10e2601ac14f94370c4e2d1442293d11682166c32a8bba830302bc0ed806b0dde0dcc0c0854502ae31844588c070c5a18948128a3a830302cc59980af86f606040c280af0c5d06160598d3103020dec059806b0dde1514473815718c2195491d8847116234541d08a0f064e288468d41818166060462681790d1201ac0c2889f24d24ab43b083a1009a17ca0c2c06b0166151437793eb06aa2ada0c0c37b0c5e22c49a2818100d6061c02293f5030a02ac2a28fb6830b01ac3778184830f0dec31788b1268a06044599363092a1a2403586ef06fa0e8408b88950f0e17cc27d8187015606162a28184830f22dc3d9817906f601ac0d481a702aa06ac1aa838120d24a14b8d85450239060603586ef049215149f581fd150e0d740c08b6f185204143db8f3c830b4fac1aa8aa28303150403540b3830202cc0b285112eaa1bec19382110d9215744e8859305b65dea0c0c021016706140c0811900d61bbc0c380b3180a2e1420d836b1012343445588b909361d5c48686250e8234a438a875f081621442a4817d0a6902ce0c3806b030a046459d88e71dd219544018d29106e) (q (ReplayFast.packedGroup 6 0x66c879402b836e0e3c2c5855d1c720734104819900aa0754b2480e500530c2473a84168023002c0039733075e0044040811929ee00940ef81f108a21fb419c40259c7203cc24d83008023002c0a7838d000e0ebc834821100220c0407994f70f6239d40ef4011800e02d4005814f071a08449e9838f075e00443d8948b25ee06cc15283e680231d3cb99881d0282304c17a804700f201ec2f4828c8017001c0088031006a00a4015800b0ed60042005c15700160fa401b93df011a19ec0129305021100de050814c80574fd40034029806a00c4014802b00f624a2015c035002200ac13d855e805700a40038031002200d403e8b9f0d362f2cb138287006e0e0464e82ab049a060410881330d261a5c1b3872b016a033414683f10542593437b880510064eac3f393ef00560d8c1f2850509fe16b40848851084100d601880110052001c38683af006a017402f96270aba161c14395c928de060401b810b10fa0f840e683df07020e0c395874f193a0aac5cf836316ca57b45b3405f813231dc0c4946e80bb0044037806900ba0b640e6405d80e200d4018801106c2001c2ae8587053a073422181250a42054a01ac0110b3200d428d81cc806b0d84014801100622f2c0e6869b00ba017c5cf4031aa96001a008c01b06c2073c0148251000e1c341d78031253e03ccbad93df0b96091405e808d03aa09c401a839306fe0b9402380110a520204aca8b9f193a0a1c9d2960305ee0aec09b8037045601c403c8066802300c400393df011a00442c99305105d00461b081cf000e00c407985cb00360ebc38681d500520914138803507260dfc023801105ee01e4041401181e61b4404e801081070d840e78007006203cc2e581d50e1a006c0cc87b5075e00a41228271006a0e4c1bf8047253e020c0a2811b149a04641a280b50889020e1db80c90a4d00d600d85b31f220a640a1822d1caa1c9c24d82f308ee16e40cc81f30f6a086c12683b6806300a40038031259a0e049fa83e08063001c018812925a626aa018c00727ea00d4014803129fa31da018c0290036001c1b093f5017a0944018803522e2087414587e110e2073c1d7859304ea193c35682e5010606c42b590af05d6082c8ab408380161dd201ac00706c214a4018802900360e4c9fa80bd039e094438680350002172c104823f0ba203e44d58c9d010606042c384970101020e399970b0d5900d600d80bd0726073c128864103aa09c41bf970505ca011c58c824d0aba0aec11580350b0e076c0cf86f32a96019e64e83bb16ce02b201ac561017a06642cc959129fa2d9c4d58bcb193a0a1c085821d115d00c600d8029000e552c5cf402986c2094400383af13da295c27494b904c209acb9b826f01f602a41c089ab00521e6c01a800100ce45640189141010607541bf82e5008e0c5c1cc87f70e621ee46c1820f2c924542041c36104d600a4003973700ce02a41c08a57006213a4a5c826104de27b407d80350002359c041828c80cf019c003870d06c213a4a5c82612e6e27b407d8a5701520e040148035015602fc2ae95c92b66166205fc0810abe0a7c13d85d904ae048c0bd40ab80ce001c1b084e929720984b9b89ed01f602a41c08029006a02ac040855f04f63402055c067000e0d8427494b904c25cdc13789ed01f6295c0548381005200d40008d6701070dfc0d48725060e17540ff8a5f0f1e161c0a9827880cf001c1b084e929720984b9b826f13da03ec52b80a9070200a41358035000209440ea837f05ca011c126855d0456019c0d3878e80cf114c3cd8ad7135610e414593af0fba1fe403383dd202a04fc25d914880cf45a48a384ad202500d652d806714fe1a6c01a4067a9c207da01ac09b0a5900a600394b909d2295c041818b030600a40a6816d21e500a60418183006e06bc0548381000e27b407d836104de5cdc13582611ace13a403f8001006a00a40b690d3218a42e43e582c300ce0a3434d8697039a157487690f50e56125c3d095b116d63664874403586c209bc00382610002020c0c18037035e295c27480a9070226ac4f680fb2e6e09aca5c8d6700fe1c344ed82311fca3f8410e802b01561a6c34b81cd006a3fdc24b878f2b62572c7f884131fd6207c7f640ab9fca06bc12881d501560dfc1ec82e5008e0f44356824d1fda1ccc1ee80d11fe1020e0d7800714ae13a40548381135627b407d836104de5cdc13582612972359c128870d010605b44ed8f25029a3cac797821d0072000401580bf03aa02ac1bf83d905ca011c1e886ad049a3cdc39983dd1e7603462c38034817f01fc34d8697039a00d47a084970f1e56c4ae58f3b08263cd440f8f36810706bc0548381000e27b407d83612e6e09aca5c8d6709d201fc52b870d1a721f2c1188fa11f5a020c7ca80290586019c34d8697039a0a347e78fd90e56125c2ae95c92b622dac6cc8fc880cf0944ae8837f0fba0b9403340a9800e52e42748a57015222440e140a9800e52e42749737072600cc4f680fb06c209ac6b38a5704a2114c5ac80a9017e0f4c56b800303b2428c10b812b275e1a5c0e68619230102a61e98f7a80cf1fe425d403d82ca06340d08f44800f03440a880d101520d84130826704de001c2ae825104d652e403385870c8618fcafe85330876572436886d70b8e15e44ea847307b60e0464f813320d2) (ReplayFast.packedGroup 6 0x14a4b1385870b16559cacb805314ae0acc16f898100ca001402481cd034e0a3c10c8899081a150c1994049923a0a04379898102de1e6c0e6816f004e1c1c0aa81a7051e0fdc8c680d327e24ebc5de809506bd00162c5891d0502161c379855d2b92260402487cb039a009c0d3828f05520a9c1fb8059000a15bc9d7875103060a52032c52b2c4e021c03280752d59021e5648075839a07f2032c347000e0b042959627004e05bc0e6828f03fa360c8af82ab07da32f202dc003068e001c2c38b0680b3025412a84dd0f31014e1a785d080071574b1385870b16158402a967b00821cac03c815f0a420f84001954b06a6098a020c04107c207342d9804f80360e4a020d597007f06141c9403baafa1662015c4970b31008e03b94c2800300ac01d815902b6002c295855d1c7200242c481cd036a06dc479838d04221d3c1d683a7007e014c011843d0082145406181a92e6a0004125825f033901061178368807f381c03a403b801600aca8380090b1202740e6402b801600242c4802b00f20732015c1b7071e00ec004800b0b12162c2ae948d039a012c1c68533042200aa01dc009039a00c6005838f00da16242c5855d00f252341c6821120d214cc015c64721fe021c1bf8d1280130084059800b0b1602dc0188021001616242c581790aba001c01d801b01365814015800901a60adc76a40318016162c018803babce0e3c04d4031800e57f41e0800b0b12162c2ae801b0136581401583851cea07e2010c00b0b12162c0bc855d2a0e38e4ae08529003606d40db80b703320c5402c803f0042001c015872908ee0d3473a81f90276075c004402b863e0e1402a82408043056c005801b0b1602dc02c855d033206d40db803f074e014c0ac802306aa0d4c999824b03de179c0aa81ab0042034c07f846106f6150c1f94021836e002c2c5801b033206d40ad80b700b2157401f83a700a6056401195c106aa16240bc852906a64ccc12585f707b20c540ca84770e520b9417e9507071a013c71c94f713022d9c3e580210276041c032819b03d100862c4813d0b1606ac0fc91f11c6a03d48e887330795002e010802929ee002ca83802b04ee38e401d81a70f1e0d4c018837f1cea024a01dc021003e163a018c021005200ac13b8e392a0e0c7c04780f68057002c00d8021047602440058021036e00a411d800706aa57d415d94f7071a007c0da801b1c7200ec0cc8233033e07ccb2e852d079e043c36b825b141600ac90d80610762226415e402b838a00ac018403b804200a471c800b036e08ec00383552bea0aeca7b838d2a0e007c0da801b04864ccc01f805916ca0e9c029810f04965cd42fb822106fa0f64020805b00761ccc46e92311faa47cc16e80f4807700ec17d405b8ec2117a020c0291c72541ca7b8061073208342ac8b6500b6153c11188dd043a03d2005c021008207340db8097071a1d3c834800b0b1d027600383af28560cac36c874f05c6015411a8a0d01861452049c031038a333a047c385004101060e68277011e001a010c0930472024c0c48093093614b40498277000e00842bb831503720a442878513005218fc020809d049607742dc821b04a502760fd8296812700a49fa8593012600f419f83470132219c251933b00aa5c6a04cc33f075e31dc2d380ed0601024e014882f0b2502361bd837907cd017e0498391011a08143c2404fa096013c09d403f83ca078401f403d807a017a043c38506a100a604c802929e60154a479349010e001c13b8259005206dc27b8ddf0a5e04e40b886d704fa23fa04cc3850053021c2c9809902fe0cfc02e8007010e0df4014405d828a096402e879505fe170a04cc0870b2625dc3a189772ace02640a480870706164c04e8269044a2d8c34b8015198102760a581cd0192148a04cc0870b2625dcab38149000e169c114837e811343fc14940878a6203bc31f8639010e022419f4087810e559c04c809d000e168c09094df00d23924594409d89520266974812680f30134a298006807b00f403c40938dfa0362046c82116b1000e33483e12b2e024c37981c301aa0234013816f26363dec0018ad722f6044c07080bb26f5023604986f31302070c06a802707c205bc0898f7b000645ec05c80bb1099020e34a80f080f305947a7818b2145017e02f893080e715ac08c407183c652e464c406f9d4a14ca033c0fd00e5018e34c80f080ab0d7402a405f8d6212f202ec25905721e5202ac355000d00de220811106ad00ae1c280070706334c19f81150b2600a601093fe804b0f8c22a83eb0aa6527a005c58b07fe4cecb0c400780160e1400340118e9e00d2003c00b00220694008800b029e001cb99838d075e06dca7b8029004a0d6c015840b1c92034c0e2842f199d00ae29696110dbe1b5c4f683051cea03a2014c007001606dc0da801106c20e3c1c6858b0aba38e4014802b01ca00d41d785f72c920734124402b800e002c1c68361002200a42ae858b0a5205f40154035839a0662015c1b7036a00ac0e681cf00c60302015c72908ee073405b83148053157471c858b0a5606dc0da814f0356055411d82110e9e0eb43d881a90c7a2ec406984330a861182008c00b029e0d841c7838d000e1c341d78011036a06dca7b80350b1615740158e3904221d3c1d687b12ca25d8c0144035804a00c60ef81f11fae)))) (q (q (ReplayFast.packedGroup 6 0x4c006858b00150036009801d0b26000c0e6801f000e0034013863f008a1b5429940279652038c2f7400d803e001c009801d0b26003406d8247004e17bc1378642804f000c31f806e801b004c002801d0b26000c57b82b1003e001c0e6872b0aba15843c4800f07020e0c9e786f3193232ac00680bd043a05a41648ad7031e3a8401380e6803f004c002801d039a007c57b802c803f164c0018b2900aa007a016c013003a164c1a981cd05ae41a40098003000a14cc8d48226803f000c051962d01b611e4b198056803b004c2c3800a802707340178013005a0694009802f00aa205c03e80371955004e02a802f007a004c00e8b29107a009200ec02f007a09ec38f800515ee5d74834801f00fa009401c4013807a09ec38f8013268200740124013805e004c03e883d1bc200d44ea403d805e00ca01cc177006f004c01ac283085500be0178347000e20f402a867b0ec61dac1e183d705460d5a017c07d02aa00140078007065610a40668ee3107a0e4c5c2802f0356293460b40338abe00a2017c429022e042200ec0d700ad001601a8033003a00140108005000e00a41d7870d0e42514c017847b010a01fc04c4035803a002a019c01d001600941a9814f00f20082012c05500220d8200ec025029e007403c8080803b00940a78079039a001400380250aba162c0198385071a0e3c02a8199013602dc01a95af29be304400e8a0c806b58cc9714033804a0e340a78385071e001400383af28a609cc29480811c7216142c580e5039a59240cc4025800a001c18f8033007e00cc0128005000e0c7c2ae8055006a166400193cf039a069c0cf95fd2c5a0f3c594878919320474ad78733001a018416483c502d100d60128587070600cc0028007063e0ab4160855d00aa0b940e680c90332026c2918c0d184a05140a58c1103ce11ac18382bf0e4a029c1448a8d16522f2c64e8b9f16ce1e849f1821d006a06b40978ba102b900d64c083172b0e1fec0289182806700940028007008e01e42c38161070617d429485a7147d009602a807d010201341938721000e0e4c12c82ad2856017423b8307026a5c1451092dc804304640d88024803f09640e4847680271d8c0964011870a003e0028023008a003c0088013071e20749e9838d029e0d4c081874f00aa57dc00f81bb004206fc0f681f5034a06cc21440218e56069482e91bd1d12061c8fe401f871a0154afb814f0e9e0d4c1c78103004636dc5b281a50f223bf48f185e9245e1f2c7448039050a031414693af14c2141452e401380aa007c022800500260114019800f06a6008c010954b18f2071c02f95f504f64a62010c045003e0d4c08180208067003c008801f06a601140028023021a3e44966835527ea071c02f87450331007e007807c802306141a980450022334c00f8045000a5b7c9f1401f8022003c0228005010200f4009cf9119a500460228005103a003c0118353071a5ccca7b824d020210541278035020a0c4419c86ba801f002c02280050aba1484007801b071e4f9402a823d2c3e081c1f0400f80aa0014022800b0aba1484001802306a6003c03481b725a631e4a5c966d0f0a00cc0088063015d0046b3681b700da35a4b6f95a10885003e1a98005008a002c2ae852127c657d4007810307c1003e02295f527c60014005855d0a42000c0aa8023035606d400f9733071a00443c8815b0a56000415d95e9073e07040e6931b1406123c00788110ec6037c219843f05ce12cc738400f882e0c22002c00506fa0112002c00f11e60d4c1be8355004600141268013071e57dcb99838d01ca54140a780371ce200d4039854e806b0e642288dd48027003c4798353000a09341be8048800b003c479835306fa004c1c6832506464b340e6801b03e6008401e855d0009008601194b918f1004e00788f306fa00fc1aa8353001e0df407288f3071e57dc0da81b7039a004c01a809b1406010c01040138196002a007c04d002638e4007814f06a605041be80232c3a093417781188027004c1aa80532bea01a4007946e80a7559c1be80231251004e009804d06a60df41aa80232c4e59ec1268201023215441f54013809a0d4c1be8023049a004c08c4049a7ea00f2011c07b0016014c1b3802300b2006c1a983930aba0124b6f94d7011a016c33482b1297202242a3877c80b71574001800480930d9c02c8023009101660e6802380a60d9c011836700b20134029806b008a000c29093f501061e1202cc05306ce027c0228003069200aa029c053009a08ec3b1808c80a70d9c0e680490efe1d84046404986a60ad400d8355049a1574022820302b6000c02495bf000a35a2024c24d0aba0aec000804080470374086400f8aba002a002c5992b860662001d6270b0e162c2ae8003068e14a429580070e1a0b0412c95c900b6001402c80230092014c03f80db258a003a029c383173d008e2b081cd034e067c01183bb03020a1c085849d07be060c264901902f604c2024c347000e014c007808b0091016617b8520801f0d1c3868007001e0e0417140538582158416a80530302042c64e83df039a087439981a7016222642a1840c80a709acb3d404980920154b3d4049930221f42b08181021624745b283df039a069c14780d3173a1cbc10f86072a5a0f1c203400580b6157400183470e1a572400382590a56) (q (ReplayFast.packedGroup 4 0x15840cc8599077a27542ca855d09da270c33482b10702078c4d5821d00ce1e8403b8174804f007c000962d034e007200fc00d165100461958020801b0004006814700520e3c0e8809b2bcd00360068001000a00440148af70562157400a801f00aa009c000801b013616641a985bb057e3322013c00515ee003402a8817044d007e014855d000200140d3962d06de033a008c0110065007604080288023001457b82b111b6064a006c00d0022000415d4011876600a2006c00d0326001457b8010801b001457b8001001a004e00a8010801b001457b800d0023001415880c700220dfa006c0010012004c014800515ee0004006801f0b321e240cf81a3003a01c416b8387046601ba00ec005003a045c3998bdf0a8e0ed200fc0010b0e169c04d8532803b15743cc84230a8e0c62009c001003500360b4816302de3a2a000c001002600340e6801d003e001457b8599044a35545534001802600740068001003f541c01d401d804e00740e68013000a007c013802d0aba1484003835d00560e0c9f2961f07c100ae009801f039a009c0168529001a00bc0158d671d0d00be006880c805b157404b80110139009e009801f001a00140008599147e13b46aa4001839a004c00f855d012e000401881b700964a1200fc00b002500761a3800e801b) (ReplayFast.packedGroup 3 0x3c003883d0065005e009800d070a2ca2009c0190052000400980a704ca0eca009c01f000e000400c8029003a205c002806d00d2036c10980130e7e166401280a50326005c08f8390804b0064014801d000201a406d801300da084c39f85990765004e002801900d200042bd801f000e01141c087bb0052004c2af401f8002006400d8029003a205c002825906a6102200ec001291e035c13280250536157a00cc01d004a0d4c00c80210002006c0da802903a2026c004c2930011006600e80290102162c000801b033256fc00c948f004a0e3400680b7141a0b8c36f9284803b003400080050036007c40b8027003a))) (q (ReplayFast.packedGroup 2 0x4e000804e8007003400180ed0002001457b8013001e295cbac800b0386157400a8040801f003c009c00506fe0d1c00640038006003400080050036008c669835318f203742db40038002006c006800b000606642cc855d2b860004002837f009d003602a801300320034000801704762ca200bc019002e) (q (ReplayFast.packedGroup 1 0x602a814f071a000400683af000e07243a781f5141a541c1714005801a0154afb800d0a56000400480208007003c002837f0026003c00380030021) (ReplayFast.packedGroup 0 0xf00060004002800b0041)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38826 : (runProg 6 (evenMask 217) (s38826,get4 s38826 0) p38826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h87 h94 h96 h103 h106 h109 h110 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38826 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7062,(R u1 Z15 1)⟩,⟨Z958,Z4656,Z7705,Z958⟩,⟨(R u68 Z1864 68),Z5488,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2697,Z6394,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z207 65),Z3823,Z7170,(R u65 Z207 65)⟩,⟨Z1182,Z5108,Z1182,Z1182⟩,⟨Z2072,(R Z5666 u106 106),Z2072,Z2072⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6742,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4208 u87 87),Z7300,(R u14 Z452 14)⟩,⟨Z1388,(R Z5226 u87 87),Z1388,Z1388⟩,⟨Z2245,(R Z5780 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2979 121),Z6854,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4402,Z7459,(R u15 Z709 15)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5360,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u64 Z2473 64),Z6054,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3337,Z6940,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7083,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4686,(R Z7772 u110 110),(R u4 Z990 4)⟩,⟨Z1938,Z5523,Z1938,Z1938⟩,⟨Z2717,Z6502,Z2717,Z2717⟩⟩,⟨⟨(R Z276 u78 78),Z3874,Z7191,(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5142 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5694,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2892,Z6764,Z2892,Z2892⟩⟩,⟨⟨(R Z541 u79 79),Z4254,(R Z7349 u110 110),(R Z541 u79 79)⟩,⟨Z1424,(R (R Z5261 u87 87) u103 103),Z1424,Z1424⟩,⟨(R Z2291 u106 106),Z5811,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3029 121),(R Z6879 u110 110),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4488,Z7480,(R u15 Z725 15)⟩,⟨(R u65 Z1700 65),Z5386,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6138,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z6978 u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3719,Z7112,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5058 u87 87),(R Z7808 u110 110),(R u53 Z1041 53)⟩,⟨(R Z1971 u110 110),(R Z5547 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2745 117),Z6634,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3959,Z7224,(R u4 Z341 4)⟩,⟨Z1288,Z5175,Z1288,Z1288⟩,⟨Z2162,(R Z5720 u103 103),Z2162,Z2162⟩,⟨(R u57 Z2921 57),(R Z6789 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4308,Z7399,(R u68 Z577 68)⟩,⟨(R Z1473 u61 61),(R Z5299 u87 87),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2365,Z5857,Z2365,Z2365⟩,⟨Z3093,Z6899,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z843 65),(R Z4544 u103 103),(R Z7542 u110 110),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),Z5415,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,Z6210,Z2608,Z2608⟩,⟨Z3498,(R Z7012 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3780,Z7143,(R u68 Z164 68)⟩,⟨(R u94 Z1110 94),Z5081,Z7846,(R u94 Z1110 94)⟩,⟨Z2030,Z5574,Z2030,Z2030⟩,⟨(R u117 Z2780 117),Z6716,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4167,Z7263,(R u68 Z379 68)⟩,⟨Z1334,(R Z5201 u87 87),Z1334,Z1334⟩,⟨Z2222,(R Z5754 u106 106),Z2222,Z2222⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6825 u110 110),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u14 Z654 14),Z4358,(R Z7430 u110 110),(R u14 Z654 14)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5328,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2454,Z5982,Z2454,Z2454⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6918,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨Z899,(R Z4580 u106 106),Z7655,Z899⟩,⟨(R u4 Z1828 4),Z5452,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2662,Z6302,Z2662,Z2662⟩,⟨Z3551,Z7039,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7068,(R u65 Z21 65)⟩,⟨(R Z968 u87 87),Z4660,Z7709,(R Z968 u87 87)⟩,⟨(R u117 Z1903 117),Z5492,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,Z6418,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z214 65),Z3835,Z7177,(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),Z5112,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2078 u103 103),(R Z5670 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6746,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z469,(R Z4218 u87 87),Z7304,Z469⟩,⟨Z1392,(R Z5231 u87 87),Z1392,Z1392⟩,⟨Z2264,(R Z5786 u106 106),Z2264,Z2264⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6860,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u15 Z713 15),Z4410,(R Z7464 u110 110),(R u15 Z713 15)⟩,⟨(R u96 Z1640 96),(R Z5366 u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2487,Z6078,Z2487,Z2487⟩,⟨Z3352,Z6944,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3683,Z7088,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z4700,(R Z7783 u110 110),(R u68 Z1006 68)⟩,⟨Z1945,Z5528,Z1945,Z1945⟩,⟨(R u53 Z2724 53),Z6526,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3878,Z7196,Z281⟩,⟨(R u57 Z1253 57),(R Z5150 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2140,Z5700,Z2140,Z2140⟩,⟨Z2901,Z6773,Z2901,Z2901⟩⟩,⟨⟨Z546,(R Z4270 u103 103),Z7367,Z546⟩,⟨Z1429,(R (R Z5271 u87 87) u106 106),Z1429,Z1429⟩,⟨(R u109 Z2334 109),Z5839,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R Z3050 u127 127),Z6886,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4500,Z7492,(R u15 Z731 15)⟩,⟨Z1715,Z5398,Z1715,Z1715⟩,⟨Z2560,(R Z6153 u110 110),Z2560,Z2560⟩,⟨Z3451,Z6985,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3726,Z7119,(R u4 Z151 4)⟩,⟨(R u117 Z1059 117),(R (R Z5063 u87 87) u106 106),(R Z7819 u110 110),(R u117 Z1059 117)⟩,⟨(R Z1975 u110 110),Z5553,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6654,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z351 4),Z4130,Z7236,(R u4 Z351 4)⟩,⟨(R Z1313 u30 30),Z5180,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2198,(R Z5732 u103 103),Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z6794,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4324,Z7405,(R u68 Z586 68)⟩,⟨(R u94 Z1479 94),(R Z5307 u87 87),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,⟨(R Z3100 u128 128),Z6904,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z859,(R Z4561 u106 106),(R Z7562 u110 110),Z859⟩,⟨Z1789,Z5425,Z1789,Z1789⟩,⟨Z2613,Z6226,Z2613,Z2613⟩,⟨Z3505,(R Z7018 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3786,Z7149,(R u68 Z168 68)⟩,⟨(R u94 Z1117 94),Z5086,(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z2038,Z5579,Z2038,Z2038⟩,⟨(R u117 Z2784 117),Z6722,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4176,(R Z7274 u110 110),(R u1 Z398 1)⟩,⟨Z1347,(R Z5208 u87 87),Z1347,Z1347⟩,⟨Z2228,(R Z5758 u106 106),Z2228,Z2228⟩,⟨(R u57 Z2949 57),Z6831,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z661 14),Z4374,Z7437,(R u14 Z661 14)⟩,⟨Z1564,Z5333,Z1564,Z1564⟩,⟨Z2458,Z6002,Z2458,Z2458⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6923,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z914,Z4598,(R Z7663 u110 110),Z914⟩,⟨(R u4 Z1836 4),(R Z5464 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,Z6322,Z2667,Z2667⟩,⟨Z3568,Z7044,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7074,(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4668,Z7720,(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5497,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2706,Z6442,Z2706,Z2706⟩⟩,⟨⟨(R u14 Z237 14),Z3841,Z7182,(R u14 Z237 14)⟩,⟨(R u96 Z1222 96),Z5129,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2082,Z5676,Z2082,Z2082⟩,⟨Z2859,Z6751,Z2859,Z2859⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4230 u87 87),Z7323,(R (R Z491 u78 78) u106 106)⟩,⟨Z1398,(R (R Z5248 u87 87) u106 106),Z1398,Z1398⟩,⟨Z2274,Z5800,Z2274,Z2274⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6869,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4470 u103 103),(R Z7470 u110 110),(R u15 Z717 15)⟩,⟨(R u96 Z1649 96),(R Z5373 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2502 u110 110),Z6094,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3359,Z6951,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,Z7092,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4714,Z7788,(R u68 Z1013 68)⟩,⟨Z1950,(R Z5536 u103 103),Z1950,Z1950⟩,⟨(R u53 Z2735 53),(R Z6585 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3882,Z7200,(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1270 121),(R Z5155 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2148,(R (R Z5708 u103 103) u106 106),Z2148,Z2148⟩,⟨Z2908,Z6779,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z555 4),Z4288,Z7380,(R u4 Z555 4)⟩,⟨(R u96 Z1438 96),(R Z5278 u87 87),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5844,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R u64 Z3070 64),Z6890,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4508,(R Z7508 u110 110),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1724,Z5404,Z1724,Z1724⟩,⟨Z2583,Z6170,Z2583,Z2583⟩,⟨Z3462,Z7001,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,Z7125,(R u4 Z156 4)⟩,⟨Z1076,(R Z5070 u87 87),(R Z7827 u110 110),Z1076⟩,⟨Z1984,Z5557,Z1984,Z1984⟩,⟨(R u53 Z2756 53),(R Z6673 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4142,Z7243,(R u68 Z365 68)⟩,⟨(R u94 Z1319 94),Z5187,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2212,(R Z5738 u103 103),Z2212,Z2212⟩,⟨(R u121 Z2933 121),(R Z6802 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4341,Z7411,(R u68 Z592 68)⟩,⟨(R Z1499 u125 125),Z5315,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u15 Z2410 15),Z5957,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3104 u128 128),Z6909,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z879,(R Z4566 u106 106),Z7579,Z879⟩,⟨(R Z1814 u103 103),(R Z5443 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2639,Z6262,Z2639,Z2639⟩,⟨Z3534,Z7024,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3799,(R Z7159 u110 110),(R u68 Z172 68)⟩,⟨Z1125,Z5095,Z1125,Z1125⟩,⟨Z2053,(R (R Z5653 u103 103) u106 106),Z2053,Z2053⟩,⟨(R u117 Z2788 117),Z6732,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4184,Z7284,(R u65 Z422 65)⟩,⟨Z1367,(R Z5215 u87 87),Z1367,Z1367⟩,⟨Z2237,(R Z5770 u106 106),Z2237,Z2237⟩,⟨(R u57 Z2953 57),Z6836,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4382 u106 106),Z7441,(R u14 Z670 14)⟩,⟨(R u63 Z1568 63),Z5337,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u64 Z2464 64),(R Z6014 u110 110),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u64 Z3278 64),(R Z6928 u110 110),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z924,Z4608,(R Z7678 u110 110),Z924⟩,⟨(R u68 Z1851 68),(R Z5469 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2677,Z6338,Z2677,Z2677⟩,⟨Z3575,Z7048,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7078 u110 110),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4680,(R Z7728 u110 110),(R u4 Z984 4)⟩,⟨Z1931,Z5504,Z1931,Z1931⟩,⟨Z2713,Z6474,Z2713,Z2713⟩⟩,⟨⟨Z257,Z3861,Z7186,Z257⟩,⟨(R u96 Z1228 96),Z5135,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2093 57),Z5689,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2878,Z6758,Z2878,Z2878⟩⟩,⟨⟨Z517,(R Z4242 u87 87),(R Z7339 u110 110),Z517⟩,⟨Z1418,(R Z5254 u87 87),Z1418,Z1418⟩,⟨Z2285,Z5805,Z2285,Z2285⟩,⟨(R u57 Z3014 57),(R Z6874 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4478,(R Z7475 u110 110),(R u15 Z721 15)⟩,⟨(R u65 Z1689 65),(R Z5379 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6114,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3380,Z6964,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3712,Z7099,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z4722,(R Z7799 u110 110),Z1023⟩,⟨Z1962,(R Z5542 u106 106),Z1962,Z1962⟩,⟨(R u117 Z2740 117),(R Z6614 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3886,(R Z7211 u110 110),Z334⟩,⟨(R u121 Z1277 121),Z5162,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2157,(R (R Z5714 u103 103) u106 106),Z2157,Z2157⟩,⟨(R u57 Z2914 57),Z6785,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4300,(R Z7392 u110 110),(R u4 Z563 4)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5293 u87 87),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2360,Z5850,Z2360,Z2360⟩,⟨Z3086,Z6895,Z3086,Z3086⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4530 u103 103),Z7533,(R (R Z806 u78 78) u79 79)⟩,⟨Z1750,Z5409,Z1750,Z1750⟩,⟨Z2601,Z6190,Z2601,Z2601⟩,⟨Z3489,Z7006,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,Z7139,(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),Z5076,(R Z7838 u110 110),(R Z1100 u30 30)⟩,⟨Z1998,Z5569,Z1998,Z1998⟩,⟨(R u53 Z2760 53),(R Z6690 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4154,Z7259,(R u68 Z372 68)⟩,⟨(R u94 Z1327 94),(R Z5194 u87 87),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2217,(R Z5745 u103 103),Z2217,Z2217⟩,⟨(R u121 Z2938 121),Z6818,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4346,Z7423,(R u109 Z644 109)⟩,⟨(R u94 Z1531 94),Z5321,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5970,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R (R Z3205 u110 110) u125 125) u128 128),(R Z6913 u110 110),(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z888,(R Z4574 u106 106),(R Z7614 u110 110),Z888⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨Z2648,Z6282,Z2648,Z2648⟩,⟨Z3543,(R Z7032 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3805,Z7164,(R u1 Z180 1)⟩,⟨Z1146,Z5103,Z1146,Z1146⟩,⟨Z2067,(R Z5660 u103 103),Z2067,Z2067⟩,⟨(R u53 Z2807 53),Z6737,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4196 u87 87),Z7295,(R u65 Z430 65)⟩,⟨Z1381,(R Z5220 u87 87),Z1381,Z1381⟩,⟨Z2241,(R Z5775 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2973 121),Z6850,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4394,Z7455,(R (R u14 Z678 14) u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5354,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u64 Z2468 64),Z6038,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3325,Z6935,Z3325,Z3325⟩⟩,⟨⟨Z941,Z4616,Z7685,Z941⟩,⟨(R u68 Z1859 68),Z5476,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2691,Z6370,Z2691,Z2691⟩,⟨Z3583,Z7053,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3593,Z7063,(R u1 Z17 1)⟩,⟨(R Z964 u87 87),Z4657,Z7706,(R Z964 u87 87)⟩,⟨Z1871,Z5489,Z1871,Z1871⟩,⟨Z2698,Z6402,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z208 65),Z3830,Z7173,(R u65 Z208 65)⟩,⟨Z1186,Z5109,Z1186,Z1186⟩,⟨Z2073,(R Z5667 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2818 53),Z6743,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z456,(R (R Z4212 u87 87) u103 103),Z7301,Z456⟩,⟨Z1389,(R Z5228 u87 87),Z1389,Z1389⟩,⟨Z2248,(R Z5781 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2981 121),Z6856,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4404,Z7461,(R u15 Z710 15)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5361,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u64 Z2474 64),Z6058,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3339,Z6941,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7084,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4688,(R Z7778 u110 110),(R u68 Z999 68)⟩,⟨Z1939,Z5525,Z1939,Z1939⟩,⟨Z2718,Z6506,Z2718,Z2718⟩⟩,⟨⟨Z277,Z3875,Z7193,Z277⟩,⟨(R u57 Z1244 57),(R Z5144 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5695,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2895,Z6767,Z2895,Z2895⟩⟩,⟨⟨Z543,Z4258,Z7364,Z543⟩,⟨(R u96 Z1425 96),(R (R Z5262 u87 87) u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2292 u106 106),Z5812,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3039 121),Z6881,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4490,(R Z7483 u110 110),(R u15 Z728 15)⟩,⟨Z1706,Z5387,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6142,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,Z6979,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3721,(R Z7114 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5059 u87 87),Z7810,(R u53 Z1043 53)⟩,⟨(R Z1972 u110 110),(R Z5548 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2747 117),(R Z6638 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4122 u87 87),Z7229,(R u4 Z345 4)⟩,⟨Z1302,Z5176,Z1302,Z1302⟩,⟨Z2189,(R Z5721 u103 103),Z2189,Z2189⟩,⟨(R u57 Z2922 57),Z6790,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4314,Z7400,(R u68 Z580 68)⟩,⟨(R u94 Z1474 94),(R Z5301 u87 87),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u14 Z2366 14),Z5858,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3094,Z6901,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z845 65),(R Z4546 u103 103),(R Z7548 u110 110),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),Z5419,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2609,Z6214,Z2609,Z2609⟩,⟨Z3500,Z7013,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3782,Z7145,(R u68 Z165 68)⟩,⟨(R u94 Z1113 94),Z5082,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2031,Z5575,Z2031,Z2031⟩,⟨(R u117 Z2781 117),Z6717,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z384,Z4168,Z7265,Z384⟩,⟨Z1338,(R Z5204 u87 87),Z1338,Z1338⟩,⟨Z2223,(R Z5755 u106 106),Z2223,Z2223⟩,⟨Z2946,Z6826,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z656 14),Z4360,Z7431,(R u14 Z656 14)⟩,⟨(R u94 Z1544 94),(R Z5329 u103 103),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2455,Z5986,Z2455,Z2455⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6919,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨Z908,(R Z4582 u106 106),(R Z7656 u110 110),Z908⟩,⟨(R u4 Z1831 4),(R Z5460 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2663,Z6306,Z2663,Z2663⟩,⟨Z3563,Z7040,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7070,(R u65 Z22 65)⟩,⟨(R Z969 u87 87),Z4662,Z7713,(R Z969 u87 87)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5494,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2703,Z6422,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z218 65),Z3837,Z7179,(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),Z5113,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2079 u103 103),Z5673,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2822 53),Z6748,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4220 u87 87),Z7305,(R Z487 u78 78)⟩,⟨Z1393,(R Z5232 u87 87),Z1393,Z1393⟩,⟨Z2267,Z5796,Z2267,Z2267⟩,⟨(R u57 Z3001 57),Z6863,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4412,Z7465,(R u15 Z714 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5369 u103 103),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2489,Z6082,Z2489,Z2489⟩,⟨Z3353,Z6946,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,Z7089,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z4702,Z7784,(R u68 Z1008 68)⟩,⟨Z1946,Z5529,Z1946,Z1946⟩,⟨(R u53 Z2725 53),Z6570,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3879,Z7197,(R u15 Z301 15)⟩,⟨(R u57 Z1254 57),(R Z5151 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2141,Z5702,Z2141,Z2141⟩,⟨Z2904,Z6774,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z548 4),(R Z4272 u103 103),Z7368,(R u4 Z548 4)⟩,⟨(R u96 Z1433 96),(R (R Z5273 u87 87) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2336 109),Z5840,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3052,Z6887,Z3052,Z3052⟩⟩,⟨⟨Z758,Z4502,Z7493,Z758⟩,⟨Z1718,Z5399,Z1718,Z1718⟩,⟨Z2576,(R Z6154 u110 110),Z2576,Z2576⟩,⟨Z3455,Z6986,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3727,Z7120,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z5066 u87 87),(R Z7823 u110 110),(R u117 Z1067 117)⟩,⟨(R Z1976 u110 110),Z5554,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2753,(R Z6658 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),Z4132,Z7239,(R u4 Z352 4)⟩,⟨(R Z1314 u30 30),Z5181,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2202,(R Z5734 u103 103),Z2202,Z2202⟩,⟨(R (R u57 Z2929 57) u61 61),Z6797,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4326 u103 103),Z7406,(R u68 Z587 68)⟩,⟨(R u94 Z1481 94),(R Z5308 u87 87),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u63 Z2407 63),Z5866,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R Z3101 u128 128),Z6905,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z864,(R Z4562 u106 106),Z7564,Z864⟩,⟨Z1799,Z5427,Z1799,Z1799⟩,⟨Z2623,Z6234,Z2623,Z2623⟩,⟨Z3527,Z7019,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3787,Z7150,(R u68 Z169 68)⟩,⟨(R u94 Z1119 94),Z5088,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2044,Z5581,Z2044,Z2044⟩,⟨(R u117 Z2785 117),(R Z6727 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4178,Z7275,(R u65 Z415 65)⟩,⟨Z1349,(R Z5210 u87 87),Z1349,Z1349⟩,⟨Z2233,(R Z5759 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2950 57),Z6833,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4376,Z7438,(R u14 Z663 14)⟩,⟨(R u15 Z1565 15),Z5334,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u64 Z2460 64),Z6006,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6924,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z915,Z4600,(R Z7669 u110 110),Z915⟩,⟨(R u4 Z1837 4),(R Z5466 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z6326,Z2668,Z2668⟩,⟨Z3570,Z7045,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z7075,(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4674,(R Z7723 u110 110),(R u4 Z978 4)⟩,⟨Z1924,Z5499,Z1924,Z1924⟩,⟨Z2707,Z6450,Z2707,Z2707⟩⟩,⟨⟨(R u14 Z243 14),Z3854,Z7183,(R u14 Z243 14)⟩,⟨(R u96 Z1223 96),Z5131,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2083,Z5677,Z2083,Z2083⟩,⟨(R u64 Z2874 64),Z6752,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4232 u87 87),(R Z7328 u110 110),(R (R Z492 u78 78) u106 106)⟩,⟨Z1404,(R Z5249 u87 87),Z1404,Z1404⟩,⟨Z2275,Z5802,Z2275,Z2275⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z6870 u110 110),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4472 u103 103),Z7471,(R u15 Z718 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5375 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6102,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3372,Z6952,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3696,Z7093,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4715,(R Z7791 u110 110),(R u68 Z1015 68)⟩,⟨Z1951,(R Z5537 u103 103),Z1951,Z1951⟩,⟨(R (R u53 Z2736 53) u61 61),Z6602,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3883,Z7202,(R (R Z330 u87 87) u103 103)⟩,⟨(R u121 Z1271 121),Z5158,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2149,(R (R Z5710 u103 103) u106 106),Z2149,Z2149⟩,⟨(R Z2909 u128 128),Z6781,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4290,(R Z7384 u110 110),(R u4 Z557 4)⟩,⟨(R u96 Z1439 96),(R Z5281 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z5845,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨(R u64 Z3071 64),Z6892,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4516 u103 103) u106 106),Z7513,(R u14 Z771 14)⟩,⟨Z1726,Z5405,Z1726,Z1726⟩,⟨Z2585,Z6174,Z2585,Z2585⟩,⟨Z3465,Z7003,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3760,Z7126,(R u4 Z157 4)⟩,⟨Z1082,(R Z5071 u87 87),(R Z7833 u110 110),Z1082⟩,⟨Z1986,Z5566,Z1986,Z1986⟩,⟨(R u53 Z2757 53),(R Z6674 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4148 u103 103),(R Z7244 u110 110),(R u68 Z366 68)⟩,⟨(R u94 Z1320 94),Z5188,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2214,(R Z5739 u103 103),Z2214,Z2214⟩,⟨(R u121 Z2934 121),Z6809,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4342,Z7414,Z595⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5317 u106 106),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5958,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3158,Z6910,Z3158,Z3158⟩⟩,⟨⟨Z882,(R Z4568 u106 106),(R Z7584 u110 110),Z882⟩,⟨Z1815,(R Z5444 u106 106),Z1815,Z1815⟩,⟨Z2645,Z6270,Z2645,Z2645⟩,⟨Z3538,(R Z7027 u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3800,Z7160,(R u68 Z173 68)⟩,⟨Z1134,Z5096,Z1134,Z1134⟩,⟨Z2054,(R Z5654 u103 103),Z2054,Z2054⟩,⟨(R u117 Z2789 117),Z6733,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4190 u87 87),(R Z7287 u110 110),(R u65 Z424 65)⟩,⟨Z1370,(R Z5216 u87 87),Z1370,Z1370⟩,⟨Z2238,(R Z5771 u106 106),Z2238,Z2238⟩,⟨(R u57 Z2954 57),Z6837,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4384 u106 106),Z7442,(R (R u14 Z675 14) u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5338,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2465,Z6018,Z2465,Z2465⟩,⟨(R u64 Z3281 64),Z6929,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z935,Z4612,Z7679,Z935⟩,⟨(R u68 Z1853 68),(R Z5470 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2680,Z6342,Z2680,Z2680⟩,⟨Z3577,(R Z7049 u110 110),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,Z7079,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4682,Z7730,(R u4 Z986 4)⟩,⟨Z1933,Z5506,Z1933,Z1933⟩,⟨Z2714,(R Z6478 u110 110),Z2714,Z2714⟩⟩,⟨⟨Z264,Z3866,Z7188,Z264⟩,⟨(R Z1231 u87 87),Z5136,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5690,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u64 Z2879 64),Z6759,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z529,(R Z4244 u87 87),Z7340,Z529⟩,⟨(R Z1419 u32 32),(R Z5255 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2287,Z5807,Z2287,Z2287⟩,⟨(R u57 Z3015 57),Z6875,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4480,Z7476,(R u15 Z722 15)⟩,⟨(R u65 Z1692 65),(R Z5380 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6122,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,(R Z6967 u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3713,(R Z7103 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),Z4723,Z7800,(R u53 Z1027 53)⟩,⟨Z1963,(R Z5544 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2741 117),Z6618,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3889,Z7212,(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z5163,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2158,(R (R Z5715 u103 103) u106 106),Z2158,Z2158⟩,⟨(R u57 Z2916 57),Z6786,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4302,(R Z7393 u110 110),(R u4 Z564 4)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5294 u87 87),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u14 Z2361 14),Z5853,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3087,Z6896,Z3087,Z3087⟩⟩,⟨⟨Z811,(R Z4538 u103 103),Z7534,Z811⟩,⟨(R Z1760 u106 106),Z5410,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,Z6197,Z2602,Z2602⟩,⟨Z3491,Z7007,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3775,Z7140,(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),(R Z5077 u103 103),Z7840,(R Z1101 u30 30)⟩,⟨Z2001,Z5570,Z2001,Z2001⟩,⟨(R u53 Z2761 53),(R Z6694 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4162,Z7260,(R u68 Z373 68)⟩,⟨Z1328,(R Z5196 u87 87),Z1328,Z1328⟩,⟨Z2219,(R Z5747 u103 103),Z2219,Z2219⟩,⟨(R u121 Z2942 121),Z6820,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4350,Z7425,(R u109 Z645 109)⟩,⟨(R u94 Z1535 94),Z5323,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5974,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6914,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z890,(R Z4575 u106 106),(R Z7619 u110 110),Z890⟩,⟨(R u4 Z1822 4),Z5449,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,Z6286,Z2649,Z2649⟩,⟨Z3546,Z7034,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3806,Z7165,(R u1 Z182 1)⟩,⟨Z1151,(R Z5104 u103 103),Z1151,Z1151⟩,⟨Z2068,(R Z5661 u103 103),Z2068,Z2068⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6739,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4198 u87 87),Z7296,(R u65 Z431 65)⟩,⟨Z1384,(R Z5223 u87 87),Z1384,Z1384⟩,⟨Z2242,(R Z5776 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2974 121),Z6851,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4396,Z7456,(R u15 Z706 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5356,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2469,Z6042,Z2469,Z2469⟩,⟨Z3331,Z6937,Z3331,Z3331⟩⟩,⟨⟨Z945,Z4650,Z7700,Z945⟩,⟨(R u68 Z1860 68),Z5477,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2693,Z6374,Z2693,Z2693⟩,⟨Z3585,Z7056,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R Z7064 u110 110),(R u1 Z18 1)⟩,⟨(R Z966 u87 87),Z4658,Z7707,(R Z966 u87 87)⟩,⟨(R u53 Z1874 53),Z5490,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2699,Z6406,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z212 65),Z3832,Z7175,(R u65 Z212 65)⟩,⟨Z1189,Z5110,Z1189,Z1189⟩,⟨Z2076,(R Z5668 u106 106),Z2076,Z2076⟩,⟨(R u53 Z2819 53),(R Z6744 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4214 u87 87) u106 106),Z7302,(R u14 Z459 14)⟩,⟨Z1390,(R Z5229 u87 87),Z1390,Z1390⟩,⟨Z2253,(R Z5783 u106 106),Z2253,Z2253⟩,⟨(R Z2998 u106 106),Z6857,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z711 15),Z4406,Z7462,(R u15 Z711 15)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5363 u103 103) u106 106),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2476,Z6070,Z2476,Z2476⟩,⟨Z3341,(R Z6942 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7086,Z35⟩,⟨(R u68 Z1002 68),Z4696,Z7779,(R u68 Z1002 68)⟩,⟨Z1942,Z5526,Z1942,Z1942⟩,⟨(R u53 Z2721 53),Z6514,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3876,Z7194,(R Z279 u78 78)⟩,⟨(R u57 Z1245 57),(R Z5146 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2137,Z5698,Z2137,Z2137⟩,⟨Z2897,Z6768,Z2897,Z2897⟩⟩,⟨⟨(R Z544 u79 79),Z4260,Z7365,(R Z544 u79 79)⟩,⟨(R u96 Z1426 96),(R (R Z5266 u87 87) u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2293,Z5814,Z2293,Z2293⟩,⟨(R u121 Z3040 121),Z6884,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4496,(R Z7484 u110 110),(R u15 Z729 15)⟩,⟨Z1712,Z5388,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6146,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,Z6980,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3722,Z7115,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5061 u87 87),(R Z7812 u110 110),(R u117 Z1056 117)⟩,⟨Z1973,(R Z5549 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2748 117),Z6642,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4126,(R Z7234 u110 110),(R u4 Z346 4)⟩,⟨(R Z1310 u30 30),Z5178,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2194,(R Z5722 u103 103),Z2194,Z2194⟩,⟨(R u57 Z2926 57),Z6791,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4316,Z7402,(R u68 Z581 68)⟩,⟨(R u94 Z1475 94),(R Z5303 u87 87),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u14 Z2367 14),Z5860,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3098,Z6902,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z849 65),(R Z4548 u103 103),(R Z7553 u110 110),(R u65 Z849 65)⟩,⟨Z1765,(R Z5421 u106 106),Z1765,Z1765⟩,⟨Z2610,(R Z6218 u110 110),Z2610,Z2610⟩,⟨Z3501,Z7014,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3783,Z7146,(R u68 Z166 68)⟩,⟨Z1114,Z5084,Z1114,Z1114⟩,⟨Z2032,Z5577,Z2032,Z2032⟩,⟨(R u117 Z2782 117),Z6718,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,Z4170,Z7266,Z387⟩,⟨Z1341,(R Z5205 u87 87),Z1341,Z1341⟩,⟨Z2224,(R Z5756 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z6827,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4362,Z7432,(R u14 Z657 14)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R Z5330 u106 106),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2456,Z5993,Z2456,Z2456⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6920,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z911,(R Z4584 u106 106),Z7657,Z911⟩,⟨(R u4 Z1833 4),(R Z5461 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,Z6314,Z2665,Z2665⟩,⟨Z3564,Z7041,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7071,(R u65 Z23 65)⟩,⟨Z970,Z4664,Z7715,Z970⟩,⟨(R u117 Z1907 117),Z5495,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2704,Z6430,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z219 65),Z3839,Z7180,(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R Z5127 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2080 u103 103),Z5674,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2833 117),Z6749,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4226 u87 87),Z7311,(R (R Z488 u78 78) u106 106)⟩,⟨Z1394,(R Z5233 u87 87),Z1394,Z1394⟩,⟨Z2268,Z5798,Z2268,Z2268⟩,⟨(R u57 Z3002 57),Z6864,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4414,Z7466,(R u15 Z715 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5370 u103 103),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2498,(R Z6086 u110 110),Z2498,Z2498⟩,⟨Z3355,Z6948,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,Z7090,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z4704,Z7785,(R u68 Z1010 68)⟩,⟨Z1948,Z5530,Z1948,Z1948⟩,⟨(R u53 Z2729 53),Z6578,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,Z3880,(R Z7198 u110 110),Z304⟩,⟨(R u121 Z1265 121),(R Z5153 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,Z5703,Z2145,Z2145⟩,⟨(R Z2906 u128 128),(R Z6775 u110 110),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4274 u106 106),(R Z7373 u110 110),(R u4 Z551 4)⟩,⟨Z1435,(R (R Z5274 u87 87) u106 106),Z1435,Z1435⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z5841,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R u64 Z3059 64),Z6888,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4504,Z7494,(R u15 (R u14 Z759 14) 15)⟩,⟨Z1720,Z5400,Z1720,Z1720⟩,⟨Z2581,Z6158,Z2581,Z2581⟩,⟨Z3456,(R Z6988 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3729,Z7123,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z5067 u87 87),Z7824,(R u117 Z1069 117)⟩,⟨Z1981,Z5555,Z1981,Z1981⟩,⟨(R u53 Z2754 53),Z6662,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4134,Z7241,(R u4 Z353 4)⟩,⟨(R u94 Z1315 94),Z5183,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2207,(R Z5735 u103 103),Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z6798,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4330 u106 106),(R Z7407 u110 110),(R u68 Z589 68)⟩,⟨Z1485,(R Z5310 u87 87),Z1485,Z1485⟩,⟨(R u15 Z2408 15),Z5869,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3102,Z6906,Z3102,Z3102⟩⟩,⟨⟨Z869,(R Z4563 u106 106),Z7569,Z869⟩,⟨Z1805,Z5428,Z1805,Z1805⟩,⟨Z2634,Z6246,Z2634,Z2634⟩,⟨Z3530,Z7020,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3789,(R Z7154 u110 110),(R u68 Z170 68)⟩,⟨(R u94 Z1120 94),Z5090,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2051,Z5582,Z2051,Z2051⟩,⟨(R u117 Z2786 117),Z6728,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4180,(R Z7279 u110 110),(R u65 Z418 65)⟩,⟨Z1358,(R (R Z5211 u87 87) u103 103),Z1358,Z1358⟩,⟨Z2234,(R Z5768 u106 106),Z2234,Z2234⟩,⟨(R u57 Z2951 57),Z6834,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4378 u103 103),Z7439,(R u14 Z665 14)⟩,⟨(R u63 Z1566 63),Z5335,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u64 Z2462 64),Z6010,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R u64 Z3275 64),Z6925,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z916,Z4602,(R Z7674 u110 110),Z916⟩,⟨(R u4 Z1838 4),(R Z5467 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2670,Z6330,Z2670,Z2670⟩,⟨Z3572,Z7046,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7076,(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z4676,Z7724,(R u4 Z980 4)⟩,⟨Z1925,Z5500,Z1925,Z1925⟩,⟨Z2709,Z6462,Z2709,Z2709⟩⟩,⟨⟨(R u14 Z248 14),Z3859,(R Z7184 u110 110),(R u14 Z248 14)⟩,⟨Z1224,Z5132,Z1224,Z1224⟩,⟨(R u57 Z2086 57),Z5678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2876 64),Z6755,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z493,(R Z4234 u87 87),Z7334,Z493⟩,⟨Z1410,(R Z5251 u87 87),Z1410,Z1410⟩,⟨Z2276,Z5803,Z2276,Z2276⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6871,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4474 u106 106),Z7472,(R u15 Z719 15)⟩,⟨Z1659,(R Z5376 u106 106),Z1659,Z1659⟩,⟨(R (R Z2504 u110 110) u128 128),Z6106,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3373,(R Z6955 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3707,Z7096,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4716,(R Z7792 u110 110),(R u68 Z1016 68)⟩,⟨Z1954,(R Z5538 u103 103),Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z6606,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3884,Z7203,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1274 121),Z5159,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R (R Z5711 u103 103) u106 106),Z2151,Z2151⟩,⟨(R Z2910 u128 128),Z6782,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4294,Z7386,(R u4 Z560 4)⟩,⟨Z1444,(R Z5282 u87 87),Z1444,Z1444⟩,⟨(R (R u109 Z2347 109) u125 125),Z5847,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3072,Z6893,Z3072,Z3072⟩⟩,⟨⟨(R u96 Z803 96),(R Z4520 u103 103),(R Z7518 u110 110),(R u96 Z803 96)⟩,⟨Z1729,Z5406,Z1729,Z1729⟩,⟨Z2598,Z6178,Z2598,Z2598⟩,⟨Z3467,Z7004,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3761,Z7137,(R u4 Z158 4)⟩,⟨Z1088,Z5073,Z7834,Z1088⟩,⟨Z1990,Z5567,Z1990,Z1990⟩,⟨(R u53 Z2758 53),Z6678,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4150 u106 106),Z7245,(R u68 Z367 68)⟩,⟨(R u94 Z1325 94),Z5190,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2215,(R Z5741 u103 103),Z2215,Z2215⟩,⟨(R u121 Z2936 121),Z6810,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,Z4343,(R Z7419 u110 110),Z599⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5318,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u63 Z2418 63),Z5962,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨(R u64 Z3172 64),Z6911,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z885,(R Z4570 u106 106),Z7597,Z885⟩,⟨(R Z1816 u103 103),Z5445,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2646,Z6274,Z2646,Z2646⟩,⟨Z3539,Z7028,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3801,Z7161,(R u68 Z174 68)⟩,⟨Z1135,Z5098,Z1135,Z1135⟩,⟨Z2055,(R Z5656 u103 103),Z2055,Z2055⟩,⟨Z2805,Z6734,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z427 65),(R Z4192 u87 87),(R Z7288 u110 110),(R u65 Z427 65)⟩,⟨Z1377,(R Z5218 u87 87),Z1377,Z1377⟩,⟨Z2239,(R Z5772 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z6848,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4386,Z7453,(R (R u14 Z676 14) u30 30)⟩,⟨(R u15 Z1570 15),(R Z5352 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u64 Z2466 64),Z6022,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6932,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨Z938,Z4613,(R Z7682 u110 110),Z938⟩,⟨(R u68 Z1854 68),(R Z5471 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,Z6350,Z2681,Z2681⟩,⟨Z3581,Z7050,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,Z7080,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4683,Z7770,(R u4 Z987 4)⟩,⟨Z1935,(R Z5521 u103 103),Z1935,Z1935⟩,⟨Z2715,Z6486,Z2715,Z2715⟩⟩,⟨⟨Z270,Z3868,Z7189,Z270⟩,⟨Z1235,(R (R Z5138 u103 103) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5691,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2882,(R Z6760 u110 110),Z2882,Z2882⟩⟩,⟨⟨Z535,(R Z4246 u87 87),Z7341,Z535⟩,⟨(R Z1420 u32 32),(R Z5256 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2289 u106 106),Z5808,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3027 121),Z6876,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4486,Z7477,(R u15 Z723 15)⟩,⟨(R u65 Z1694 65),Z5383,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6133,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,Z6973,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3716,Z7109,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z4724,(R Z7804 u110 110),(R u53 Z1032 53)⟩,⟨Z1966,(R Z5545 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z6622,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3892,Z7219,(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z5172,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2159,(R Z5718 u103 103),Z2159,Z2159⟩,⟨(R u57 Z2917 57),Z6787,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4304,Z7395,(R u4 Z566 4)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5295 u87 87),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u14 Z2363 14),Z5854,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3088,(R Z6897 u110 110),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z814 1),(R Z4540 u103 103),(R Z7535 u110 110),(R u1 Z814 1)⟩,⟨Z1761,Z5412,Z1761,Z1761⟩,⟨Z2606,Z6202,Z2606,Z2606⟩,⟨Z3493,Z7009,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3776,(R Z7141 u110 110),(R u68 Z162 68)⟩,⟨(R u94 Z1104 94),(R Z5078 u106 106),(R Z7843 u110 110),(R u94 Z1104 94)⟩,⟨Z2002,Z5572,Z2002,Z2002⟩,⟨(R u53 Z2762 53),Z6713,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4165,(R Z7261 u110 110),(R u68 Z377 68)⟩,⟨Z1330,(R (R Z5197 u87 87) u103 103),Z1330,Z1330⟩,⟨Z2220,(R Z5748 u103 103),Z2220,Z2220⟩,⟨(R u121 Z2943 121),Z6821,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4354,Z7428,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5324,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u109 Z2428 109),Z5978,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z6915,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨Z894,(R Z4576 u106 106),(R Z7627 u110 110),Z894⟩,⟨(R u4 Z1825 4),Z5450,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,Z6294,Z2660,Z2660⟩,⟨Z3547,Z7037,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3808,(R Z7167 u110 110),(R u65 Z202 65)⟩,⟨Z1153,(R Z5105 u106 106),Z1153,Z1153⟩,⟨Z2070,(R Z5663 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2809 53),Z6740,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R Z4200 u87 87),Z7298,Z440⟩,⟨Z1385,(R (R Z5224 u87 87) u103 103),Z1385,Z1385⟩,⟨Z2243,(R Z5777 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2976 121),(R Z6852 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4398,(R Z7457 u110 110),(R u15 Z707 15)⟩,⟨(R u96 Z1580 96),Z5357,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2470 64),Z6046,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3333,Z6938,Z3333,Z3333⟩⟩,⟨⟨Z947,Z4652,(R Z7701 u110 110),Z947⟩,⟨(R u68 Z1862 68),Z5478,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2694,Z6382,Z2694,Z2694⟩,⟨Z3586,Z7057,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7065,(R u65 Z20 65)⟩,⟨Z967,Z4659,(R Z7708 u110 110),Z967⟩,⟨(R u53 Z1887 53),Z5491,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2700,Z6414,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z213 65),Z3833,Z7176,(R u65 Z213 65)⟩,⟨Z1205,Z5111,Z1205,Z1205⟩,⟨(R Z2077 u103 103),(R Z5669 u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u63 (R u53 Z2820 53) 63),Z6745,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨Z464,(R (R Z4216 u87 87) u106 106),(R Z7303 u110 110),Z464⟩,⟨Z1391,(R Z5230 u87 87),Z1391,Z1391⟩,⟨Z2254,(R Z5784 u106 106),Z2254,Z2254⟩,⟨Z2999,(R Z6859 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z712 15),Z4408,Z7463,(R u15 Z712 15)⟩,⟨(R u96 Z1638 96),(R Z5364 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2485,Z6074,Z2485,Z2485⟩,⟨Z3351,Z6943,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3682,Z7087,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z4698,Z7782,(R u68 Z1004 68)⟩,⟨Z1944,Z5527,Z1944,Z1944⟩,⟨(R u53 Z2722 53),(R Z6518 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3877,Z7195,(R Z280 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5148 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,Z5699,Z2138,Z2138⟩,⟨Z2898,Z6770,Z2898,Z2898⟩⟩,⟨⟨(R Z545 u79 79),Z4266,(R Z7366 u110 110),(R Z545 u79 79)⟩,⟨(R u96 Z1427 96),(R (R Z5270 u87 87) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2294 u106 106),Z5838,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3041 121),Z6885,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4498,Z7486,(R u15 Z730 15)⟩,⟨Z1713,Z5397,Z1713,Z1713⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6150,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,Z6983,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3725,Z7116,(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),(R (R Z5062 u87 87) u103 103),(R Z7813 u110 110),(R u117 Z1058 117)⟩,⟨(R Z1974 u110 110),Z5552,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2751 117),Z6646,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4128,Z7235,(R u4 Z347 4)⟩,⟨(R Z1311 u30 30),Z5179,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2196,(R Z5723 u103 103),Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z6793,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4322,Z7404,(R u68 Z583 68)⟩,⟨(R u94 Z1476 94),(R Z5305 u87 87),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u14 Z2368 14),Z5863,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3099 u128 128),Z6903,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4556 u106 106),(R Z7557 u110 110),(R u65 Z851 65)⟩,⟨Z1782,Z5424,Z1782,Z1782⟩,⟨Z2611,Z6222,Z2611,Z2611⟩,⟨Z3503,Z7017,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3784,(R Z7148 u110 110),(R u68 Z167 68)⟩,⟨(R u94 Z1116 94),Z5085,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2033,Z5578,Z2033,Z2033⟩,⟨(R u117 Z2783 117),Z6719,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4174,(R Z7268 u110 110),(R u1 Z389 1)⟩,⟨Z1346,(R Z5206 u87 87),Z1346,Z1346⟩,⟨Z2225,(R Z5757 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2948 57),Z6830,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z659 14),Z4364,Z7435,(R u14 Z659 14)⟩,⟨Z1553,Z5331,Z1553,Z1553⟩,⟨(R u64 Z2457 64),Z5998,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6921,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z913,Z4596,Z7661,Z913⟩,⟨(R u4 Z1834 4),(R Z5462 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,Z6318,Z2666,Z2666⟩,⟨Z3566,Z7042,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7073,(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4666,(R Z7719 u110 110),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5496,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2705,(R Z6434 u110 110),Z2705,Z2705⟩⟩,⟨⟨Z228,Z3840,Z7181,Z228⟩,⟨Z1221,(R Z5128 u106 106),Z1221,Z1221⟩,⟨(R Z2081 u103 103),Z5675,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R (R Z2857 u87 87) u103 103) u127 127),Z6750,(R (R (R Z2857 u87 87) u103 103) u127 127),(R (R (R Z2857 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4228 u87 87),(R Z7316 u110 110),(R Z490 u106 106)⟩,⟨Z1396,(R (R Z5247 u87 87) u103 103),Z1396,Z1396⟩,⟨Z2273,Z5799,Z2273,Z2273⟩,⟨(R u57 Z3003 57),(R Z6865 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4416,Z7468,(R u15 Z716 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5371 u103 103),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6090,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3357,Z6950,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,(R Z7091 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z4713,(R Z7787 u110 110),(R u68 Z1012 68)⟩,⟨Z1949,(R Z5535 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2732 53),Z6581,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3881,Z7199,(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1268 121),(R Z5154 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2147,Z5705,Z2147,Z2147⟩,⟨(R Z2907 u128 128),Z6776,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4286,(R Z7379 u110 110),(R u4 Z554 4)⟩,⟨Z1436,(R (R Z5275 u87 87) u106 106),Z1436,Z1436⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5843,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R u64 Z3069 64),Z6889,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4506,Z7503,(R u15 (R u14 Z760 14) 15)⟩,⟨Z1723,Z5401,Z1723,Z1723⟩,⟨Z2582,Z6162,Z2582,Z2582⟩,⟨Z3458,Z6989,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3730,(R Z7124 u110 110),(R u4 Z154 4)⟩,⟨(R Z1070 u87 87),(R Z5069 u87 87),Z7825,(R Z1070 u87 87)⟩,⟨Z1982,Z5556,Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z6666,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4136,Z7242,(R u68 Z361 68)⟩,⟨Z1316,Z5185,Z1316,Z1316⟩,⟨Z2210,(R Z5736 u103 103),Z2210,Z2210⟩,⟨(R u121 Z2932 121),Z6800,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4332 u106 106),Z7408,(R u68 Z590 68)⟩,⟨Z1487,Z5313,Z1487,Z1487⟩,⟨(R u63 Z2409 63),Z5954,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R Z3103 u128 128),Z6908,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z873,(R Z4564 u106 106),(R Z7574 u110 110),Z873⟩,⟨(R Z1813 u103 103),Z5429,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2635,Z6250,Z2635,Z2635⟩,⟨Z3531,(R Z7023 u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3793,Z7155,(R u68 Z171 68)⟩,⟨(R u94 Z1122 94),(R Z5092 u106 106),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2052,Z5584,Z2052,Z2052⟩,⟨(R u117 Z2787 117),Z6731,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4182,Z7280,(R u65 Z421 65)⟩,⟨Z1363,(R (R Z5212 u87 87) u106 106),Z1363,Z1363⟩,⟨Z2236,(R Z5769 u106 106),Z2236,Z2236⟩,⟨(R u57 Z2952 57),(R Z6835 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4380 u103 103),(R Z7440 u110 110),(R u14 Z667 14)⟩,⟨(R u15 Z1567 15),Z5336,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2463,(R Z6013 u110 110),Z2463,Z2463⟩,⟨(R u64 Z3276 64),Z6926,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z917,Z4604,Z7675,Z917⟩,⟨(R u68 Z1848 68),(R Z5468 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,(R Z6334 u110 110),Z2671,Z2671⟩,⟨Z3574,Z7047,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z7077,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4678,(R Z7727 u110 110),(R u4 Z982 4)⟩,⟨Z1929,Z5503,Z1929,Z1929⟩,⟨Z2710,Z6470,Z2710,Z2710⟩⟩,⟨⟨Z251,Z3860,Z7185,Z251⟩,⟨(R u96 Z1226 96),Z5134,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2091 57),Z5687,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 Z2877 64),Z6756,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4238 u87 87),Z7337,(R u15 Z512 15)⟩,⟨(R Z1415 u32 32),(R Z5252 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2278,Z5804,Z2278,Z2278⟩,⟨(R u57 Z3013 57),Z6872,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4476 u106 106),Z7474,(R u15 Z720 15)⟩,⟨(R u1 Z1663 1),(R Z5378 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),Z6110,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3375,Z6956,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3710,Z7098,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z4721,Z7797,Z1018⟩,⟨Z1957,(R Z5540 u103 103),Z1957,Z1957⟩,⟨(R u117 Z2738 117),Z6610,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3885,Z7206,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1276 121),Z5161,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2154,(R (R Z5713 u103 103) u106 106),Z2154,Z2154⟩,⟨(R Z2911 u128 128),Z6784,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4298,(R Z7388 u110 110),(R u4 Z561 4)⟩,⟨Z1447,(R Z5292 u87 87),Z1447,Z1447⟩,⟨Z2359,Z5848,Z2359,Z2359⟩,⟨Z3076,Z6894,Z3076,Z3076⟩⟩,⟨⟨(R u96 Z804 96),(R Z4528 u103 103),Z7519,(R u96 Z804 96)⟩,⟨Z1734,Z5408,Z1734,Z1734⟩,⟨Z2600,Z6182,Z2600,Z2600⟩,⟨Z3488,(R Z7005 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3762,Z7138,(R u68 Z159 68)⟩,⟨(R Z1098 u30 30),Z5074,(R Z7837 u110 110),(R Z1098 u30 30)⟩,⟨Z1995,Z5568,Z1995,Z1995⟩,⟨(R u53 Z2759 53),Z6682,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4151 u106 106),Z7257,(R u68 Z371 68)⟩,⟨(R u94 Z1326 94),(R Z5193 u87 87),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2216,(R Z5743 u103 103),Z2216,Z2216⟩,⟨(R u121 Z2937 121),(R Z6814 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4344,Z7420,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5320,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u15 Z2419 15),Z5966,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R (R Z3183 u30 30) u61 61),Z6912,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨Z887,(R Z4572 u106 106),(R Z7601 u110 110),Z887⟩,⟨(R Z1817 u103 103),Z5447,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2647,(R Z6278 u110 110),Z2647,Z2647⟩,⟨Z3540,(R Z7031 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3803,(R Z7163 u110 110),(R u1 Z176 1)⟩,⟨Z1137,Z5100,Z1137,Z1137⟩,⟨Z2056,(R Z5659 u103 103),Z2056,Z2056⟩,⟨Z2806,Z6736,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R Z4194 u87 87),Z7290,(R u65 Z428 65)⟩,⟨Z1379,(R Z5219 u87 87),Z1379,Z1379⟩,⟨Z2240,(R Z5774 u106 106),Z2240,Z2240⟩,⟨(R u57 Z2956 57),Z6849,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4388,Z7454,(R (R u14 Z677 14) u30 30)⟩,⟨(R u63 Z1571 63),(R Z5353 u106 106),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2467,Z6034,Z2467,Z2467⟩,⟨Z3317,Z6934,Z3317,Z3317⟩⟩,⟨⟨Z940,Z4614,(R Z7683 u110 110),Z940⟩,⟨(R u68 Z1857 68),Z5474,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2690,Z6358,Z2690,Z2690⟩,⟨Z3582,Z7051,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3674,Z7082,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4684,Z7771,(R u4 Z989 4)⟩,⟨Z1937,(R Z5522 u106 106),Z1937,Z1937⟩,⟨Z2716,Z6498,Z2716,Z2716⟩⟩,⟨⟨(R Z275 u78 78),Z3873,Z7190,(R Z275 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5141 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z5693,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2891,Z6761,Z2891,Z2891⟩⟩,⟨⟨(R Z540 u79 79),(R Z4248 u87 87),Z7344,(R Z540 u79 79)⟩,⟨(R u96 Z1421 96),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2290 u106 106),Z5809,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3028 121),(R Z6878 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4487,(R Z7479 u110 110),(R u15 Z724 15)⟩,⟨(R u65 Z1698 65),Z5384,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6134,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3417,Z6976,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3718,Z7110,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5057 u87 87),Z7805,(R u53 Z1038 53)⟩,⟨Z1969,(R Z5546 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2744 117),Z6630,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3915,(R Z7223 u110 110),(R u4 Z340 4)⟩,⟨Z1282,Z5174,Z1282,Z1282⟩,⟨Z2161,(R Z5719 u103 103),Z2161,Z2161⟩,⟨(R u57 Z2920 57),Z6788,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4306,Z7398,(R u68 Z574 68)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5296 u87 87),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u14 Z2364 14),Z5855,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3092,Z6898,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z840 65),(R Z4542 u103 103),Z7536,(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5413,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,Z6206,Z2607,Z2607⟩,⟨Z3495,Z7010,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3778,Z7142,(R u68 Z163 68)⟩,⟨(R u94 Z1107 94),Z5079,(R Z7844 u110 110),(R u94 Z1107 94)⟩,⟨Z2003,Z5573,Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z6715,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4166,Z7262,(R u68 Z378 68)⟩,⟨(R u94 Z1331 94),(R (R Z5198 u87 87) u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2221,(R Z5750 u103 103),Z2221,Z2221⟩,⟨(R u121 Z2944 121),Z6823,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4356,Z7429,(R u14 Z653 14)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5325,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5981,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6917,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z897,(R Z4578 u106 106),(R Z7639 u110 110),Z897⟩,⟨(R u4 Z1827 4),Z5451,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,Z6298,Z2661,Z2661⟩,⟨Z3550,Z7038,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3809,(R Z7168 u110 110),(R u65 Z206 65)⟩,⟨Z1155,Z5106,Z1155,Z1155⟩,⟨Z2071,(R Z5665 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2810 53),Z6741,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4206 u87 87),Z7299,(R u14 Z446 14)⟩,⟨Z1386,(R (R Z5225 u87 87) u106 106),Z1386,Z1386⟩,⟨Z2244,(R Z5779 u106 106),Z2244,Z2244⟩,⟨(R u121 Z2977 121),Z6853,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4400,Z7458,(R u15 Z708 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5359,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u64 Z2471 64),Z6050,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3335,Z6939,Z3335,Z3335⟩⟩,⟨⟨Z952,Z4654,Z7702,Z952⟩,⟨(R u68 Z1863 68),Z5479,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2696,(R Z6386 u110 110),Z2696,Z2696⟩,⟨Z3589,Z7059,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38826 ok38826)
