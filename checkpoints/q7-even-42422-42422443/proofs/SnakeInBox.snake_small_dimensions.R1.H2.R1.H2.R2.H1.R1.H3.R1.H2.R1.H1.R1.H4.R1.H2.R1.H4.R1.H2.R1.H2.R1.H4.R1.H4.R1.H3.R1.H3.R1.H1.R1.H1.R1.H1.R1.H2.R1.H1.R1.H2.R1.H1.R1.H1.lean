import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33869 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260687) (lf 855780690384781344) (lf 155653)) (node (lf 56628003266595) (lf 136348368306260) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216672799) (lf 14362214486) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451359) (lf 639588115048153100) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 11476770955) (lf 3522875) (lf 7674701309857208188966) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 963857187447930910) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 119854284406874) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 7674512145478718750734) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840614172431630340) (lf 3391851) (lf 990910678028714046) (lf 83418980840614172431630340)) (node (lf 11215841098488869093392) (lf 9371927869829187059758) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523106831) (lf 138003474448404) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 1044916484389994516) (lf 16040714415) (lf 16040714415))) (node (node (lf 52229017165851) (lf 102263507337270) (lf 52229017165851) (lf 52229017165851)) (node (lf 31339772813353) (lf 113262180548666) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641372183) (lf 1022420480646676518) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114393) (lf 7305757412386998288406) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1335443) (lf 3178785) (lf 972880879511109664) (lf 1335443)) (node (lf 3288670247) (lf 138547391594608) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 17046683744) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 990874390789013516) (lf 1876195) (lf 1876195))) (node (node (lf 1171471) (lf 3375437) (lf 7231979457584931782704) (lf 1171471)) (node (lf 130304812884133) (lf 9150611968144450551838) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 1022399588180606988) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 1044913185855062030) (lf 1958125) (lf 1958125))) (node (node (lf 118208171532435) (lf 3506547) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405347) (lf 12080283700) (lf 3691405347) (lf 3691405347)) (node (lf 1071971074416623758) (lf 15233974298) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 811091) (lf 7010609506107596963860) (lf 811091) (lf 811091))) (node (node (lf 52231030431759) (lf 102263507550266) (lf 52231030431759) (lf 52231030431759)) (node (lf 136351858360472) (lf 963872581281824826) (lf 136351858360472) (lf 136351858360472)) (node (lf 66526963769431) (lf 1044959919931719728) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 107756703186970) (lf 2056379) (lf 2056379)))) (node (node (node (lf 581639) (lf 3457325) (lf 120960775290912) (lf 581639)) (node (lf 12416589993) (lf 86867056181278) (lf 12416589993) (lf 12416589993)) (node (lf 918844288368394372) (lf 8412643151291691417676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003056068993060733092) (lf 972854491231813644) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600842263877932630150) (lf 3424599) (lf 7674692312553558081592) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 11543511084) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 1044959917515800588) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 792711606051405838) (lf 8389533805) (lf 8389533805))) (node (node (lf 5973155865) (lf 3473789) (lf 5973155865) (lf 5973155865)) (node (lf 93091568007182266614972436) (lf 9150548929844295155764) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 941365585509941392) (lf 15235514394) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131093) (lf 1044916484390502420) (lf 8121131093) (lf 8121131093))) (node (node (lf 87650737709102135901454371) (lf 14362001415) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1126003273486450858) (lf 13690896460) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12765696389844703002698) (lf 124809335242812) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902398014) (lf 855787287454646298) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1187973) (lf 3506485) (lf 7674728330355460833316) (lf 1187973)) (node (lf 11611234443) (lf 10603986974) (lf 11611234443) (lf 11611234443)) (node (lf 118211393151171) (lf 1117010363385823316) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 7674692288364302270476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940559) (lf 3490145) (lf 7674737350748855124028) (lf 14026940559)) (node (lf 131403384938639) (lf 9371783754641110941742) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 137998239514638) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 828743699054936084) (lf 1957999) (lf 1957999))) (node (node (lf 2214813709) (lf 837764097616855084) (lf 2214813709) (lf 2214813709)) (node (lf 9002839869819446395028) (lf 14630469686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 15235514400) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 855766396733489174) (lf 8121147479) (lf 8121147479))) (node (node (lf 95119098552483) (lf 1089648) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021037) (lf 136353267253326) (lf 139100906021037) (lf 139100906021037)) (node (lf 16913244364) (lf 124809335324742) (lf 16913244364) (lf 16913244364)) (node (lf 3416479) (lf 14764720154) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 96763331870752) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1035945571099918422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866527) (lf 14630518874) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364353055) (lf 6493920523659648335884) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 909820592747806859) (lf 3178821) (lf 120957419896870) (lf 909820592747806859)) (node (lf 103915728511147) (lf 963857188119035934) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 9372063002007264231514) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 675618011578810382) (lf 909421) (lf 909421))) (node (node (lf 98966046916740) (lf 3285391) (lf 972891875030270032) (lf 98966046916740)) (node (lf 97318524526737) (lf 12080037940) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364581849158054887438) (lf 124804636295190) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129454063665) (lf 990882087907393556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 34636831121423) (lf 1105974) (lf 34636831121423) (lf 34636831121423)) (node (lf 66524279136281) (lf 12483035194) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441748167) (lf 936839988602601510) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712016089) (lf 7674701301061115166742) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1089541) (lf 3178789) (lf 936853181466918944) (lf 1089541)) (node (lf 3825541157) (lf 95668115193886) (lf 3825541157) (lf 3825541157)) (node (lf 14161600707) (lf 138553766936676) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 828739301008424972) (lf 1876069) (lf 1876069))) (node (node (lf 81605370651179753903570950) (lf 3490125) (lf 855780692532379696) (lf 81605370651179753903570950)) (node (lf 8707709976289488486564) (lf 95669054717996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521035) (lf 1022408384273760268) (lf 6107521035) (lf 6107521035)) (node (lf 1941675) (lf 936826793187606542) (lf 1941675) (lf 1941675))) (node (node (lf 963857191877664902) (lf 3408249) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12148170899) (lf 125356405981236) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 124806381305882) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 846758100114833428) (lf 2007267) (lf 2007267))) (node (node (lf 10671538318) (lf 13690830853) (lf 10671538318) (lf 10671538318)) (node (lf 33539064422427) (lf 9150566947541339553850) (lf 33539064422427) (lf 33539064422427)) (node (lf 103972048106303450790821912) (lf 1022435875017654328) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065756220) (lf 6308495386) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1630343) (lf 3440943) (lf 127550328913952) (lf 1630343)) (node (lf 1400875) (lf 1035914782559354910) (lf 1400875) (lf 1400875)) (node (lf 1026932878649892996) (lf 963883577471844430) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 6493992581253686394892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140973581) (lf 3342681) (lf 8560136028093227171896) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 136350985551916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12248998395249496195084) (lf 137998238957582) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315693645) (lf 846754801579950094) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416393365) (lf 3383707) (lf 12416393365) (lf 12416393365)) (node (lf 103915996995733) (lf 9371972909123995729972) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 127558583386138) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 828744798566563862) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476983971) (lf 14630469639) (lf 11476983971) (lf 11476983971)) (node (lf 4094124085) (lf 125358016593996) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825607806998102042) (lf 124809335259198) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204511707326) (lf 120958896013338) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1253521) (lf 3473719) (lf 6789194543922755797030) (lf 1253521)) (node (lf 12550758563) (lf 136350046027806) (lf 12550758563) (lf 12550758563)) (node (lf 7896134315035445444742) (lf 1117018059967332436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243913) (lf 8560136003903971360780) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1204243) (lf 3424613) (lf 7969930291925018607676) (lf 1204243)) (node (lf 8781442908838841073806) (lf 117659421818926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 124804502126612) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 120956211380244) (lf 7584210991) (lf 7584210991))) (node (node (lf 4093861901) (lf 95666437537838) (lf 4093861901) (lf 4093861901)) (node (lf 34638441930791) (lf 917558) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308436063486623812) (lf 16845094944) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800631) (lf 82469680578582) (lf 8523800631) (lf 8523800631))) (node (node (lf 125906229436579) (lf 16644087928) (lf 125906229436579) (lf 125906229436579)) (node (lf 138551150198964) (lf 14630469716) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690034719) (lf 124808529166416) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178761) (lf 936838887815544864) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 972878680487821344) (lf 1138821)) (node (lf 127005338427555) (lf 1035953267681312868) (lf 127005338427555) (lf 127005338427555)) (node (lf 139650796044446) (lf 136354072559706) (lf 139650796044446) (lf 139650796044446)) (node (lf 53332287299617) (lf 7674512144379207122956) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 7010609521500759752752) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 8412697169198452523038) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399365) (lf 126451354222688) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 675618015739559950) (lf 909411) (lf 909411))) (node (node (lf 47832446984211) (lf 3457393) (lf 47832446984211) (lf 47832446984211)) (node (lf 97318457409680) (lf 102266661453876) (lf 97318457409680) (lf 97318457409680)) (node (lf 131405666967751) (lf 1022420479572934678) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510795824) (lf 7010555462912068419604) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 34636696870935) (lf 126452763508790) (lf 34636696870935) (lf 34636696870935)) (node (lf 11511308765289750265880) (lf 136351925076026) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 118761685926038) (lf 1044959919260631078) (lf 118761685926038) (lf 118761685926038)) (node (lf 1121530463204868280) (lf 990906277297782806) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 565253) (lf 3326245) (lf 936856480001851424) (lf 565253)) (node (lf 7046897705) (lf 98966650126366) (lf 7046897705) (lf 7046897705)) (node (lf 55531042086981) (lf 138553901154406) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598382910851810972958756) (lf 120955674509324) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 96217938927759) (lf 3342673) (lf 7969930285327948841008) (lf 96217938927759)) (node (lf 8707709976289488437388) (lf 102266124582956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 1022421578413490188) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 7305658328797149446158) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 3506553) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 124807186710554) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056371) (lf 855765299369590804) (lf 2056371) (lf 2056371))) (node (node (lf 2214846489) (lf 13825064965) (lf 2214846489) (lf 2214846489)) (node (lf 94905178115550791936065562) (lf 8486529196882861523002) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043033) (lf 101161714303032) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549821) (lf 855775192826560538) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 598033) (lf 3211569) (lf 7231916400593078714404) (lf 598033)) (node (lf 3959808043) (lf 8043618172535514284062) (lf 3959808043) (lf 3959808043)) (node (lf 56630687948871) (lf 9371927887421373104206) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 6936768482219049484300) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 3473755) (lf 936849883871707192) (lf 2214731789)) (node (lf 97318524477583) (lf 1135001672419770412) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531337228) (lf 1022413881966198798) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315497005) (lf 936826794127523854) (lf 7315497005) (lf 7315497005))) (node (node (lf 3959676955) (lf 3506559) (lf 3959676955) (lf 3959676955)) (node (lf 101716973625493) (lf 9372080995515052818484) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 124806918242336) (lf 5704933395) (lf 5704933395)) (node (lf 16980582645) (lf 936831191234068502) (lf 16980582645) (lf 16980582645))) (node (node (lf 1351717) (lf 1106016) (lf 1351717) (lf 1351717)) (node (lf 8389107771) (lf 138552156323916) (lf 8389107771) (lf 8389107771)) (node (lf 137453719216330) (lf 1022425980218163268) (lf 137453719216330) (lf 137453719216330)) (node (lf 2081016) (lf 120959030247450) (lf 2081016) (lf 2081016)))) (node (node (node (lf 1646745) (lf 3227961) (lf 8560081975002093977638) (lf 1646745)) (node (lf 26941055131661) (lf 8043699237328807100446) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466157489704943750) (lf 9371927891819419615318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 990906276626694156) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10134659219) (lf 3408231) (lf 990910677894496316) (lf 10134659219)) (node (lf 1450033) (lf 126455514972206) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 1022418280415428628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 792714901499150356) (lf 8523735119) (lf 8523735119))) (node (node (lf 4093812749) (lf 11677319175) (lf 4093812749) (lf 4093812749)) (node (lf 34638307680279) (lf 117654187327542) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544308436063486509076) (lf 1022420480512458788) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 7010555464011580047382) (lf 2039929) (lf 2039929))) (node (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638576148527) (lf 917588) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 118753900347480) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293449) (lf 882796790993436704) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3326231) (lf 855787287454646304) (lf 1204359)) (node (lf 1035923583082487942) (lf 1144039658738401380) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4765294659) (lf 15435874400) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 675616911664529420) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 774698310208405636) (lf 3260743) (lf 7969840213335401267248) (lf 774698310208405636)) (node (lf 103915728511117) (lf 1026907583170740254) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 15234719776) (lf 15638077641) (lf 15638077641)) (node (lf 811083) (lf 855761998686928910) (lf 811083) (lf 811083))) (node (node (lf 84023517546404981246148614) (lf 3359091) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 837768494254080052) (lf 3691421747) (lf 3691421747)) (node (lf 1071971074416656582) (lf 124809334931478) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 958515) (lf 7674674278363839266836) (lf 958515) (lf 958515))) (node (node (lf 52231030431771) (lf 12483338298) (lf 52231030431771) (lf 52231030431771)) (node (lf 101716906541208) (lf 8043708259921224646714) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 1022431476434206768) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 96760244731930) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1613957) (lf 3260711) (lf 120959567183904) (lf 1613957)) (node (lf 15637749927) (lf 810734801861902366) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115943860034904068) (lf 17046683760) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474179749) (lf 828739301008474124) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198697611) (lf 3473749) (lf 972874282844225584) (lf 113811198697611)) (node (lf 34637904994343) (lf 113261241024556) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 1022435872064864268) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 7010555459613533536270) (lf 1663147) (lf 1663147))) (node (node (lf 3825410069) (lf 3375485) (lf 3825410069) (lf 3825410069)) (node (lf 31339638464533) (lf 98962489638964) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461164236816) (lf 124807857881114) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1126034062429536434) (lf 990910675210141716) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 6509830169) (lf 688135) (lf 6509830169) (lf 6509830169)) (node (lf 105015911276715) (lf 1144016568390123578) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117012018962432152) (lf 1022431477239513148) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9335178535360133824700) (lf 96763331870746) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1187975) (lf 3375413) (lf 990893084097576996) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 113260301500446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118210990497987) (lf 9150611994532729618510) (lf 118210990497987) (lf 118210990497987)) (node (lf 1044962122311188646) (lf 792710506539778060) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5436088337) (lf 3375457) (lf 7674701321951836094524) (lf 5436088337)) (node (lf 105015105904807) (lf 95663954509870) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 936826794463068174) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 6789077440436839301140) (lf 16980484301) (lf 16980484301))) (node (node (lf 6107389979) (lf 10603446277) (lf 6107389979) (lf 6107389979)) (node (lf 134702322458773) (lf 13690830902) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 124807723647008) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 747680004065984534) (lf 16980549813) (lf 16980549813))) (node (node (lf 88253503491431971867082756) (lf 15435874309) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 119860592590926) (lf 8389107757) (lf 8389107757)) (node (lf 138553297944780) (lf 124807723860036) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227907) (lf 120960238354458) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006739467) (lf 3391803) (lf 7010609516003201613862) (lf 1006739467)) (node (lf 33538124849165) (lf 8043708244528061857822) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286983) (lf 9150611998930776129622) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899593) (lf 666610811921399822) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161207443) (lf 3211625) (lf 1044938474623057980) (lf 14161207443)) (node (lf 62125695688745) (lf 139649654702126) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854107422429315212) (lf 936830092997951508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 936830091722489876) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302559) (lf 12080021509) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855654) (lf 139646433230902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 124805576376356) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543863466033208) (lf 7969822184643240591382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8412526040113757855876) (lf 112159112200268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705583) (lf 119861129461846) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 15235514462) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 91265773649952) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 936845484885409824) (lf 548869)) (node (lf 56628540137507) (lf 117656804655190) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823216607263) (lf 136353804124246) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364418639) (lf 666609712409772044) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13624254603) (lf 3195197) (lf 990896382766727206) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 86867861733406) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 1144034160576036954) (lf 5973352521) (lf 5973352521)) (node (lf 9150634525732254580904) (lf 990873291411587086) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516071190675) (lf 3457387) (lf 972881979425620030) (lf 99516071190675)) (node (lf 11216124826914795094032) (lf 95665028595758) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232238784527) (lf 81370505003028) (lf 52232238784527) (lf 52232238784527)) (node (lf 1144045712428351662) (lf 6936714443421567451156) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 18144022421519) (lf 442373) (lf 18144022421519) (lf 18144022421519)) (node (lf 31339772813337) (lf 12482936890) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 1022421580158320678) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114361) (lf 7969840199041750106134) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597587) (lf 3244321) (lf 120958896013344) (lf 1597587)) (node (lf 3825541159) (lf 1144050653720461432) (lf 3825541159) (lf 3825541159)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 675616916227932172) (lf 1892579) (lf 1892579))) (node (node (lf 43433863553039) (lf 3391821) (lf 7305766433879904206896) (lf 43433863553039)) (node (lf 130303739076749) (lf 9298185920734395400222) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107537483) (lf 124803965206540) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 792711602964267022) (lf 1941731) (lf 1941731))) (node (node (lf 711652314142883974) (lf 3539315) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959840803) (lf 117659824472116) (lf 3959840803) (lf 3959840803)) (node (lf 1071970524325265550) (lf 16844587034) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811059) (lf 7674692292762348781588) (lf 811059) (lf 811059))) (node (node (lf 86441664369572614550798358) (lf 1026922978548154426) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1116994424494424216) (lf 963872582355566650) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287348761) (lf 1022420481854636088) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072701) (lf 114354578259994) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1171591) (lf 3522861) (lf 118753564753952) (lf 1171591)) (node (lf 15637815465) (lf 963857187447685150) (lf 15637815465) (lf 15637815465)) (node (lf 8412634141899923931268) (lf 1026932871938179148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 120955674558476) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574581174406) (lf 3178841) (lf 7969840217733447778360) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 125355869110316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 1022398488803180558) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7010609502809062080526) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268893333) (lf 3506557) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025196665124454420) (lf 981883681256456244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912791199888) (lf 16846127130) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121131061) (lf 82465519779862) (lf 8121131061) (lf 8121131061))) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (node (lf 1126004372998078634) (lf 117661435084876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765696389844703002650) (lf 138003474776124) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544365527102) (lf 882808885621522458) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1253509) (lf 3522869) (lf 990899681167441956) (lf 1253509)) (node (lf 11745452195) (lf 125354929586206) (lf 11745452195) (lf 11745452195)) (node (lf 127007486173379) (lf 7516979284) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 7969840193544191967244) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 3514795) (lf 7969885255928744820796) (lf 11879456909)) (node (lf 131404458745999) (lf 112161863598126) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960662733) (lf 1044959917650018318) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 846758097832853524) (lf 7584211047) (lf 7584211047))) (node (node (lf 4093911067) (lf 11543085061) (lf 4093911067) (lf 4093911067)) (node (lf 9002857884217955877012) (lf 786486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 16846127136) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 936831191234117654) (lf 8121147447) (lf 8121147447))) (node (node (lf 99517145063587) (lf 917511) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 138552290541646) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034775) (lf 124807858077766) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 127558113624090) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 846777889042399264) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1117010364392734806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551768223) (lf 125358956118106) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332690018385) (lf 6936642381429482881036) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155085) (lf 3195205) (lf 6936804530807277813808) (lf 1155085)) (node (lf 97318390292621) (lf 9150548917749667250206) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 1035953265466703968) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 6124994650483552600078) (lf 893027) (lf 893027))) (node (node (lf 98966248267908) (lf 3375473) (lf 120960238469200) (lf 98966248267908)) (node (lf 797232803100295312) (lf 98962489393204) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929465358) (lf 124804636344342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 6494001592850987663380) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 52229017165839) (lf 112159112134710) (lf 52229017165839) (lf 52229017165839)) (node (lf 66524279119913) (lf 125356808634426) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748119) (lf 124809335062566) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712016057) (lf 990896381692985366) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 106501) (lf 3195173) (lf 972881979022753824) (lf 106501)) (node (lf 7046766629) (lf 7895990176750040891422) (lf 7046766629) (lf 7046766629)) (node (lf 14161633475) (lf 139653278580836) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 846753699786342412) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723237347941498886) (lf 3440975) (lf 990899681972748336) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 98967589650476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99739700883462732043010058) (lf 1022413881831981068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958115) (lf 120955808776206) (lf 1958115) (lf 1958115))) (node (node (lf 963857191810515078) (lf 3424633) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824099) (lf 126455917625396) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192783) (lf 101161713991706) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 8560136008302017871892) (lf 2007251) (lf 2007251))) (node (node (lf 12751986838) (lf 13691297868) (lf 12751986838) (lf 12751986838)) (node (lf 94905178124558541550665770) (lf 9298140900131284402234) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584074776) (lf 972878682836893752) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065690684) (lf 127550328406042) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 139271) (lf 3457327) (lf 990883188492779556) (lf 139271)) (node (lf 3154485291) (lf 1134993975837900830) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 9371909873022863589454) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 990882087370522636) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731791) (lf 3359067) (lf 7674701319752812838968) (lf 2214731791)) (node (lf 105015240155307) (lf 138550008840236) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827885064449117683724) (lf 124804099473422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693613) (lf 990896381156114446) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563877013) (lf 3408255) (lf 14563877013) (lf 14563877013)) (node (lf 99517816152213) (lf 9150620987438333214772) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 124805575901216) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 846759197344481302) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013854883) (lf 786437) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860085) (lf 126457528238156) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733439179) (lf 138003474792510) (lf 121510733439179) (lf 121510733439179)) (node (lf 17114833145) (lf 103360401735706) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1384593) (lf 3522871) (lf 6936768496512700645414) (lf 1384593)) (node (lf 12550758539) (lf 138549069316126) (lf 12550758539) (lf 12550758539)) (node (lf 8486430125394151096454) (lf 1117019159478976596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 7674701295563557027852) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1543675923) (lf 3457381) (lf 990906279847919676) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 119858445107246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 1022407285298987028) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 81370168901652) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214764557) (lf 837765197128482862) (lf 2214764557) (lf 2214764557)) (node (lf 34638441930775) (lf 16643981366) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544182333624451366932) (lf 127558583386144) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798679) (lf 7674593214670058078230) (lf 7986798679) (lf 7986798679))) (node (node (lf 99517413531813) (lf 16912449541) (lf 99517413531813) (lf 99517413531813)) (node (lf 138551150198956) (lf 786516) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690001999) (lf 1044959922079203408) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211529) (lf 120957285204000) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 120958627545120) (lf 1204357)) (node (lf 783718705347707014) (lf 1117018060839911524) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1144019321196232862) (lf 138553095848026) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401457315920) (lf 990873291277369356) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112709673787531) (lf 3162439) (lf 7231970450385677025328) (lf 112709673787531)) (node (lf 103915728511141) (lf 981871587702292510) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 1117019159478976608) (lf 14564270277) (lf 14564270277)) (node (lf 1007727) (lf 78067473268750) (lf 1007727) (lf 1007727))) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318457376912) (lf 7896044232040197341236) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858267791) (lf 1022424877619511318) (lf 114912858267791) (lf 114912858267791)) (node (lf 974965) (lf 990888684977258516) (lf 974965) (lf 974965))) (node (node (lf 52228882915351) (lf 8926396470) (lf 52228882915351) (lf 52228882915351)) (node (lf 11511308765289616048152) (lf 138550948364346) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 972895731106496662) (lf 1022420481317765168) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1024123) (lf 936831192174034966) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1155205) (lf 3162407) (lf 120959432949792) (lf 1155205)) (node (lf 11342766245) (lf 7527082316872943042590) (lf 11342766245) (lf 11342766245)) (node (lf 97926090784102505085681668) (lf 139653412798566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 76972122390540) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113810124972175) (lf 3375445) (lf 990906279042613296) (lf 113810124972175)) (node (lf 1433647) (lf 8043618180232095678508) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1022424876948422668) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 7674593210272011567118) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 3539321) (lf 3825410071) (lf 3825410071)) (node (lf 31339638579221) (lf 139650057355316) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553310987325458780586000) (lf 138001326243866) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 990899680093700116) (lf 1859795) (lf 1859795))) (node (node (lf 2214846481) (lf 13825515598) (lf 2214846481) (lf 2214846481)) (node (lf 94905178124557991190806554) (lf 1026922977138868282) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136354006221000) (lf 1022421581634715708) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980484317) (lf 120957419438106) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 335897) (lf 3244337) (lf 990888686051000356) (lf 335897)) (node (lf 3154468875) (lf 837756398552432670) (lf 3154468875) (lf 3154468875)) (node (lf 98530627489893313900199942) (lf 1026933971449806926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 7010555458514021908492) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3490139) (lf 990910677626060856) (lf 3288473613)) (node (lf 105015240155279) (lf 810743594062610478) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 1022418280012775438) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 990910674807488526) (lf 16980484325) (lf 16980484325))) (node (node (lf 6107160603) (lf 3539327) (lf 6107160603) (lf 6107160603)) (node (lf 134702591025317) (lf 12482723894) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107619411) (lf 124807186710560) (lf 6107619411) (lf 6107619411)) (node (lf 16712114405) (lf 120956345597974) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894275619) (lf 15301640197) (lf 55528894275619) (lf 55528894275619)) (node (lf 4094074925) (lf 139651667968076) (lf 4094074925) (lf 4094074925)) (node (lf 1126020867820241098) (lf 1022431477776384068) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2064632) (lf 104459913379866) (lf 2064632) (lf 2064632)))) (node (node (node (lf 1646761) (lf 3277113) (lf 7674674288259443916838) (lf 1646761)) (node (lf 33538393350181) (lf 918821191845249054) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 1144031961552781398) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 990910674673270796) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013707411) (lf 3424615) (lf 972880879913992252) (lf 12013707411)) (node (lf 26941189365801) (lf 11677859886) (lf 26941189365801) (lf 26941189365801)) (node (lf 8117504253868195217548) (lf 1022420479438716948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 828743699054985236) (lf 8523735087) (lf 8523735087))) (node (node (lf 1279039888104259596) (lf 918829990421299246) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 30239992635415) (lf 1035945568885194806) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1022421580024102948) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 990888685111476246) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8412490009117514285188) (lf 17046741118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 16643981396) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332689936415) (lf 124809066037336) (lf 53332689936415) (lf 53332689936415)) (node (lf 3326217) (lf 891803990382395424) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 882808885621522464) (lf 1204363)) (node (lf 1035923583015338118) (lf 126451354222597) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5033730115) (lf 917600) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 675616912067182604) (lf 1859683) (lf 1859683))) (node (node (lf 918813498284261508) (lf 3293511) (lf 990895283926171696) (lf 918813498284261508)) (node (lf 130304812916909) (lf 86868935573534) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638143177) (lf 124805710831654) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 882783596853805070) (lf 811051) (lf 811051))) (node (node (lf 84023517546408279848181766) (lf 3391859) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959857203) (lf 9371783757939645825076) (lf 3959857203) (lf 3959857203)) (node (lf 936862535504150670) (lf 138003474464790) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974947) (lf 7969822183543728963604) (lf 974947) (lf 974947))) (node (node (lf 34636696838159) (lf 12482723847) (lf 34636696838159) (lf 34636696838159)) (node (lf 136351858458792) (lf 927843784262795322) (lf 136351858458792) (lf 136351858458792)) (node (lf 53332287348821) (lf 972874283179769904) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 101158828113946) (lf 2072827) (lf 2072827)))) (node (node (node (lf 122887) (lf 3309863) (lf 120960238354464) (lf 122887)) (node (lf 11879653541) (lf 9371756724247253647390) (lf 11879653541) (lf 11879653541)) (node (lf 125907571876035) (lf 138555109113976) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 846753699786391564) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113811198828687) (lf 3490133) (lf 120958090985520) (lf 113811198828687)) (node (lf 26941189316623) (lf 11543412780) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 124809334849548) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 7305703364793423233038) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893717) (lf 3391869) (lf 5972893717) (lf 5972893717)) (node (lf 33538661720085) (lf 1116991671688134708) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858316945) (lf 124808529051674) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 972858889681436692) (lf 2007157) (lf 2007157))) (node (node (lf 6509830161) (lf 1106004) (lf 6509830161) (lf 6509830161)) (node (lf 9224227824150620029098) (lf 9372062984415078187066) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117012018962432152) (lf 972880880249536572) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089087) (lf 846777889042399258) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253511) (lf 3391797) (lf 7674692301558441803812) (lf 1253511)) (node (lf 11745468587) (lf 10603888670) (lf 11745468587) (lf 11745468587)) (node (lf 118211393167559) (lf 9150621001731984375886) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071983720075411622) (lf 6936804511016068513804) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436219409) (lf 3408225) (lf 855787289602146364) (lf 5436219409)) (node (lf 96218744414351) (lf 1035923578652377134) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849485) (lf 1022431474152505358) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484269) (lf 990874391325884436) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738740763) (lf 10604290078) (lf 50031738740763) (lf 50031738740763)) (node (lf 6936804533563976614036) (lf 13825065014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 124807857881120) (lf 14698569923) (lf 14698569923)) (node (lf 16443547829) (lf 792716001010778134) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274378863047984037892) (lf 15436128358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658900734477227950124) (lf 13825212494) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 14832845004) (lf 1044959921273897028) (lf 14832845004) (lf 14832845004)) (node (lf 3260675) (lf 114355518177306) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1812045835) (lf 3440955) (lf 7674692302657953431590) (lf 1812045835)) (node (lf 90671650296583557193433100) (lf 927828391100006430) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028807) (lf 1035945569556414550) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 666610812324053006) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 945853788350218387) (lf 3309929) (lf 990900782423916606) (lf 945853788350218387)) (node (lf 62125695688721) (lf 7600977388355065577518) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898083468) (lf 1022431474555158548) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 972858889278324756) (lf 16040911023) (lf 16040911023))) (node (node (lf 18144022454295) (lf 12080685108) (lf 18144022454295) (lf 18144022454295)) (node (lf 93696104730989123407855638) (lf 1035953265466703926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643491687329514818043960) (lf 990893083158052886) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368103) (lf 1135019265209892940) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 14362083414) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938719) (lf 16846127198) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162383) (lf 1044926379994693664) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155659) (lf 3178773) (lf 972874282441244704) (lf 155659)) (node (lf 56628540203047) (lf 1026938371845161046) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911243935) (lf 138552827412566) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232641437727) (lf 666609712812425228) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 11476787339) (lf 3350935) (lf 990899681301659686) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 1116979577060229150) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047094345) (lf 8486529214475047567450) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129196200) (lf 666610816484802574) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 83572884127876) (lf 3506539) (lf 1044956072580546622) (lf 83572884127876)) (node (lf 11216124826914660876304) (lf 1144009971320225838) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232104501263) (lf 124804502634516) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856716849) (lf 7231862348601457147924) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 34636831121431) (lf 1089590) (lf 34636831121431) (lf 34636831121431)) (node (lf 66524279136309) (lf 117660227125306) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 1022424878693253158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238745) (lf 990895282181341206) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597603) (lf 3277089) (lf 103360401735712) (lf 1597603)) (node (lf 7046766631) (lf 94568603549726) (lf 7046766631) (lf 7046766631)) (node (lf 14161584323) (lf 15301738596) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 76967961640972) (lf 1859779) (lf 1859779))) (node (node (lf 43433863667727) (lf 3440973) (lf 7969849220534656024624) (lf 43433863667727)) (node (lf 130304812884109) (lf 9150620975343705309214) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107553867) (lf 124803965255692) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 846754799298019342) (lf 2056429) (lf 2056429))) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 119858847760436) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 124805575901210) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7969840197942238478356) (lf 679987) (lf 679987))) (node (node (lf 105014031999119) (lf 102263507779642) (lf 105014031999119) (lf 105014031999119)) (node (lf 1531963) (lf 981886979791339578) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1022424879901212728) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711436586065756268) (lf 118753161642010) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1237127) (lf 3359023) (lf 14764720160) (lf 1237127)) (node (lf 15637881001) (lf 86867861487646) (lf 15637881001) (lf 15637881001)) (node (lf 1026930679425286276) (lf 8043744299713359953998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 76972122439692) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 3227993) (lf 990895284463042616) (lf 7600842271574514024582)) (node (lf 91277957943850287122169870) (lf 126455380754476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 1022399588314824718) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 7674692289463813898254) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416393367) (lf 3539325) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447603) (lf 1144013269855109172) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912791167120) (lf 15234482202) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389566565) (lf 747680004065935382) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476967587) (lf 14630469637) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 119860458373196) (lf 1548349) (lf 1548349)) (node (lf 12765696389844702937114) (lf 124807186989116) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 115457101795695841518534718) (lf 936852081955274778) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384581) (lf 3359031) (lf 990906278237306916) (lf 1384581)) (node (lf 12550791339) (lf 126454441230366) (lf 12550791339) (lf 12550791339)) (node (lf 127008023044291) (lf 139646433230932) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 990895281510252556) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14026940557) (lf 3375461) (lf 990900782289698876) (lf 14026940557)) (node (lf 7010555477762724118670) (lf 113261375242286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301325) (lf 1022399588717477908) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 855765297221812244) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111373) (lf 11543814188) (lf 1812111373) (lf 1812111373)) (node (lf 9002857885867424645268) (lf 15301640246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610181) (lf 6644547616) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523800679) (lf 972859988789952534) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517413499043) (lf 1106032) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916332548268) (lf 139651802185806) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332690034767) (lf 1022435876628267088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 127550328913946) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3326229) (lf 855785088431357984) (lf 548883)) (node (lf 88859811120685952419553286) (lf 125351037239303) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 105015844126878) (lf 126458467762266) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3020005387) (lf 3260741) (lf 828759094768107568) (lf 3020005387)) (node (lf 103915460059301) (lf 9371909846634584522782) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270279) (lf 125351842578528) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 6936651389728249266190) (lf 893003) (lf 893003))) (node (node (lf 1237015) (lf 3408241) (lf 120960775340120) (lf 1237015)) (node (lf 97318457409704) (lf 1135006070465806388) (lf 97318457409704) (lf 97318457409704)) (node (lf 114912858300615) (lf 1022407285433204758) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992432) (lf 6789194534027151147028) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 52231030448159) (lf 8926167094) (lf 52231030448159) (lf 52231030448159)) (node (lf 11511025036863824265240) (lf 126456320278586) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 138003474595878) (lf 119311441649815) (lf 119311441649815)) (node (lf 16711884985) (lf 855766398881218582) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 172037) (lf 3227941) (lf 120959030247456) (lf 172037)) (node (lf 3825606697) (lf 810734797969588254) (lf 3825606697) (lf 3825606697)) (node (lf 8338874188302428700867) (lf 15435956326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 936825693675929612) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81605370723245044590043142) (lf 3457359) (lf 7674737344151785357360) (lf 81605370723245044590043142)) (node (lf 8707709976289488486540) (lf 810742498443296812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 1022418279878557708) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 78071634067470) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 12080513076) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 124806918242330) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 7674701299961603538964) (lf 2007219) (lf 2007219))) (node (node (lf 12751986830) (lf 13690830855) (lf 12751986830) (lf 12751986830)) (node (lf 94905178124558541550665754) (lf 102262098362426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297449857048) (lf 124809335210040) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050675347516) (lf 936838887815544858) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 204817) (lf 3522863) (lf 6936768495413189017636) (lf 204817)) (node (lf 3959791659) (lf 102265185058846) (lf 3959791659) (lf 3959791659)) (node (lf 47834058006599) (lf 981897974907617358) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 6494001588452941152268) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473615) (lf 3391835) (lf 990896383974686776) (lf 3288473615)) (node (lf 97318524510351) (lf 139649520484396) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386380) (lf 1022407284896333838) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501005) (lf 855762000834707470) (lf 8389501005) (lf 8389501005))) (node (node (lf 14564139161) (lf 3441023) (lf 14564139161) (lf 14564139161)) (node (lf 103916265447589) (lf 9371981916323250487348) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 124805710135328) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 855766396733440022) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013887651) (lf 1089632) (lf 12013887651) (lf 12013887651)) (node (lf 4094124077) (lf 13691125836) (lf 4094124077) (lf 4094124077)) (node (lf 1126020867820241098) (lf 104460249186366) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17047716088) (lf 1044938474622779418) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 1646737) (lf 3178809) (lf 7231916401692590342182) (lf 1646737)) (node (lf 6862972516324592599178) (lf 139648580960286) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466154191170060422) (lf 981902372954128470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 990896381021896716) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5570207763) (lf 3506533) (lf 936852082894962748) (lf 5570207763)) (node (lf 8781505959783715618958) (lf 11677728814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 1022408384810631188) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1044916484389945364) (lf 7449927759) (lf 7449927759))) (node (node (lf 4093911061) (lf 11677319173) (lf 4093911061) (lf 4093911061)) (node (lf 31339772698647) (lf 16912449590) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308436063486623764) (lf 1022408385884373028) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 990883187553255446) (lf 7986798647) (lf 7986798647))) (node (node (lf 125905692598437) (lf 16912523388) (lf 125905692598437) (lf 125905692598437)) (node (lf 138551150149804) (lf 15301640276) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825498701911) (lf 120960775381080) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 828753594659684384) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 101161378447392) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1135032459349426276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139650795946142) (lf 139652607492186) (lf 139650795946142) (lf 139650795946142)) (node (lf 1585320401457315872) (lf 666609716973174796) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112711552835723) (lf 3211591) (lf 7305757426680649449520) (lf 112711552835723)) (node (lf 97318390243469) (lf 9150566932148176764958) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 1035953266137808996) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 792711602964217870) (lf 909387) (lf 909387))) (node (node (lf 84022336846697872777953286) (lf 3506545) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318323159184) (lf 8043618184630142189620) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967695) (lf 1022425977131155478) (lf 131405666967695) (lf 131405666967695)) (node (lf 958563) (lf 792714904586289172) (lf 958563) (lf 958563))) (node (node (lf 34636696870927) (lf 136348368306230) (lf 34636696870927) (lf 34636696870927)) (node (lf 136901614280873) (lf 139650460008506) (lf 136901614280873) (lf 136901614280873)) (node (lf 118761685827734) (lf 1130506872374657072) (lf 118761685827734) (lf 118761685827734)) (node (lf 1040507) (lf 120956346155030) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1220741) (lf 3211559) (lf 1044942872669356064) (lf 1220741)) (node (lf 11879653543) (lf 7896017198347805163550) (lf 11879653543) (lf 11879653543)) (node (lf 97926681079912863791333380) (lf 16643981424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644037) (lf 747674506507845644) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 113811198713999) (lf 3391829) (lf 936845485825196080) (lf 113811198713999)) (node (lf 26941189349415) (lf 837764096207568940) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893198019) (lf 1022425976460066828) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 990883187016384526) (lf 2056395) (lf 2056395))) (node (node (lf 5972893719) (lf 3187075) (lf 5972893719) (lf 5972893719)) (node (lf 33538930286629) (lf 927840485727911988) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553901283135817486237712) (lf 124807320944666) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 990906277163565076) (lf 1859763) (lf 1859763))) (node (node (lf 6509830175) (lf 688133) (lf 6509830175) (lf 6509830175)) (node (lf 105016045559987) (lf 9150611983537613340730) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311374549144) (lf 1022424880169648188) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980484285) (lf 846773490995822618) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 598057) (lf 3260721) (lf 8560081973902582349860) (lf 598057)) (node (lf 3959775267) (lf 9150422816960100646942) (lf 3959775267) (lf 3959775267)) (node (lf 98531217785703672605851654) (lf 113257214640206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999238) (lf 7674638245168773726220) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5435957261) (lf 3539291) (lf 972878680890736696) (lf 5435957261)) (node (lf 131404458762415) (lf 98967723868206) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 1022420479036063758) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 120955809284110) (lf 15906676941) (lf 15906676941))) (node (node (lf 3959644179) (lf 1105925) (lf 3959644179) (lf 3959644179)) (node (lf 134702591025301) (lf 102261024309302) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698602707) (lf 138001326243872) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 82469680529430) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528894308389) (lf 15301910628) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810925) (lf 13825114190) (lf 68723570810925) (lf 68723570810925)) (node (lf 137453652033738) (lf 1022435875822960708) (lf 137453652033738) (lf 137453652033738)) (node (lf 3162371) (lf 120959432949786) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7379454317793767374980) (lf 3309881) (lf 990893084231794726) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 918821192918990878) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 8486529212276024311894) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 120955675066380) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161191059) (lf 3457383) (lf 120958896291900) (lf 14161191059)) (node (lf 26941189365777) (lf 136351119769646) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707800064226900869260) (lf 1022424877485293588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 846758097832902676) (lf 7449731119) (lf 7449731119))) (node (node (lf 1279055281669750804) (lf 95666437783598) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 34638307581975) (lf 1117010363385823286) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1022425978070679588) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 792716004097916950) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705591) (lf 16912449620) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 118755510960216) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 936839987327189024) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335435) (lf 3522845) (lf 891816085010481184) (lf 1335435)) (node (lf 1384489) (lf 126452763590758) (lf 1384489) (lf 1384489)) (node (lf 5570601027) (lf 16643981408) (lf 5570601027) (lf 5570601027)) (node (lf 827491) (lf 6124994649384040972300) (lf 827491) (lf 827491))) (node (node (lf 918828891447050372) (lf 3342663) (lf 846773493277622320) (lf 918828891447050372)) (node (lf 130304007577741) (lf 1144001175227203614) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 1022395190134030348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 614443) (lf 120955808727054) (lf 614443) (lf 614443))) (node (node (lf 118207768879251) (lf 3424627) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 112162266251316) (lf 3557187619) (lf 3557187619)) (node (lf 8781587041621250719886) (lf 124804636852246) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 990893083023835156) (lf 974931) (lf 974931))) (node (node (lf 52228882882575) (lf 12483354682) (lf 52228882882575) (lf 52228882882575)) (node (lf 136351858458776) (lf 927843785336537146) (lf 136351858458776) (lf 136351858458776)) (node (lf 66526426882133) (lf 124809335144496) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 103358119804954) (lf 2089211) (lf 2089211)))) (node (node (node (lf 188423) (lf 3162411) (lf 114355518177312) (lf 188423)) (node (lf 12416524453) (lf 10603642910) (lf 12416524453) (lf 12416524453)) (node (lf 125907840311491) (lf 139654620758136) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 855760899175350284) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 6420178585566483398790) (lf 3359063) (lf 1044956071641022512) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 117659287601196) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 138003474382860) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 7674638246268285353998) (lf 1941613) (lf 1941613))) (node (node (lf 3825475609) (lf 3416479) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 8043744285419708792884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912791199944) (lf 118753900298266) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389599349) (lf 120956211937300) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625756950164884619280) (lf 14362001413) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1126004373065261234) (lf 9372080998813587701818) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 136354006106264) (lf 1022435875286089788) (lf 136354006106264) (lf 136354006106264)) (node (lf 14093884496544902529118) (lf 120958627545114) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1384583) (lf 3424565) (lf 846766896207855652) (lf 1384583)) (node (lf 11611234467) (lf 117658348077086) (lf 11611234467) (lf 11611234467)) (node (lf 127007486189767) (lf 1026938369496236116) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 990893082486964236) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 3440993) (lf 7969876248729490063420) (lf 9731956877)) (node (lf 105015105904783) (lf 102266258800686) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510062301381) (lf 1022435872199081998) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 81366008152084) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707979) (lf 10603446279) (lf 50031738707979) (lf 50031738707979)) (node (lf 9002857885867424759972) (lf 688182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 124808529051680) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 828744798566613014) (lf 8523817079) (lf 8523817079))) (node (node (lf 88255274414891845003001860) (lf 15435874311) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916399665325) (lf 125358150811726) (lf 103916399665325) (lf 103916399665325)) (node (lf 16913244378) (lf 1022431477910601798) (lf 16913244378) (lf 16913244378)) (node (lf 3293443) (lf 120960775290906) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1812062219) (lf 3473723) (lf 990895283255083046) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 927828392173748254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416069) (lf 9150621006130030886998) (lf 5436416069) (lf 5436416069)) (node (lf 1117020816129425608) (lf 6493920524759159963662) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1220629) (lf 3342697) (lf 7969930293024530235454) (lf 1220629)) (node (lf 62125695672361) (lf 918829987938271278) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 1022435872601735188) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 120956211429396) (lf 17114718415) (lf 17114718415))) (node (node (lf 18144022454287) (lf 98964972666932) (lf 18144022454287) (lf 18144022454287)) (node (lf 93696104730988573316399126) (lf 1117019159478976566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641470487) (lf 1022413883576811558) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872496542763149099064) (lf 828744801116946454) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 56628540153895) (lf 125353251864660) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638307647519) (lf 125358687682646) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825364451407) (lf 127558584336488) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 828759092217905184) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286731) (lf 3195157) (lf 120958090608672) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1035945570965700694) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866543) (lf 139652339056726) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418591) (lf 6051198665889813790732) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 13624270987) (lf 3547567) (lf 990906278371524646) (lf 13624270987)) (node (lf 97318390292645) (lf 8043744273325080887326) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 9150612001129799385178) (lf 7047159881) (lf 7047159881)) (node (lf 1117020815994978472) (lf 675618011176157198) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 810731505810817156) (lf 3539307) (lf 990910679236673616) (lf 810731505810817156)) (node (lf 97318524526761) (lf 837768490630168628) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644900102929465414) (lf 1044959918052671508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 7674584206371291693076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52229017165847) (lf 442375) (lf 52229017165847) (lf 52229017165847)) (node (lf 66524279136297) (lf 119859250413626) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511405016791359471638) (lf 1022425978204897318) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905641238713) (lf 846759199626461206) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7158066364012550996100) (lf 3522851) (lf 1044938474622779424) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 6641611579735509680158) (lf 3288670245) (lf 3288670245)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 792710503452590092) (lf 1859747) (lf 1859747))) (node (node (lf 81604190059559036492267526) (lf 3457357) (lf 990896383437815856) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 9372062969021915398174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107521091) (lf 1022407284762116108) (lf 6107521091) (lf 6107521091)) (node (lf 1941707) (lf 855761998686978062) (lf 1941707) (lf 1941707))) (node (node (lf 963853893275631750) (lf 3375481) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170915) (lf 12080382004) (lf 12148170915) (lf 12148170915)) (node (lf 53331750412365) (lf 124805710135322) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 990895282047123476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 104464276177038) (lf 1116994971095728186) (lf 104464276177038) (lf 104464276177038)) (node (lf 34638710399003) (lf 981886980865081402) (lf 34638710399003) (lf 34638710399003)) (node (lf 103971162662587912732344344) (lf 972878681226281016) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347516) (lf 14764212250) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1368199) (lf 3408175) (lf 127558113624096) (lf 1368199)) (node (lf 8560118009301034123428) (lf 1026907583170396190) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026932878448541828) (lf 963883576398102606) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 65427989127207) (lf 1044912086343483404) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1187857) (lf 3277145) (lf 846777891324133432) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 11543642156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124497688531386436) (lf 124804099424270) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501029) (lf 7969840194643703595022) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563877015) (lf 3359103) (lf 14563877015) (lf 14563877015)) (node (lf 101716973740197) (lf 9150611980239078457396) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912656949392) (lf 16845094938) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566549) (lf 792716001010728982) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013838499) (lf 14630821978) (lf 12013838499) (lf 12013838499)) (node (lf 33539064504365) (lf 13690994764) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696388194831515674) (lf 1044959920737026108) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114718399) (lf 972880879511109658) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1646725) (lf 3424567) (lf 120957285679140) (lf 1646725)) (node (lf 11745452171) (lf 10604118046) (lf 11745452171) (lf 11745452171)) (node (lf 127008023109831) (lf 125351842578516) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 846753702068322316) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027202705) (lf 3391845) (lf 891816086621175868) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 11677630510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 124804502077460) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 936830091722440724) (lf 7584211023) (lf 7584211023))) (node (node (lf 4093861909) (lf 1026915281966759980) (lf 4093861909) (lf 4093861909)) (node (lf 34638441930803) (lf 15435874358) (lf 34638441930803) (lf 34638441930803)) (node (lf 48933972254741) (lf 15234482208) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 120956345647126) (lf 8523800663) (lf 8523800663))) (node (node (lf 125905692565667) (lf 16643981317) (lf 125905692565667) (lf 125905692565667)) (node (lf 1135011022429913260) (lf 14362001492) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825498701915) (lf 124809335406672) (lf 69825498701915) (lf 69825498701915)) (node (lf 3383707) (lf 828752495148040224) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 936849882931986464) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 1035953267547095140) (lf 127004935774371) (lf 127004935774371)) (node (lf 139650796044462) (lf 14630649946) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5167751181) (lf 3293509) (lf 8560118009296671146032) (lf 5167751181)) (node (lf 95119232770189) (lf 981871586628550686) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 1117018059967332448) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 7010438366023221690382) (lf 892971) (lf 892971))) (node (node (lf 47832447000599) (lf 3441009) (lf 47832447000599) (lf 47832447000599)) (node (lf 797232803100295312) (lf 1144013269854765108) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858300559) (lf 1022408384944848918) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225344864161882050265136) (lf 6936768486617095995412) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 17044242358287) (lf 125353251864630) (lf 17044242358287) (lf 17044242358287)) (node (lf 94300641405253634983526424) (lf 12483166266) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 118761685926086) (lf 124805710594086) (lf 118761685926086) (lf 118761685926086)) (node (lf 136904835801273) (lf 990899680227917846) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 303109) (lf 3309861) (lf 104459913379872) (lf 303109)) (node (lf 7046832169) (lf 6862999530218191224862) (lf 7046832169) (lf 7046832169)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 972854491231764492) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 87420906365067) (lf 3244369) (lf 891809489551409200) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 11543167020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 1022420478901846028) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 6936723447322287325198) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 3473785) (lf 1677910037) (lf 1677910037)) (node (lf 837768498751226002) (lf 136351522422836) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 62128917192777) (lf 103360737280026) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056403) (lf 990896381558767636) (lf 2056403) (lf 2056403))) (node (node (lf 104464276177038) (lf 13691314252) (lf 104464276177038) (lf 104464276177038)) (node (lf 94905178124558541550600218) (lf 1144016568389992506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043081) (lf 138003474743352) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549853) (lf 120957285203994) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 335889) (lf 3178801) (lf 7010555471708161441828) (lf 335889)) (node (lf 3154468899) (lf 7600896314765679738910) (lf 3154468899) (lf 3154468899)) (node (lf 56630151012419) (lf 981897975981359182) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563297027211302) (lf 7010510422517748121612) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3440987) (lf 990906279579484216) (lf 5435957263)) (node (lf 105015240155303) (lf 918828888426643500) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124496039062568972) (lf 1022408384407977998) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389500973) (lf 990906276760911886) (lf 8389500973) (lf 8389500973))) (node (node (lf 972878684850667668) (lf 3473791) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916265447573) (lf 1116991671688364084) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933443) (lf 124806381305888) (lf 5704933443) (lf 5704933443)) (node (lf 7852433461) (lf 882787994900316182) (lf 7852433461) (lf 7852433461))) (node (node (lf 8338730055520019054755) (lf 786439) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860077) (lf 136353133035596) (lf 68723570860077) (lf 68723570860077)) (node (lf 137453719216338) (lf 124807321206846) (lf 137453719216338) (lf 137453719216338)) (node (lf 2081020) (lf 936853181466918938) (lf 2081020) (lf 2081020)))) (node (node (node (lf 1384601) (lf 3211577) (lf 990888686185218086) (lf 1384601)) (node (lf 1417261) (lf 7600977379558972555294) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093574) (lf 981902374027870294) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 990900779068473356) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812127763) (lf 3359079) (lf 8560226102284798001212) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 125356003328046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 1022413882368851988) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 747678904554356756) (lf 7449927727) (lf 7449927727))) (node (node (lf 4093911053) (lf 11678031918) (lf 4093911053) (lf 4093911053)) (node (lf 34638307680295) (lf 17046683702) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308434414017740820) (lf 1022418281489170468) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986667575) (lf 6936768487716607623190) (lf 7986667575) (lf 7986667575))) (node (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 15435874388) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 124809335472216) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260681) (lf 855775192826560544) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3293463) (lf 1044936275599491104) (lf 1138823)) (node (lf 1035920284480454790) (lf 1144039658604183652) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1597507) (lf 15301640288) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 8559955859918876213260) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552868493) (lf 3227975) (lf 7674692308155511570480) (lf 112711552868493)) (node (lf 130304007577765) (lf 9371927861033094037534) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564335817) (lf 9150621013826612281444) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 846754799297970190) (lf 909355) (lf 909355))) (node (node (lf 84023517438318590189256710) (lf 3539313) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 837768493180338228) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1022435872735952918) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 6936804515414115024916) (lf 958547) (lf 958547))) (node (node (lf 52228882915343) (lf 12482723845) (lf 52228882915343) (lf 52228882915343)) (node (lf 136901614280857) (lf 918836586081779770) (lf 136901614280857) (lf 136901614280857)) (node (lf 118211594469526) (lf 1022421580829409328) (lf 118211594469526) (lf 118211594469526)) (node (lf 1007707) (lf 1044917583902130198) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1351813) (lf 3227943) (lf 936857579513495584) (lf 1351813)) (node (lf 12416524455) (lf 8043591150937750011934) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115941660810297348) (lf 16912449648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705812644005) (lf 792710503452639244) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 113810124955787) (lf 3424597) (lf 990910677089189936) (lf 113810124955787)) (node (lf 26941189349391) (lf 112161729380396) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698537163) (lf 1022431474018287628) (lf 14698537163) (lf 14698537163)) (node (lf 2056363) (lf 6936768483318561112078) (lf 2056363) (lf 2056363))) (node (node (lf 2214797333) (lf 3219847) (lf 2214797333) (lf 2214797333)) (node (lf 33538930286613) (lf 963869282075836468) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901350691461298454544) (lf 124807723647002) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 936830092662407188) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793625) (lf 1089620) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559979) (lf 1135009369001164858) (lf 105016045559979) (lf 105016045559979)) (node (lf 136354006220952) (lf 1022425979681292348) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980353213) (lf 120958090608666) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 79791760605869320014184452) (lf 3309873) (lf 7674674287159932289060) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 112160789856286) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821732469624815622) (lf 1144027563506270286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071984270166999206) (lf 990888684440387596) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288604689) (lf 3318163) (lf 1044936275599802424) (lf 3288604689)) (node (lf 131403519221903) (lf 11677384750) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849541) (lf 1022425976594284558) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676909) (lf 675621310113693716) (lf 15906676909) (lf 15906676909))) (node (node (lf 3959644171) (lf 1089543) (lf 3959644171) (lf 3959644171)) (node (lf 103915996881045) (lf 102262098051126) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134467) (lf 124807320944672) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 1044917583901573142) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107765) (lf 117661569302606) (lf 8389107765) (lf 8389107765)) (node (lf 139103053766861) (lf 124809335308356) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195139) (lf 120959567183898) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138699) (lf 3359035) (lf 8560118003799113007142) (lf 1138699)) (node (lf 33538393350157) (lf 9371864810638310735902) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416071) (lf 1026938370301657174) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 1044956069225103372) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 3539303) (lf 1044956072446328892) (lf 12013723795)) (node (lf 62125695688749) (lf 138550143057966) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 1022425976996937748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 855765297221861396) (lf 17114718439) (lf 17114718439))) (node (node (lf 1279055281669750796) (lf 98964972421172) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 65425170161703) (lf 119853210615862) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775720983) (lf 124809335046180) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164280) (lf 7674674279463350894614) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576082975) (lf 17046683732) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909938767) (lf 1044959922616074328) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 120957419438112) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597579) (lf 3490079) (lf 936852081955274784) (lf 1597579)) (node (lf 2751782949) (lf 1135033558861054054) (lf 2751782949) (lf 2751782949)) (node (lf 5570617411) (lf 16912449632) (lf 5570617411) (lf 5570617411)) (node (lf 843875) (lf 7010438364923710062604) (lf 843875) (lf 843875))) (node (node (lf 918828891648401540) (lf 3244363) (lf 8560136023695180660784) (lf 918828891648401540)) (node (lf 103915460010125) (lf 8486529181489698734110) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1022398488668962828) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 78071634018318) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118208171548823) (lf 3473779) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 113261777895476) (lf 3959873587) (lf 3959873587)) (node (lf 1071971074416656526) (lf 1044959918186889238) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974899) (lf 8560117993903508357140) (lf 974899) (lf 974899))) (node (node (lf 52231030431767) (lf 918836587491065914) (lf 52231030431767) (lf 52231030431767)) (node (lf 1116994424494424216) (lf 102262098264122) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287348809) (lf 138003474677808) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056411) (lf 104457765650458) (lf 2056411) (lf 2056411)))) (node (node (node (lf 319495) (lf 3375405) (lf 1044949469739221024) (lf 319495)) (node (lf 15637749925) (lf 927828389891850270) (lf 15637749925) (lf 15637749925)) (node (lf 125907840344261) (lf 139654889193596) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 936825693675978764) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600770206283894702214) (lf 3408215) (lf 1044931877553291312) (lf 7600770206283894702214)) (node (lf 61027123601455) (lf 119858310889516) (lf 61027123601455) (lf 61027123601455)) (node (lf 8043708269824413548682) (lf 124803965763596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194661) (lf 990888684574605326) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972959257) (lf 3441021) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025198314593337364) (lf 963869282746941492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 941365585509941392) (lf 124809065988122) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131109) (lf 1044956069761974292) (lf 8121131109) (lf 8121131109))) (node (node (lf 2617548835) (lf 14362386518) (lf 2617548835) (lf 2617548835)) (node (lf 1126004373065261226) (lf 113263388508236) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1794139) (lf 972880881860149308) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 101161378447386) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646727) (lf 3473717) (lf 8560136017098110894116) (lf 1646727)) (node (lf 12550774955) (lf 119857371365406) (lf 12550774955) (lf 12550774955)) (node (lf 127008023060679) (lf 1035945568885194836) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 7010609501709550452748) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456911) (lf 3473761) (lf 990899682778054716) (lf 11879456911)) (node (lf 105015105872015) (lf 837765194645454894) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 124809334865934) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 792714901499101204) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2214813717) (lf 10604306462) (lf 2214813717) (lf 2214813717)) (node (lf 9002857885867424759956) (lf 14362001462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 981902380672499858) (lf 124809065988128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 846759197344530454) (lf 8121147495) (lf 8121147495))) (node (node (lf 88255274414894044227608580) (lf 917509) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100906021045) (lf 13825343566) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553297944780) (lf 1022435875957178438) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326211) (lf 118753564753946) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597722763) (lf 3506491) (lf 8560136018197622521894) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 9371873817837565493278) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973286981) (lf 1026940568519573594) (lf 5973286981) (lf 5973286981)) (node (lf 1117020816129425576) (lf 6936642382528994508814) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5704687637) (lf 3359083) (lf 936853182406590526) (lf 5704687637)) (node (lf 62125695672337) (lf 927837187193028654) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232238784583) (lf 124809334915092) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718383) (lf 81370168950804) (lf 17114718383) (lf 17114718383))) (node (node (lf 34636831121435) (lf 1144013269854748677) (lf 34636831121435) (lf 34636831121435)) (node (lf 1515577) (lf 112162668904506) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 1022418281623388198) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114409) (lf 7010609507207108591638) (lf 16712114409) (lf 16712114409))) (node (node (lf 30239724199971) (lf 8926396500) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823216672815) (lf 126458199326806) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909873183) (lf 127558583386206) (lf 52232909873183) (lf 52232909873183)) (node (lf 3244303) (lf 846773490995822624) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p33869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315c2fb8c72988f17e42fe8c46a4c331343018c6ca4bf31c42f58c50988b17b42f88c44a4bb308460485f917f545de3ce9176a4b7051c091525988da148a433c92d10cd495e3a6891d925a2474393485b927a216a462c92511891fee49a87faa4ab2314929c9251045494647a887c8feb24dc3fa524f916615b2926c05703b61fae41587ea915f1fb449288ae943313145e4482d924a20b250bca17143201d2925c0e100e949260a6807491a71d9c2fc85530b86234c471887f12a20ebc34b87c4a48f09341e783aea48b445c3a3868d0f49490e1d7923d0b9149062aa842908d148fe196832b23cd48f6440888711a948ee3cc83f52411474630b914ba296232a460c92d118123fe34f870b23a223fa91cc0e700e9457e3cc815922bd48de443888090d321a447ac91311e946de3cc83f5236d251e4a388770f7f1e543df871f075548d646d8614a467453c49c523185e20b9a917c5530bc61702916c79902b617a42e2522b81ce151c914c0730629228e4518e53927a236a13cc2791ca5489e3b286eb0f79489635887330ba5483e470920ea4471b440479148a44319fc12083a28fdf1fbc02b4871924a21c243ac8d710e9487e2a98584a43b194434147e78fce20fa8dcd1b90f79486e37287bc9207240c34f51e98f421cdc195832d23d217523f0c7e1127548662948710a3731e5c4a3894b0fce1f8449c88cd23721a343d5521784ca1aea90ac0bb0a3d484e3d084070dfe1f22908c9491195483e3cb85c50b861a548ef47c38f2a1f0a906c7a104d60f02905c6f10f8548263b487c091c31e4c4a3894b0fce1f8449c88cd24111f8e3f188e0a41317142e1868d0e2e1e92903c6e50ed21ef22dbc59b0b0916ce2d980710b6d0c463d084090f910c36188806b061948163d08900a40712e425a8026a4031e543d2884d23f947fe233865b0a46146416f80e1017947f63ca87650dd61efa327c61f0c9d47ee31186f908ce196a8fcc4ad239d47de11c82330c7947d63118627042947ce3f388ff0d3d47c634f8939129223fa8f7c7e311a544de2fe879523de1e9449c87e71196251c89b51ef8bfa129437887950e261c5c3de85430b8147b649e88cca3d712f48f4c4bb004d479e25984af004d150e2a188cca3cb0f8436d82a8a3c70b3c18951e18cbe19328efc71d0f7947763128627004d476e3b386030f7947664a088a79226229a8ebc70d23ab24ec49e890ca3a7445448548458d8a46f4386884523a3252448551cf8dba461a8e6c4a30f2a252c3f088cd128e1f9c49c87a50e2e17028e5c6e523931e543df51c78daa1aea8e2c6210eae1b4c31e51c38396086a8e0c0bb04ca1014175484da352251a3f2c7e5109946fe42488f3925a23ca8dec24b05ee0b0a1cec39d0d3d46ee0718312a34f1f148d382c2a3731e5c2e087170f5146de18f83aaa36b1a3c34e8711056e142a8d9c251063e0eca8d8c54b0b051ef63ca87bca35f170426691ad9196252445051ab919646a64a489389097244c42551a79096244c4a751a584261bec10b51a38722468602b88730fdf24243f7519f884211aa1b2c0370466070c0fa435b86b61cb41b2519d808e08d41678212813300cc14c8098a33715542e7519981ea03cc39c5197864a0eea8cac0350eaa042a8c9c7370b1d464623c8483206d463e01a814900e9194e31186530d7546360e181f2a3170d7c1ad87550eb608fc34151898092109c2568468a06b462481a847d207d4626242848120613f9e117822b1ffa0a547f351878f42097c35d51858df2460e25686baa303103437f8410a2ff096c36e84b10d7521464288300a2fb01242478074a2f70e7c33a81f4a2f30a6418a51778f4210428bac62322e71e7439c517186a60e6c3a981f4a2df0a7c8b4516d87420e643aa8362a2d745a404d86dd055145a6019809890a32144415c937105545960239164a2cf08cc02381c3042d458e1679162a2cb085c00a8074a2c7011c11a8218912724d444947ad8f2645842e283ad11961c643f389390f5945863c9887710fe1f9c3f1893911a6170c2e287170d1a1eb28afc3b10e4a171a8aec7950ed210043e2515b893201d28acd1590f5a24e43f3887712320eac34d8726a2b31a2c347872707562474496887aa2af03c4084515580d216d2482c8a90d3e1f8c48251538a96166c2c151518e02148a88dc5550f3e446c2ea84bb08d5453e4a48876a29b44cc309514b929223622a1c7e1129514f629e806d0a854526293914789421332889d1130ba945162308026a287149c30b51278da2449a891c61d0e9a1b2c8915141864a0d8a89fc1ab05a606a289ec59b0c2518ee310863aa277204c49287fea2731e7c25885d2a26f1e5437884a50f7a1c742e051358f361b6425887b90e56174a899d11511b144c621e80268b9b1e7c2aa84b70b9944be3cf911aa25b1d2436783d50f4d44a62fa879502a244a43f389390f521c4c38c87c1075a44ae4a58879927a21e2894c79510ee251c1d6871f0f81449e0478282a24b0c6c1d5512383ae18ca890c5270c25447e24a8684a23b1e5446588cd0fce1f8449c894b0f4a1a243de511b896e24062aa85d4873b24f4480439b873a01bc1cd5119863e0ec288bc7970a9a170288ac949128d444e2ad855d004d44462138470a21f17ac25084510a0d19fe034806f062919f633e80730cfd) (ReplayFast.packedGroup 6 0xeca8dac2430d0922ae45591b39182160a8d7c0df0185146e356851aa353108423651a3827a468a8d3c7d50fbd45ee2ce8774a2f3128c88b51718df247fa8b5c7992485457e37a91b4a2b31e548d351298f2e46ba892c23d22f5446e3c99158a233010c9564017802e4962889c4a322bd234e3cc88d2a21f1e4c922484585ee21127f3c79f222538ae019916a92931b048e6493d84623f9a49bc23d22e124d6024911a925b0f44894492b8dda443a492c7a124d9248e0b68e2a92431e64892491f808e498a48cc7952351244e3cc924692231e5c9174909828a0e62483c6e92379240e1f891b291fb1e5490448ef81c645e21d7c799075d18b630e862c8c97187c32541db805e076a0eec02f03b9076601781d8886b00c421a4433806210ca21bc031086d02460158090823300f408c4117807a045a08dc03d0235045601e8114820300b408040a78076029a055c03b015502a601d80a8815b00ec0564209807e0822105c03f0415081e01f8206887300c421c41df805e077a106c03f0419239e3cc911888ab010422a44578082115a229c04108a51f063ca87c08c9b187c32648b5927a22d2471c93d11cd1fc64a487f0917b25244774899929222f2432c94910c91f6e48487da911b24244464839921220e242ac90910a920064848800912f242444c47d9924a1f6241bc925106d204e4928812901324944044887924a225a0e0c887038121ae443886a90c7221c4314843910e210a40ec887103922ee47188ba9153238c454481f91c6207a40dc8e3103523ee489890291d3244c48848d7925a24aa42ec92d10b922de49688b6912324b44744885910a2242464c88511f922c644288c8913f2214458489d910a2272445c8d711f5215e46b88569077235c41d482f91ae20ba3ebc9370fad220e49b888a907b24dc4414259926a09623eac9350fa920ce49a88328e4f248c393482792421c9a3f9c91f0e4d1fc648c87268d3f241c34f44ab913e12aa12cc83d04b1070641381c080af1fcc02b47e98fe2015a3efc7e900ad003e3ef800e8fb71f6c00747dd8fba003a3ecc7d9001d1f5e3eb800e9103220444389530f892336371861f23c1172630083fb02b60eb43928795075e1a7438f86970f8a252c49e88cd0b91482e3ca920a87571e641d543b38f320eca1d6c79907590ec63cc83b08f4b1e4c3d247ab8f261eaa3e2c7950f8917163cb85c48b931e5c2e445c18f2e17022e1c7970b85171e3cb85c68c5f187431746318c3a18c2319c61d0c654a7e024929ea52f189494b525b808a496a920c0492481470e02391c2a34b011c8d2409981c602628fbc62123ed467e024919ea3cb097c8f251c18e0247028edc6f123b524063cf8900a3371e7c8cd51978f42465a8c6c2332319084e0238212842b011c10a4217808e085a10dc047043511b6024846c88e30124238446b809211aa234c04908d111be024846ea223012488847c98f3a1f2210cc047043107ce01b81f28ba31e7c2e845cf8f3e173a1e1c7a1078517563cf85d48ba71e7c2e951358bae44d204ec0330139026e019809a839f189c0e7442d8c4a10b2084c0350211041601a81048183010c06040c58086031232dc6230cb5455e01a9156824b01140924127808a049a095c045025504a602281288187010c06140bd808602f205fc043017d027e019809e820f00d40834123808a048a085c035021518f6310863c8c83188432046598c46196232bc6230cad1956311865483e300dc0f841f9806e07e20fac03703e907de01b81f6888700e4221444180721102223c039088d111601c8444889300e422443bb8f420eea1dec7a107790efe3d083be87831e841e0512d8f2644b231fc6210c7d190e31086428f731e6c3dc529d80864a725d5c793175548963cf9224a3eb011c8fa47d58faa003a956c0bd010a4aae04386baa55330dc57b82f7159510a6236862508521ce2953ce1b1dae05947a152a58d6609ac13487392547155c2ac8026a5431acc358808923b94396835908b06da3dba83ed0e50c9241f294ec0e10a1e4a7294fc42708d54a7604380be97571e5c3cc8baaa5371b2c0eb827ca5331284293850aa4b3007c25c9258a52f1234249842ca52b057c0b58e30a52712b428f52918b621652947cc3108a23012946cf3d02d639d2945ce931c02059473d52899f4e3d9c0c78eaaa2cb29ac0da8c1e90bf2204443885e9ca7459417349478c3e1bbc3b689469277394c49d4947840a193243bc793128d1f9e3f38876a50f46fc16152858e8a1b1c3d3c7930f4d4a0e12f82aa9083244c4205281894a445a93fc1651a4149f62288de2a4f700d401b8755228149e67cc8ef102ca38da3d4c7930f5144961289124a4ef0a2435d51a98aa617e42e149478f4e46a44a348ad922622b293ac5f90f7938ee7158e3b02ca3e72715c15f02d638aa939c4f9135523ae3cc825107e20eaa42fc95323f90cf619e88eb1226217a938c84b10f949be10f8d90a4db0b3416983c29197232c4a488d90c2546b68d684c6a4d7244c4755269949a499e2008b528fdb24943f680568a6f14dc457c8af00ad1fae02b87eb03b14996474892d127d498e1678214a4ab06f492a85aa9187230c407c935101d246e49e891b0e4d494e02b87ed124a214c1814c4ba4a6204a403c937100d311e62385e30bca179c6254c47988e)) (q (ReplayFast.packedGroup 6 0x8228c1c44508821b548c1545f901e20cc08a820702f20acc05e545d805603543ef545b8d521ae427b54598932151aa2bc351020d07560ea8436a8ab1d6c3214521913a206228dc51b0a41493637b87c88cdf00fc01781bf249a082441988290fbe19bc0ed545380de16eaa28c89d08a5513e0738546a89b13942a3544b81ca1512a24d43b0a8d4f0603793c0a88f04540058206a88b090418952938dfa4a4aa21c6dd2735493601786690cbe4932a20c07300d615128ebc6c123ad469e0738545058f01cc1894253890a1c2416182c7049e094c06791a6a87f1a9c35c82a8a87b1b6c3ac87b8a877135427386baa87308a4017803d02661fbaa1bc13b01d615ec08c54358a260302a19c8f50fe550c60e381f486b308fc010919906b250be31b81f4a85b08cc109542b8b1a049aa14c78f073d509e3db9018a84b18e4222542389ba1102a10c36d037e082aa0fc421235219d4222541d8dae1aec147863ca83701a42a2541980fe037405f47bfa22a453c3df5417a392505689583aaa8270204072809aa82312dc2ea5145a5464fc42c781212289503e11d81f4a3af475c3d2540da4064f3aa05c18302624ff407787ff1026045a006c7ef00ae205444e8119001a114aa04c40f01761042647c5550b2131a6647859b18d1501e3b085a10bc6160aa02d0f321d2183c81054038fe2249aa00c31f22354ffe06680cb20054ff603e80a8a7f703640678ea2a7f3120c6f553f782920d8a056d36101594fd6038807307414fce0a283a0a7e34a8c2c853098e924c229f7c071074146a624491a8a7db06fc0ec53eb852a07ca9f4c3c907a62ac29f3c7af0eae111427853e58c7610fc8d453e38f8644cc30b53e1979a149c5ef53df87b21b3c3d553dd8296042a9edc25f077d4f6639683c0a7af152c9d553d5865a0f029e9c59b01fe4f462a5856ca79f1be435d53cd8de61f129e5c18f1d4d4f2607f833ea78f0c649b653c587b24b463a392d0a787166c30a53c180d20c4a9dfc2650785133e25184cea77b03fc2b753b98fde4ee29ddc6f316054ee646385a8a76f0f7c59653b58ed22da29d4c8d523de48dc4a893a8a76701a408251598de645629d8c6f908ce19529d7c1d70e9a18ba9d6c40111f94eae18c891ca7530fec3e187c10d2e1c7c1d953a588064e929d3c3cb12414e9637987c2a7471dfc32a53a18e8e1ea29cfc25b05594e7612d82eaa737096c35d539982b60ec29cbc153272b15342e15393864a4a948cb539184760c4a9c7c85310e20e4a96ac75b25a94e3615784eb0c854e2e45a894aa71306d480a5387a54a0f029c2c4ad26431be499053838eb618ea9c0c75326254dfe34c85c0a6fb01fc013537b8d9e1e92469c15911a54bde3a492f6a6f30f448b085c8a6ef1bc48ae4585822616742c253758d9a4b4a9b9c76d0ede31ea9b8c14302454dbe0f7863c90d321a41bc536d8c3e1db448e536b864a0ef29b4c26b077d4d9e32e865689d313a435d536587ae1d243d453638fe224e29b0c7ed0ffd4d7e039806f0b7916de089876f0a9616da9aec6b905594d6e18f83aca6b3051c0945357846e08629aac1b520854d4e0348546a6a305441d6534f864a0d7a9a6c2a10d754d2e0f793498dae190a9a3c747257646ac8bc53458d1a1e929a1c3df0f714d0618d83b0a67f09341d7533d8e021aea99dc54b0ad14ce63b3859b0f8244cc30a492d87f624b299bc3250e714cd63a3859b0f5224ec30a533384ca1052998c8b711ae24742b683330ef122be24282310a6b22bc29a532f8eba1cf488e532d92961f843d2532b8d8e1d143d25329810a0312993c25f232d4c960409168a647079415453178a9a4c5a40dc81b02ed4c862338518a6371d1c3b3859b2636185298fc4250881447688e85c10d1a1a543d2884d0f794c763a7891ca62f1d1c887911d0b82252c98b531b91b623643f091150f4a1a243de5319a22a170498bc6950f794c5632e844b0ca94c4e33a9304a62347bc2e153058caa196435086fb23ee4c14109530f909a1e9a986c6fb0ca94c2e0e381f0a61303fc1eb856f0f4e4c1e45d8942a60b070c31e5303884211a2980c7a724660eb2979c6c90b361d2c2a584310ad2131c45388b8a5c3054495951178e7a1d84970859d222e112c46792f30ca94bfe37b848d0936195297ec6f70cb6195411c8686a5f708e410952f9a3da170297bc3d70f4d4bd645e8926a5e7235c32e8774a5e31f8445f443f8daa10fc31d52ef84ca0bba976d1ef104d4b1e36992c6a5d7051409152e9829a16f2973c2450d0948d62cd910f24694b961208398a5c70bac1768263042d4b862a9859d222e4b7e2c192dd9182233a42bc8570fd14b6e0a48106a5b309941dd52d78cc2478636491e0a5ab07bc1ae52d3a3561e9a968c6cf0f4d443e8f687e1221d4b3e218859b0a961d2c2b452cd8da618ea3fec7d70ff94b2e08c92c9901e1f7a963c7570c754b162518910a587452c30a52c18c5a4afe2b492bd917623b295dc6cd0f494ae68d587a89257149c49552b384a24aca95bc6cd24c64ad68d587a4a5670f443d392b1a4660eba957c0e101854ab62d28612a4db05f430b52638aa6496625185c0a48f090c3405245894a1702921c8b7119d48be3a085a50ee90c163f48857060948262ca858f0ab2048a8ffc5550ba54786218862ca39b16843ba51bd84a2) (ReplayFast.packedGroup 6 0x36401681372aaa12140b68d930e120c126d0c6db0e5219a43dc86b318be3684aae82a92abf0d44646555d8db619a439487b918be36840a48241074154eea9d8104aa0f18840b18d371a4a18ac60b4c5f80921acc3118625091611b4a2682af055a00dc11e80e72a0e317c03a555b9b0205b4676554f80fe03026d0c6230c4a36849fa846a9b4319a4aa78da0aaaf05bc64f554faaae090439a86210c4e1ca4aad8cf302de553c64f555b82da55660af8d30aaaf090439a86210c4e1ca46a98ce902e23294aa7d3eb06c60e6a6d0c6db0cd21acc15682a9047a553a6c8d5571b4208846c85557845e08946be555582da371aaa8cdb902da33eaaa7c03300921aac358851f01ba01fc8ee954f27de5542aa9cdf31abe359c3058d5c9be737cc6f2860d1bd137ce308860f1be5554602486230c4a11b408e8074aa9f053424685bcaa9b205408b554b82be3512aa4cd5902be34daaa3c07100e60e8aaa2cde72a871c246ce4c7b8c42188c63a8c7d0cda31eaaa0c1171186169aa9fc65f185d2d3e310862317e62fb43308bee96972d2c5a3865f169d54f63fd80a6aa5b1244a884c8d8c42189c18e4c8b991a322c3368c90991b19843338c8c8cd354b4334553b8036026aa9cc62b1ab154de3998596aa6b04c408b5525911a2052334c7b70cd254946fe5533808200f468a553181ae0c12a97c01b020d54b633487712a571884311867c98bf0514a944c5d8c42188c62f866118b954a63998590aa4f37bc3b98dacaa3f547c6b05525aa4a18843118c2d0cc23092a92c6210c46199c3368c22aa4702cc28f5521836a299aa8fcde70c1e37e2334c7b70cd1547634e85c6aa371884313823f03e95466921856ca5831b2421892c0aa2f35642b38d5eaa2b178ca89c5530b8554463108625088953ae26e84910885275e1b68d0a8cd319a431186210cfa30bc61394eb186919a63e5951107c20f8c334485f8292042a429c49101ca13842a346698c42188c3348b33185630cc61c865f1bfa54343c5829f2a0a36b46bb8339021633fa334c6210c4619a461689e313be30944298dfd0cc619941378d61037206ec1828d9d05325432429c9df13c609bc3c4950d053e0a646b08def1aee36740dc81bb0c22089c1828de708e611fc072854709c2375a334c6210c4619a45c58b8d0d7e197c6fe87890dca35846f7860d0c2251f491346698cd21e246b08def0c1a37e2334cdfd2a1a0f14310862304de0a64a8989d313ae2ca461186690cd635846ce81b903761fb4429830107f2217c49055138cbe1ac439986230ba630340ac8d40aa230f8c31086230f6e305c60c8c1b0cbe37f4593950517d6042c07f8cfeaa1f54143c84da59ade18ac6d2550d9ac2542e65d81611a8153ae32f8dfca89b0394a26527d8fda53aa42bc857060149863118c190d561ac4399858f0a322fec930927d17b5541e0a680750482541aa84c3e10821541e11e82aa8a7f039429f52618d621ccc2ea824e863b08f40fa424f8f76311c93042019aa2352c19c8ce883a7378c6f9857b1a390706127820103a60c740e055058c42188ca81c07100de1a02a80c8d5246e0eb2a7fc4a50b8953f624c94fb81ce1512a7cc7570f7153de372875d23914dbe3ad936ea43b123c90e54f588f210642b384570b52225c46354f383960cbaa78c6d70c7550ae0a3942aa43b08e490e54ef88421112a76c4b70a3d53ae41181bca9d308dc10b54e781e2050c09354e5838607c2a71c0e322d15386160906aa80f154ca0354df865609a41dd54dd8cb64bec32a54db8c8608fc31d4afb8a5a14ac57d54d98dba0abaa43c73f290d4e8e9d18738a9af038c07384f4a9ab1e0c39c41af808a010c0d754d1a3d25342a69d4cf07815346a6783c2a3d31cdc8f454cf8d7209a41358fe68c5b10c431654cd8ed24722a65c23d03f14dd64a891daa4c74dd493154c98f4a46ac92252ad8dfa0c428a5d14b255949b629584a50dce1b043d289411272250c45692110fc6142c93685c4a98f119c9d894b90b2e196c92d82390042084a337c22b0cdd5316a51870aa987044c7b454c18a4a1462a5fc145025152f64a088e90e1547a62ea84bd23d152ee2aa858ea973119c2c752758ece49d2a5bc6d7055952d632e870aa40b481435c83c2a96719b43ba51858c464612a58d115244d52be91b8953239152b62588900a957521431754a9a90a1dd2a53c32923320d8a42dc85b125152968e486970755528e46b890e8fe723ec3f954a1a63e1104210858e8c5b18b426388ed915223b2a4fc3190fe1527633a8790a93711448ed8603129e22b42835499885e131aa4bd245292b47bc4a187aaa9270744321549191522452a47c6e50d8614b4385548d849a0eaaa45c65d05e21c32a44c8e31219521e336862ca90b238c49449179086245aa41c2b1055a07941308026a9030f443d5547f8e920f2c3d3536f8dae4dba9c9c7a1272551f68e9870aa8f71d1c3d2486b928e081447b886b06f951e629e854701c2148a3c2c7850e710476010801b023a4fc28c4c46d08d246249e75477824e51d607c80f70e7151ce03f80dd22d2026ca0c80bd28e312b4380944290072274401546fa8be1f7aa36c56701d6040227dc6a10d5a13d2279c4fb0d4e13caa35c4ef09b61aeaa34c3270731519e195826907815196417888ea8c70b84a2154618c92))) (q (q (ReplayFast.packedGroup 6 0x1ee4310862507b60abc0ef8c5d1ab1077e1ed8d4b04de19a436d87290d6633bc10082a9055e038c2988d6b045632646a987cb0ee21ee439a861b0c46189c3158481127a09043c683131abe0acc5a3833106c6077c10b882910620f046908d4d0ff620cc4648885037e08243399461040e1b8c3238d5b0092317c6ae8707176a477404d80f10982342c21a843906e600242a7841b0aca1fcc1d48258976b0acc35586b300ee01fc66582ef019e029c0bc8410968f354c5a3833b10be33a25a3c621165124f66b58d4b0c56354c39a86210e5235441ae8335165114c66a5802f1aa61dc439a86210c461ca43c592470f125414121917d1aa20d7423984991abe356c19a82291aba05040208393165a2c9c43985310fdd0f6e33482010ee218843118ce5052a353c6bd8d5900620f6c6b5878b2a3608fc6a88331168e1a04116839308e6123c24c88731ab6357402080db0fdd0f6e67282951a9e19a46a986db0e5208043dc86210c4e09bc3d1865d045e24f46a8879107b62ed40fa8ce900e60cdca268b2d107b1c246ae43db9aa2354c3b887350c461ca41988b4706be0e4c0a5886d10de5574082880f107a342c07483db1a42054408a836d22ce353249ecc8d06a224f26bdcce5052a353c31086230c4a111424a8491091235ac6ae8d5b22ce1c246a68cfd8c9230b2672c6692ab52d1e39a8729168e0d7c6a88133190f55746854b4786a21e34674813b1abd164e3338c22874723a4468430599ca376c23e8dea83b333f49378d7a8017002c0ec420187460804a9583052a762d1c2c94c7981ba01fc05e45938db619a431286210e521ee4222826f18ee324caae859302c6513463445939a9234dc6848d29090200f42c98709289a34ea634cdc71b2634446dc8ce50e1200f42c94bb58c42189ca8b4b47aa761cd435986690782189431086db0e521ee418284452a5608041d186b1052a0d7463b8c93168e4f746e38d311ae236d46de862b0ee62ed40ac8c87120231a463c553baa5608041d186db0e5219a43dc86b3055a2d1ca9bcd3102c232ba677c03700660aba182c47300e201b4a95820107461b6c39486690f721acc1378c77192604f467782ad2ac254dc0b18d491a5234dc11880d7006254ec272955d1a760c146845537827a11cc036806700be371c6c98db50462035c01895370136477427280f11b723444182c709007a0c12a9bc07128cb006c0824cef8cd2080463b80712a560e8c36d87290f721cd45a38d3102c232bc14a835d02152d1e6498c770e6a1884312872902de058c6518d49052a31741ae8d251a6e4f7419a862b1a7e1dcc5a34c939b46058c6964c7d98fa01042c9c593045a364c0b18d2898fb36dc0b18d388b2704f463e81631b26164c6da4c7d827a34a469b8593806254c2100c6690b2608045a58b4e98d71884313940e969f24f46a94b4b829616f2100c6210db61ca4334859307461acc39a862700da01c4039820116960ab4154809b03ea006c082835e969701cc31086271aa62d2c9f595589697354c39a872906ba4f7449ecd2102ce33a2100c593092e123424d847300e6189431086db0e5219a448f83a30d621cd431384c109ea2d2c1af81f51ab2356c1008d4b083235ac137893d0c56077ca3284349697164c2d9848d2aba54da48fc4930889164e1d186db0e5219a43dc87330c42188c3138625169655842228073092a12245a7891f088e13ac6a88d5f1ad635346ad8cef0ee61924aae8c6b1926164c2cd8c7c969f0e8c6a886db0cd21ca43dc8b4b0c42189422384450bae125439a86b30776357c6b58b4f1a41558e310862518b9558635986210c4a3174156555d828603c40824b4f8ee630440ac8b9096970e8c3348b4f1abe1cd431086270e522d2c1ae81eb27d6556e6a99559994a05a46904b4b8c42189c5a58d511aa60cdc19a8ce91a96545ea8b81f499e7102c3e44b4b8c46188433e8d511ad618843118773169533aeaac8cf3066a33aaaacc337067235c25a7c3a30db61ca433487b90d660ab46ac8d511abe1884311867d1ad655643b984e5169e2f3c2188c26aab3188c310867d1aa2357c6a78d6b1aba1c243b98c34aa2f01bc0f5810aa7df36e43088dbc87470e8c122c6230c4209149f78682a7ef139404d4da187364fdc1d04cfd845608946b64ce5890a12046e947eb837e1faa63dcd711b7236046de802f04560364242803f037e04fc3f54c7798ee05b40b18ce698ef55646794c618c4218942234a1b81a2036465b43a38db61ca433487b90d66368450d82a9055e09041d1814907413176275844687471cd431086250e520d8caa383a3029a051462e84eb0885317639985930c42545c62e8cf71a0e339467a8cfd19d615ec3158c7b18f2199c63b4c5d8e66164c0b68dc71b6e34446da8dbd0af6159c62e8c60aa2f1ccc39485930e6a0d8c6a98ce91ab6352c68595171abe15ec19d8b369437368436d87290cd21ee435586b1191a0d4450d955109ca039429e809b00fe148a50dcc8d06a219a450d82952aa35544677555781be55561698312aaa35544657816b19e555460b6955699df354c6748c9182e2329250dcc8d06a208f46d086690c46189c13782170c46286c6b58d5d1ab635346a786490e1230b250dcd910c465544aad803f2aaa33dc6838cef0c9211dc3848a1b192206e4a985555807e) (ReplayFast.packedGroup 6 0x3dbc198832906be462c39587550ca242541cf90990b2e16ca05ac3651ede087401180b5212a07541988329020210cc787835306c6456c849839f213205343c783a0873f106402a8053073e51b42b386291016223421b435388663c3c08081d506520cc405a909506ca3dbc10e802306a61d6cab79093073e42640a6916c886707541948d931b2a03d41aa8738873f15ec02a805328da159c402880b101a224c44688b10b4e16a43b88432820302d4010810083fb006c8b441d5816a087401080231b2636542d681d5213e08ac112904d20d607c40fa942f042e084c8d286d72626096c1cf82ad0d7601c426c844083ab16b405a909506ca3dbc02a821d0042008c6c98d950f0e42642bd81d50c52201c10b906b043e41348ad9093083246647878567086e2224449880f08ae07f4a1b4807a6260e6a0eac3651ede087401080231b2636540fa904d043e41ac10b864523323c3c0ea95708f0f0534a1441d5883201542bd8457112a201c44181d48b5b02d401081010f0e0e6a080c21d213e08948358217234a195205ac21d00424874892909f0456413405a87530eaa07d205ac21d0042449484f822520d6084c115904d126e364c6ca9199016a07c40fa942f0dae096c2449567055a025ca8340b59e1e487410e8021224a427c112906b042608ac82689370ee2364c6ca8331287a15647da80b50f1a426205ac3651ede015402980b50912122c84990970ace51b440688b10b5a182c84e40b586ca3dbc029804f043a03a4011950708d213f405a8eb71bd61ffc404946d0202424cab481652a77426c2758e50a24b24dc90e877106ca3dbc02a8053043a004c01080231b26365424787870f1e49bc8cc909920d63c3c10f904d22b6424c2b3953b224a0cc4a36880d116255dc2d4553b86ca006c00c80130042008c9f8846c926f48743c58936a4df194410b4937a43a0e5c10e80130042365484f822b044a4134835893703e207d4a17821704261b5c12d953b2acd487690e95731e1e49bc7ff557786ca3dbcabac577213955ce6c98d95233154ee15684d90ca549beab9909906ca3dbc029804f2aea54ec410880f24dd55d6306909ca43b48741cd526f86ca3dbc074909d0aee49baa9dc1bd02d654ec728521d8e56364c6ca943d0eb6413410f822b20d6487484f5573843a05341d04c4b989606f2219c055043a106422984570866191429386830932425a0eac05500a651b42b381d4aae3424cab7c495088955b6247846ca85f07c4a7881f48c6f13ac04d4365843a0d948458145285e0e621b2c231213e0874010822320d6085c3289095004608a48268d931b2a51d41b2915b21261064198864501e23c3c02a805301d218dc84c85670202201444984570aea427231bc229209a08c484f8d931b2a0874111906b28ea0d943aa863709361a1aa17c1452ada427c07880f7043a364c6ca942f22d955b607c8d931b2a08ac118904d287a422aa17c0f9004251d4a1e942eaad7085c83555698ace11048495567884212242205565892616d243ac133046204541c8881790ea205aab0d475024955662468468aa77364c6ca8179030651cc75b553780fe037404d553381e20694092551781e2049aa83c013003201d2a82c1c7065d46568ca8104a9cb4664082543d86a60d1c39c542588ee13fc299542380d201b42de540b8846110a9f7c91b11e2193a976c107232b46548cc527d8cfe096c9e0526f830e54d2934c6f90cad498604080830d75456e24a9424a2ab08cca724e038a0202a26f5c18f27f9376e20c864908a901e603c84c5012136d606e91689af7143c28a86ba9adf125c2a34cf18dfa1f222c3c7610a961d043bc89271132161a672c3e328790b3616682d70d75336e2bd8116850b09d4048427b84f61a3c14243658c6e0d9264cc03f0fd221d41c64c93804a07d263ec22906d60e3263dc01f018131a60a5810498bf01b48aa4bb5803a02f25a3c21f037e077249ec8970fde000c229492381ae49f2471d2ed0b8d20c6073915a8fe70b4410a801d018119ce018847f0fdd19a624894228c8f01f4053461b9246380c0b18e0a8a6354dc0b781631945080615482af01c6026a0efc7f30cd2077c1008c76860b238c47842018db61ca433487b9106200640ef82010f961acc67786b10e6a1884312955d0a62191c3c6891f27ba052c1ae81eb060a139424b82ad29ae01d2182c7350e524f741ae81eb0662052c3b886b319de1ac4311826f09ea0a5404b8075091a459ca9983050c42188c3398c9318fa186c439cc170cbe3062339cd91060a324c63481bb03720e4c0b188731a6e00c43f746478d66188c313872904de1e4442f839506620d44157821709d6139430d86730c8d14c639a86210c461ca43c587892a0a042c1ae81eb0a6119ce339816327dd20c60ef86db0e5219a410087f3106224f40829505110924f63348c7703bd23266fb860d1bfd20c63598cef055e02548ee805b11911fce41887f29193041463b4885821204141a8814b0f2120c635887330ba91fce36d87290cd2176c3dc47078196502a339cd3f0c2234ea323d50718f5186e6e3856582c63522298c681091e12646f99261184110e621c8b9516de0fcc5364439a4d20fd41fd8a3c87b72e241fa8b6287530fec518437399d635bc6d1833b19e109660658cda83bf1b6c39486690d66)) (q (ReplayFast.packedGroup 6 0x507299cc5ed267116163b78584a54b1e849524429809210a2894c4a3225150b63b4942ca7071d6c9c1533b8e8e4cea0eac18f03a931f60988c7c8b0f16742c3411d80c604729b8c0f126e1526e378949a90d71db4435526d8be649b29f2c6d527c948d62f19234908b1ba44225429863e50a2a7cc6f729b9533637294cc823304d408c4785819e1e12142c0d30509376e2408dda99b704d466d4079819e01e20e0c61d03811fce06f87f2a8c30894a30541f892a507aa7ac5f5275949be071926e900b12cc4025487828654ca9f6c21f27d9515e35f9486a7ff0524a2b53eb84764faa9fdc0cf27fd4dde06d93fa920718249bb48ef8f32240a427c24111dd0c0e06683032a7a213a6dac07f1b6953be24494eea95f0374aa7546d892654429a5c75b26954c0e2449302a33f12248cf518d806e4632a1bc70101760bbaa16c3f5295e46daa14c24d07ea0eaa9fec6750fa14cb699694cc9b2b0ca46ca53f7a61e53329c1c1ef269613aca6c535ba46e25143d4533782b21712989d23d07611a26344868f282d4bf625891fea4930904924526f84760a5418a43558292042c1aa94e48b5311042d48444a43b120c06d87de927b039404f41198af603bc08c400d808215ec000c00d127a000440a8118a31700f409a87eca2db07c49c181f2a2b701cc036831483b7089431581bf03b544ee3a9863c8157002405551258d4e147a872c7010a39427e12093c10741425e082810b0036541c0f59168a12b1abc35c8522a1274bf433e508b85ba1aea323c17d0c8d004e0a580130209215635086af0551209642a88249f6b07341364e0381c20302418c243106137ae8fb82169b2b0c9c013495381c2151249bc1c32859231e36684a3098d22c63d0933691270c9c1949202911b037c88c48898942131a443d1d50e21220e97b831926c50bb6245846a83ab37ac07781d485cb0bb435782e4858b1ba416248198da653e2406c6a90f71202e4a987c29013252c43c935a8ff71fec278480783ce073a319c94124d618ca402c09504c202223fdc6dd22d213ca3c7d11523b519a63f788c70b5516b6220956708461462029d3030842460a001c0031ede03c405a4003800601cc02985730b5a4264328c06f0b6916e6234926908d916b6aba805380a63ffa2d4c6d50c7910de14786ba80a73ed4098803d01d205eca9a8053102910ce0df820686b350ec04d4055806211f43f74053800601ac029801b0046057c0b08f0f1ca2426c07980f50b52026c84984e50062425c06c83590fdd000e7ff80b51f6a000c84b80552132004c07281611ca1015621b8fff08663adc0658003212e02d40788f6f02623ed40bd803d00a603a40118055212a426c3349093006211fc33987df102a1fec32840559ffe10cc75b80cb016a03c47b781311f6a05ec01e805301d2336c40a867300aa424a21bcfff08663adc0658003212e02d40788f6f02623ed40bd803d00a603a424584970922425484c909319b619cc40a44338006425c2198e51086e54da219cfff003305847da40138032004c0a5849700e901560019097004619a484d40039ffe3ed400d81611ca201540189093000603742d4400380aa000c2dc909f004602d407980f506b23ffc06c80f11ede3ed40bd80211d6e10cc84a87850a021ffc44385ad08a910ce02a80312126008c244844100aa00c48498fb51ffe0584a9d4055804602d407980f506b23ffc06c80f11ede04c47da817b007a014c07480211b2636543ef87fb101e045408b857300aa42542198eb727fa191c27e82b308d2084c03890e5232a0e82219c0b501e23dbc7ff8131007a008c07980f506b2036402987df00aa42547da81611ca2006400980dd086642640a58787891a01d2219c0e900a602d47da80f11ede3ffc01180f301ea0d64098803d01b21f7c0bd880f0865015605a80f11ede03a47ff81311f6a05ec4078055022d1e1603e8e028b73008c05a80f301ea0d647ff80d901e23dbc0988fb502f600f402980e91b2636543c787df101e1e1c08b90950ae6336c84c814b09361e142dc478f804600c4017909322b641323c3c48f01d202d47da80f11ede3ffc01181611ca20364098817b003200843fd880f022a045c2b9926f08d2439427e918f1bd6037475b435988e6121484f8d931b2a11f41ac4651a7fa045c27e857308d102d605a8f0e8c6b42441b5908a8b5b1914324956a8b5318dc84d443789ca426a219d575022d0e7e24087ec871703949fb43658f0251d21acd093088a18d439c42b18ae654d2153c2a70d520ac21a9c49b0b7904062898544816b3ffc0af8fb480ab160484e40538042087402a83651ede02d484582290462413484f8053091e126c24a90952132424c1a98f0f073e0cc41c081f50c5204021a9c0b5211608c484f8229209a364c6ca835880a702d48458231213e08a48268d931b2a0d6405a908b044641ac10e802100a6085a0ead13b022904062b38419286e549421b4053804602d48458229209a08c484f915b21263c3c111906b06ca3dbc02986450ca242540809099073e15ec1c594f48203008c05a908b04524134118909f22b6424c111906b0ca2425420c8021043a04040fa86750c8a16cc1b28f6f00aa014c074857308ae227440c8fb5022e05ec7ff4101804602d48458229209a08c484f915b21263c3c111906b06ca) (q (ReplayFast.packedGroup 6 0x4912b4bc0a10591315e2a19394989b1edc7ce4a7b94f6315c30486011899315e64185ff18ad4d6e9ad892094f72a7454785fd14f5485e3ce86ff242d0b1e03682c6ad2b1e7437f917eacdb59b41e155d38812574ab1cc55b0aba58e435d5693895a13d2b48d2c9022d5a3e2058cf0ab130f7cac4568d82e23892961d2c3272920363ac83df064a2032b45c52b0bca452cae2561786a6126cb0b5689a93e249a96cc40725b1527e3b1949ea7371bdc32a52bd8ec2500c8bd477d8db6077c9cd462f8e8219b435f862f0efa0dfc1ae92bd06bd18be497892924d622d4317856d03a203f41b150e9a1d21edc883568789261122482c90511111f6e3ed8116ad0b23a446f56838da6190a95fc5a50e82588c33692bf24d61c744978774ad0300e401b8642a57b03f40e8856d257a18baac4c4072b114afe3a08431257e588aae2c5e52501551e32e95c499e71bfc67952e9aa8e4ba2b3fc37f2b7157e62a595f8acfb12c427b567b8b3a45ecb3cd65b0ad159de14a835aaceb498404e5673a3d659c63588738a2370c7c3a3911aacdf121c334566d84be0fb2695cd2b076159ae39c91eb864e47aab34cd950e71446e2a5911aab1b0844ac6566787860efc19283ecaccb16641bf8790886b18ac21a56638ea65652b30c72b0f21597e0b28e42acbb1c0428f565b8cba10bc31d565984ca10141df56578e5a1e42b2ac6d52275594e37a88faaca31bfc3e4511b8ede446a2b0c7750ac2515ab14d14f242215340ac9628ac9f057c2b6564d808e012432d564b840e20e641c8814a8031d8ca0055f38a9a57cab24c0bb0a35591e19293beac8b081448356438dc6199c3af864cac831b5431d456f805a00c42b747778cce1d7c3bb463f8daa18fab1fc75b270d581e30f9606ac7b4664084563b896e1742b1cc26704c6009ab1bc529111158d625b92148fb71f6c40a56338ad258c645d8826ac5f187c37688faac5b48f41d7562b8aaa1ce28bdc74122f558a62e396278d3a0ebaadcc7412b7157f63a095fcac4b1c0425b86baac4710c4a2b5621888a13cab0fc1592ba1587640e8174ac371c0428c517b8ec245ea48bc9170e215866038961780de1a1ab0ac5290e155226373866d0d7e10c4294945729121c2ab09c15f1f795846afb960f90f658362e386991239582e0f795eb003e0802b04d55d0355563e32b958f0cb5581e3b5891cac0b0b0c8df864ca4631c34918864cac07559ca6e5601909623a416195ff8e1a4d9e0fd9366abfb187c3af959a8fbb20bc3ee5571864e55c2afdc6f70cad57e62ce856cabef1e6446788d5123a48dc34d83b2abeb124c22055f3894a171aab8c25d2ae157c621295eaabdf00dc01982a6abdb07ec32b55e9a8aa57a431e4eb983163ae2af5d34b26de57a624a84409a571c8c47d48e38f2e34ac47153ab8ec64eaaaf3cdb50359579604786d10501578e7938e6502d6408a7add0091f32064c7ad55e19d4a3d7c0ce90249d9305c48114e8d9d923e1c0c58e8c9d93061c0c18ec8abbf3e6c80a81931eb957760b38f9aabb7097c19283dd07814c9e1ee9326a4331b9c90c55d9840a5682aebc40704ca0efaaead4cf23d20f020f4c75b03d1574e1e186af0f9113b626c84ed0d754efe20393beaba31534ae84e5d9f7a404c0b08e5c9c2f05b40b78e16aba3128c2e355cfa4c2026aae6c0e3013d572e35086ad09e1203640683c0ab931ba438655c78cea195a0f4c6d50c7607a431e401980323ffaae2d4990c75570e2029588ab833e640b48e368033006472855bf80ae227c29955bd8ea619d49c095bb8c7a190424484210daa1102adcc7610b3a1de2adbc65d03a218f2789d0071e26057c7db55b58296041aad9c04908ca009a918c1fb246156c635685d4ab2f463417382ef0476565a45ec8bd121556be1218314ab5b15342e355abaace18eca6dc48f29b556a60738314ab4f1cdc2e955a5a326496c2cb55a386560f0aa6dd4db0d0a18eaad0c75f0dc6199c32692f50eed567e3628280ab3b369c494959b8f2e153448d559980de08dc0828360ab2f037c18a5131817606b20f4c1e92261565632194db03e1564ea7784f4a42b1c0490a511384ca10141e1469f89461a7c47d923711a2444a97cd2750aa617e497c894aab2347bc2e2558f891e1a1a991c25d2645563637d82e72916195aac5c65d0e1956261329196ab0f02cc28d5585818a02141e0558381e20492a5fd4bf0252050c1af55818d8e1d14317557f896217428f5c737065247ac2ea557d8b9e17442ae957b897a009aabcc55b0976174aabbc6dd09f155d625891ceaae736841ae557183ca073a907c60102a6483a943c205250e54eaab5c24b253555a6364861d03ae092c1e991f3107e449aaa7c661128d45ae300815b0f861f0434b86950e3a45aa3a6c74d0cda5492a07c6dd29b2503c156553d8f2a1bcc12883f911f621f446883b30e4a171aa3fc01d04ba0802040c09d01020efa421c3d504960bdc896929b10862512987d30f239121a63b6820510d254ea9d3d47f24664e9aa9dc65f128d54ce18d83c926a1523618d83c7291954961c287630eed4fbe30f93eea8930394a24540d8c465032000c03d00014e1e3d09386a2e3188c8b8532d8d824cb29fbc6c127ed4e3636a938c801b11e400640538912014a9d1c6232745525e2f29496a7cf1b649f3541d8c42) (ReplayFast.packedGroup 6 0xfbc3e38c1b08760f143da87b111ca102c57682510dd20eac43e887b24d6212c47a88e910ba235cb6f8c190ac2305c1a08b2707c62b0436282f72bfe241a2b0c8d70e8218742b048e5a23610ec3db83c517120c7c3b1836707de1d045308151075a21ec472919b1a5d239618f87990ec61d043b885b317f6152c2ce8d3d123910eeb568b89063e1e643b1836707de1d04472840b15da10ecb088c0888775ab41b388e508162bb488d8c1b0f3a2e2418f879907de1dc489a92bd178e1ebc3d9917b182e1884a448ac12802582c9a5843b04ba559ca7c548984a20f3404782f707561f9cacf517ba236306c3748b8904a21e643b183050b0e52248bd8c190b322f6c5fd8467297523965c4876306ce0fbc3a08a6111ca34be604854d2c1d23965c48a6102a20d9c206911b2d5a306c3e3879d063e1e643b89135257a2f1c3d787b311ca305c3108d2f04b6582ca00cb27073658f41c280ff07923c5a697cb89063e5ab43ce911b06ce1f1c60d840d14c2054489a8bc711ca305c3108799257a1ecc3d789d1139a1d8c1f7874115820f341d68d2f10f6217446b891d06821524b748b2691cb0d9c1f794892c462f6c47284b7229e1df4b6683b28e9b5a243a652bda26a20645e38c170c3a19b4a4492bd2d95446e60f8b8906ce0fbc3a083d12802446c2a68bfb25ba3022b7dc689261d46de49c8697229e46da422c667040a2112880d5f722015be63cf91eb2de55bde380877c8ac3158448e56f5864a0f021a0c741070a03fca9295b706815bce311962aade307bc9a584eb054d58462a681592c2223bab77c159151d5b6e1c2954f81fe0f2419f524f84a20c7c3b187410a96247443d88ef0756059c9274305aa9e0c1496b563f864a58fab07c31f0f2e056cb6d9101ac1e4402b76c0f702555bae1d592330f4d161e3a084310b0d5ba63cf966aadcf1b949fb55ed8dee57b2b72c31f1b35315e300815318ae1ef29e2d3c502a65ad2afcc7412bf15b8e36087a4ad5747b42a685c70d32566a9b1c61d26c64caaaf5c0ff1e7946d6230842ca23f1b943788c5488774dbcb0595eb269607bc130843b223e46d403596aaa60b18ecab39304adc34d2caf5936f03de447c00f806b04865aaab5bc3cd285159fe126942cab73081443d886706f14c56250870b262a141a058c06b01624b8aa54c61f295156764a0893f11ea235cace55a1a8ea04aaacec77706d2590a96ec5550baa4b748cd558d84c65632a8ec881076552a633392bca8af23bc9288946a5bb12c42f0523b87a2446a90fc6e5265946fe12892d0a20354741d950d3a4765a7c4a68691123915863a0866d0ac1366e12683cf2d6e238e91983aa8b0f19b4a54945686e304241b7c32d07790d9e8df8367139a2744a6843678ee230243e891bf2dba2d8c3b88c1b11c616cc5fd859d2b3a44041b3836f07be1edc593839b070a434a1b7d6dd237e167460d879716c61d8c3a092d907762bb412f8ac1061a0bdc6cd9099249e566c1e980fd125259fc5934113822617ec0a9921f25ba170a1b3d1bf2dba2d8c3a0837106320d9c1b78587164e568422583df2b12465c60c94df0d5e5372880cc1b22021edc96c83bb15da097cb70559d97f616743b885b316c61d8c3a08317064a2c9c1cd83852b3a56e2b70cac1061a0bdc85248e3983646fcb6e8b630ec627444e687410ee233c4b6a8bdb164e0e6c1c283192dc2238c53056e1a49a33cc60c95d915d9238e252854d02a6238ab69c4b10bae47fa96bc74125ad46fe8df96ad8ee21f428dfcb6317120c7c9268c19237e5b845fd8cf32da62bb46048c1b040a57f4b5656e1a49a306430f8b63063e1e6495e866718355b4e9268c192dba2d8c3a096510f922bb435086af0d5a306c1f882052bb247fc33396d3108a0e142eb87b7182e2b04b058b26a37f29845c48b6307e6493460c8c1b0dc6199c678965117b62bb412880a5040a251c8df82c8adbf0814b215205a3d24812b6ec7710fa55b6e1f9831f02b657dab6cc8bb0ad95b5e48c854324e95b563ac83df27255a7e3cb87bd129a5a7c4a5567f8eb259fc1af462f8eb218ba695c3cd049a1b1469552bd8e82152c95e517b8cda1afc30e917b125e49ac47488fb2c46515c385849f178e10bc29286d90bae13c2b69ccf10f922f6c356948923fe175c5e3567b8a9659eab50c6d92d415b463b0924ea82f0fe43798251282d493e3a0854b0b3a1fc492756cf8a86170ab66c24d15815b2e5ed85cd17f52b3e36286c3159d5b2648e88cf0b81490e2b692430b815b1e05d8701242a1ae417552d18dea12848f94913879e244c9685653894a594a8d9d1b312991f6635782ac89571f6425556c5927e22dc2b656c3887a10b2abdd5792af6174ab60c6eb0c9d5afe2fc8a88a68b47b43f093452b594ac695887a8ad7b09441d856bb87a21ea2b5cc7610b3a152c46088d70b064c548bd56b7879e4b429adc3cb26b55ad68d59394ad671afc47d56b1a29e4e623f9c2350fe55abe1fb93a6ad5b23c4b2156ab81360a9ab54c7b71f4d244e9198912ad4f17842e656738aaa1e7cb398900ad4b00dc01a8362ab07050cac156a388ce1be4a6e53a982b618049d485c298db181c63656a18bae1ee2b4fc91d26ff47b49bf569d929a476ab1cc6f32391489691296390ba553de49c911529ed5a6e39683170f720f141d556998a86))))) (q (q (q (ReplayFast.packedGroup 6 0x36ec4ee9679114a233c48789111a7a551c1e6924f26de582ca4596f0a49f2adc2eb8abe9a7b303c2eb83cd2c162b1a4eec5a51bda1edc6dd86990d16187461289dd116e57e40b38d3c93bb229446788dd122258cc60585d7179124ce2d28ded0d321a2c30e8c0517fa1edcb3c89af180236ec45288dd17f258cc2eb8bc28b0b1e643b1831f0e82246c494959b0ef20e14089858513ba2cc22c2c7990ec60c7c3a0891b117e5224089858512661fc4459959b0ad210bc49487750cba5ab43b8831f0f321f4c3ac92cd184a298ca548c23249a0fbc205924f15dd24ce3cc8763063e1d0448d8929123a233cacd87752e0a52240898799186e24cc96b8c0f2cd712c4ad5c5d70ba1522618f87410f321d8c3f888b310b2566c2b4842f123624a43ba865d011a3014a448759259a2ff4b828c00ab3716943a654a38dee24dc32b49dd8e821d8c18f8799123624a44ee9708a8a3055c3ea52d78bc605649ca45858bde16124f2d1ed122127763ab86d30b4a1d0448d9706935f1b4c3cc81592b3515863d196dc88ef06d405285f31d590c1697a8b2a811b5b742b087632da6044c2d2885b011a2c74596852d0d86161ca628b2916561d5c3699305225e1974a518b1e811b5ab408985a50ac25b4c3b1830508ee023437b964d0c8a1d642b989af2df2161c4ea89ad8da65a02046c5a50ec61dc44d6852d0d86161ca628c2315e227740468ac507c65b824d6cae325ea2f2a23bc5612d5a0c143ac81132da615543b896510dfe33cc1f7919b0f6e1ecc23b964d22ea47ac326c065006e00d403183a106b511de2d285612d5a15542b987630ee211dc29686c30b0e5314ad58c2288ef16943a08763063e1e6452b89a9135a2f2c0a881b50c3e1b8c333922f125e24a449888f510f2246c3f1864d0c960ecc2a8854f0c32080c23b8257001e14aca28430582261d8c96b8af313c227943ac96f92da62f344f089e50eb215543cf8c2d060a3094310966aa5af27844f287592da61554679919b0f664b5c31196e8a5af2f343b88c2d25ae3094ad5c6212b565c4a451c8a30c2522262188888a90b25044538888a5af198496b9485245d56763a0831f2d76567498054a3a94648bab7ec09d097a2402b55c0bb22a1241625089049113149c44454b38cda52cca51d4a32e2d531637186672989440691988ea8ac34404b56879d0ec61dc418f83a50226158452f83f3036a05446908f9f1f4e1f4c20685db0f6e3ea47ce85f3079a2f64a3896fc8ac3440460781130b4a216c59289c92d5a1d8c3b8831f0f3233cc57583f104a24bd4606970f0fa64d4444888d70ac248bc605865d011a4dbcb7e535190f623741d983ab02c618628dbd679119d440608996ad0ec61d0418f910102b20fbc1f896ab125248bcb288af30cce493457841ff863e0fcc9a8408d879a1b1412685a510b61d8c1f888eb05ee21f443d8841109659e4140827d120e15442a7808d03fe1f7242dc7410ec60e148db885b0ef15c5e373852b0e155c56371870aab371534b3c88cf0b8e1d5c34c959aa5eb1d8c33396df25ea48bab89c79d0e72165c8c981472e2351d4091570f8a4a14ac2968bd9270a2f12b3cc6d30eae16943a088b711ae59e2b86c42f0cba4b1aacdc5a50a9a1d04acd9706a98b531491749338e8224cc3368bccae172cb456a82f715555c263b18779070a2cb4a598b2891d70c7c47557078fe224a44599679acf248bab82c61d280652cab81c251075548663619218ae03306c2f38c0eadff2f642f38bdaadfb440455f56fb8f761f42b05c77103de4d2cb0596e128fe559c357825b29b95bde12e8212adeb108422156db8e424962b66c5e12c755b2e2958710ad330bdcb44c52d0d861c428bfc79f0c461bec8bf51438be2450aaa0c1352a811f7601787dd168d596e385965b0995551e29695470e1554963a19524acf70794a3f50d3863e1e64869510182b24402869c5e70a9a434aa59c73f296558ce296861902de1332620c52b0a5a3102b11c79b2ded44063cc87410a9a4402b08c40f03594af695e85fd2d312ab61e683c9155945ae293916aa73b1c049ce560d8b42184a8b5d60d229117262e4912b22d5583e0ac8c12a28f023c3689146ac1b058430b55ff97d6179c5f455f7abee171aacfc7bb2d5952de0ac960c935f2f0c4d789ab2df22f2a890c5f1224152268db8b22a867119c2cb54018be214ac309511b849a446a95ec6f10bfa1f1290ec6f10c061f128dbc741063e5b6a8bdc31f07ea1a243d391b72df5396e72d900b02c23eea88dc6e52859206e40d887e852f1bec32b4287850e0a5c35d4d2f8e1a1c2c90e877493a3187ca19894692671874218963291cb112c283486384be52da406d55d0b211d360898b6286cf1d04b3d434184960bdcaf2433f8bc2174a089c3410ec60d9c1f787410ee2044c1e296dd07be2c9c1c2831901fe0cfc42c886310ca24cc1bc952503f619743e884070f8e2bb432b8205183118be2ed880c82275b74b5683670682102453088e518121e844e889cd0ee2054c3178c170c421d5c0898bfb2c7e2c9c1cd963d070a03fc77041138a9a1d8c2ce81128c5f306c4728c090a9a1e5c3a0861d0c5e1d34593462f91ca30242a696dd18360d044e889cd064a1d6431796f50b3a4a945fd48e5868210ee4e889cd2ba90d0688d96ad17120c7c3cc876306ce) (ReplayFast.packedGroup 6 0x509c8165773869e0e62bb8c5552ec95dbe37e84ad0a455db6250949aaa8f1bc4aa3576b8dee5932bb4c48d092e1462abed5792af95d9e246942b0b1a008c2345765808a01242cb48b18eaa22c2ae9d5d31872306c2f685f118025d7e8978bdeaba7574cbaf8409171d5d863a99760aec7571c36b8675126e44eabb0c67502255d7ebaf8a67183617bc8978c00aba7574c678975f9836299c2f98bdea053182c814575d8f6e1f4aae9cb8f1377574c39b95b0936f26dc4dd80748f0f01243c3575b8db61ee240dc3cd011e206c99f5531845a54c2bacc4fd0bd6149c29e9108aeaf240435687c8a67f0f3499f5627a1be3c9c2b390f08f5b589c3d640ab80ae1fb444e87ff01561152938c6ef24e121de3798876a7b31b6c1f0825f27b21ee272fc16b1cbd4ade3a492b69d9b05f476657558d2e1f12ba9c4ad2cb9245e36186e905ee245caf25751891611b2ba7c31b0e925baaba6c7670c0e1f12b34c7550f3e1ac425e9668ace31e7cb3885d4ace71d54b3943898eda0e2298ec54d26395a5eb4b8522ae9712e405b8522a6830f240ac9340ad671874b5951f18c3a1b1c8f89284ae9324e43d55713a46e25143d5541584a25c4a268c0e528b11326268868d09911a0e31186210d0521de43b97490e325052ba4d1c90e2621daa66c3f529995d1e36087a6a94b1da4a52527187e223ac102927105855d163aa8937042608dc1ae5743a4c20262ba0c74f01fe0d0a9ead3d5021158ae3cf962aa37b1c9438e83f9110246f2b9fc755006e00d41b055238a76548a92fcc4724bd5cf6526973b811a28f28b8c4ad22e15ce63aa835d06aa0d8aaccc2332b3143f630790fc82271bdc089939aac5342643db90b68227044c32b536787a258a2483c6e90d821e944a0884b05ee241c9b391d6ae6f2e340468b66ae6b02345c057338cda19846165731ae622da2b97d72f17095cc60468b8eae5f02345af47eb807e1faaad8d5b10f915cb61e896eaa733056c9cc87250b8548ce9199284a37f18748df890b2c2947363b091ccac2b1b9cb0a52c1891e11aa8dfc799237d05ce40e81729a5f34bc935892f0b4a48bc38e92c084db0714136572b80763b4a932d2651a5d4b861fb92e098a317cc6285729811a2d62b93c65d08964e6ab92c40116d95c861fc9720ae4710045b0533b886234f4983933aa4cb499469e572187fe2d4ab8fc3ff243d58563369614a633484498c56c1ab8a150e2a196c0ae3b44bc52c571b88c21462b8cc6c728f54f462cd93d0ae270fdc1d757098bfe5c228bdc3cf22f55c3e1fc87c2a68f097c156490588622412463d32b127e22dc4a088a70a9a10c49a388c70c1615a2b84d2d325015c1e45a88daae0b17a47d456f98a965be29d2c94f27495be62cd8568954b197c55251d98d7e10c48ec8d3ca35b1afc21884a322f214b48d650d38ed2434a95ec76925795bce37287c2a78724ec9e156e98a9a5322b70c52b28f624ec89e51d9a3b258dab5ac31f26d95376b5a947a88c7118ca6e56dd8ed245eab6cc6c128f51d6625885d48eab1d543ac87d2a98f1be4a63558f926e07acac755d1aba246ac69e56c18de217f43de55f9894a57e2b5dcc110cda302ab3ccbf117da19b45f952f38a4e128497956338a5a45329cbc5e9272d589637e8518ac171464a3ec48d08d94f0e2f793c2a56b1b94a3e921aa4b31b3438e8713256a4962936c74924d9482e304920aabf31bc497c55bb8dca4be2adcc4b72d5544a6368808f2251568e29385eb227956762f687672435560629586c10c2624ec3d255478eba1ef2a8cd5c501fe1534a8c54ff8162151a131c263249d511e2f39316906f0c643a7891a8fd7087c3f54813902620dca2354a985264552a48c0df0625522e25186d1011e133423e84cea913038c18a4861adb22182a37c5e30b3a24a449891ed116a1f8c9ca95f902be1852906d20d013951461028c32867b0f4c19e533d84ca4cf29d7c5530bee49129a8d58124ca4caa998c09d1b6a24f4041851ea60b1794a7f52d7ab3e02345fb52cd894623ea2e4c3fb0b914aee20494d0a51b1d1cb5d4435890210d2764c16b1d91494613495a2a49f1e7cb12411d80b6047290ec767243947863cf96f29bdb1d94b604d3d8e8e4aea3bec79b0ef934be3a591e099331b2c9d742538dd2094a4eec03f28dd26be3a1933091071d244414933805e326242dd4910d151a6e03586868d17128c266433d8d964ebc0eb833c8ac31b244444551a51a41122a7c8eb24a25b7a1c4c31f2b7223aa1c3c8cf11aa247491b869b0761080e12e94d8822724dcadd408d822615842a596ad011a1d044e089bd2d760f4449c914f11d607fc5748a5d081649345ff8c0102261d04b5d893f11ae250447488f507a215842a785510ec61b043bb86670dc6590cace8389070e34bc101945082271a2c08985a5011a15842a5885b164524460e4821a8d17044c2d2808d0ac2152c2a685492d5a1d8c18f8c0517f21d6460085cf0bae1ecc5e1852d0d86161ca628bfd17fe4c1432e922f125e235c474870b2e2e1a5c5eb93510b0b0fbc67845618ac202343b18771063e161430e868b0d3224441cd81130b6616946f68da7070a2cc459487b7135e59e45968dbb164a229446e96330bae2c72488c585011a1d8c3b8831f022616cc49987d30b4a37b434886990d161d8c3ac87b30f6e)) (q (ReplayFast.packedGroup 6 0x32446a94d1389fa17c453d4d118d561ac428f4c5998b2169a675c6210c46491a332c5a70cca558c6b046659a4200ec05086ab0d6218843128729194a00ac93f80c902d251b46b08d531abe53ac67597a92322357428e8d5b088e55bc6a887910a0213046b581410ee61992675d4eb0d561ac4311851f233d110e31086250922110a622cdf91bc2160468c424f988a093a62dcceb1bd214046f141d383a6316c2ba85771a29316e6ef85811a2d316631086252add1996310862318b6316432f86650a6933d63db85dc842f085c6c54ceb8a0614146ee4cd580864df2668c4e50bc132ce07891dc991351948b44c6b8f6e1f3a634c33122ad2eee272893c8b4f169c6eb4aa781ca139404f81df0bbd231631186252ea1169e2d387330e6a1ca4b388d591a6e05842ed84e51965169e2d38dd31bb2183c6ac45a79ab2552467a85a70262557468945a79bb2374c69b818101b2552467a81bd1042208c40788c50b4e3754634954919ea03a40788d13154e54d22d3cdd31bb2552467a84830b4e2a9c5dd80f11a25169e2d3959b0b552eee6ec954919ea00d435586b10c4618942b98aa70aea344c6e880452b0611c4bc791dc969b0da456b4b49846a0b448fa4b0192521dd2570c7b707d52a9e2b986230c4a15dc2c08dd528fa37424ebc7350e525dfc1af8c6a92ff0a7c6da48cd80fe02622b2c3f515b90f1e06580d719a10dce2b2817b02fa3312122c70d23aa5d1a0e0c7cf048a07041b983df17290dce12288cd038307041f786b30e6a0eec5ca424586e607045b783f103be0fbc12286ab0d661cd431086230e5230cc6158af9159a1db4365824d1872565cbc386e306ba0f143db83c711ce21f447a88e924610f1e358873302b25ef21b9c1df0c42189c0fb8acd16660dcc1e38d71119b1edc4bf41c183822dba331c6230c4e08d410b441f883e3542327c735222507060e087ce8acb342c0c78cca85cf0934b7541c18382077c33183df05ce103cbc2830d1b2d0b9e55381c10cc60f7c0ef83c50c42188c6198c2b159a2e5461c876d0cbe093418f83ab10fa23d446681fb06da0b9c4eb856485cf091435586b305ce0ba42088db5034a328432781611a152a9e0e082450f6e36b24ebd78b2b5d198e331897f8c4e077c31081f706e635da331c7b703810c0e11c821683830704bdc89d7060636ca1b9cb332f1a30aa181c6b30e6a0f041228da31afa1aac39986b30e6a188c39483731a220c0c1ae835f22ce4dc40d28d312ce2198c1748ae102b22c02181c3031665198e39a86210c4e1ca4b9f835d06be4facbc04373860609146d187350c42188c3138729007a0db40998d81042e086c16f916322ce087411c8cd51b260d746e380cd12fe2d245a6866324a50c0e1228da30c46189c1988381154e360410b821b05be458c8b3806f047233546c983731b8e2eec6888d3100fa063cbc38302977703c46bf4aa7848a368c1c283310c42189c1b68d11154e35fc037814303ea33aa553c331048a368c31086230c4e189439480f119d634c4a8d81f51b8e01cc3248db708d611b46c28121225e1e445538c8902b62eea6bfcd53020e31da6bec045008e5eea5dec3d707922ef264dcb3307ae30fa4ebc6b30e6a275c1e08b9493af0e941e697ab2f411f6e6878d1f0c923452327cd271a120db4696457f8cbe4d4220fc9d71a99070631186270566086c0e0840f2f46360a0e0c2b30d661cd40e083c10c46189c10d94511a4e35340b08ca907070a6418641c18566188cbd189f313ee189c31297bf004e01dc6be862318661db437789f113ea188461586270566086c6938d83082a05e464d82451afe077caed92f7187e2ccc4a0893f128a1d1418c81c1070623d4433837d26da193c077857f083e1f6abdfc62318661db4bd282450e661cd43948d7d2bb64bdc5998941127e0c6447a886706fa251c086865d01f64f743c84d7d8c460acc313821b2f0a35f297bc6211856077caed8c3f16661b1c97b57bd8ba63052bddcd1106da3602bdbc07100e60e62bc2d78518714fe631094ee9bef5edc6ad4de59bee121c2428de49bef4fe46fb57b98c4630caa75c6210c4a53aabdbcd4d0c9235aabdac4c1088d5ece03895108c671b1c3a2863326555dce0a49772af63188c31394e89aeb37443158d74af5f0e8403985bcaf5b0904ad4424598725e1c12257ab83be2b32bd4c34f10bd091612285650f9d5e9ea9c8d6aaf4b5ab461e57a3a8a22be2122c78b04895e865ca83d1187d5146a288b6eaf3f2e541f88b6e9a5f1d2c697527fa4fe339e0b5816119cd15966b585651bfa1edc6e3579d994a353c13a8d4aaf37342466381831a415e666928d2904ea328abcbcd4b1aa20cd46a9527fa4fe33a2bcac49b0d055e4e032806106155e4615583ea888713842214d858c4618942c6846c9adb35b43158d84aa7354e46a54b4d8c42188c5a4865f16995e3e05b851eaa87550c6fe578d83ae2b32bc5c6210c465e26036806b0d014b06311862525815e1e31086231856197c619578595f20bdc56657838bc63052bc0c0f125415dfe3108627052608ec0f95545aa8a37f241ecd6b107a353abbecd770c56375abbdc4f7088d5de6a1196a5892e1512632cc6518394e4e3aa96a5272531963a68c64a497125c9255777a3564e82bbacaeb05ee2afab36d66d077916b624a85aca84f) (q (ReplayFast.packedGroup 6 0x58c69d41db809a013c063837528bd026618586630196026410582ed19ae015c18585a719c6189c31093eb199a18ac028804f199e19241e384350ce223e441597ad04de076a21ac2410c4e18849f587350e521dc44278da0878f337467186210c461ca43c88cd30ee6325a105c0cb01320bb466b80570616169c67186270c424fac666862b0066031c3118497041633143318ccf0c9228449248cd306da2dea105c497078e015c065809905da335c20c830b0b4e338c313862127d633343158033018e01140a3924900ea334c11a8ccf0c92082c4478435098214fa105c1bf00a2013c41d882f1116082c5a383850ce10f1e04c82ed0d561ac429142ed81960264245944d19bd083628982ec82bb015c2178d750c9235b204cc043006601fc8ee830b1692169c313862127d6012c0638735078e083406082b3124a14e4176809901d2015c35887330c4634246868d0f1a2a1f6c1c581bf083251845c685d302ba20d2176c6230c4a0bb204cc07f061600cc41e809918ed14e6185807f078e00cc2d38538841b0f1c019807f0616169c10685399a3e352441e815f1a0d0836313830b0c424fac2d3807f008600cc8ee80e9078e13f42898539018e18dc0c0820c8c6f2d2402b86ab0d661cd43118d271a4a342469c8ddb037e1fdc324889b0f920f0c69a8b8d107607041fc9460841b189c185862127d6169c03f80430066477407483c709fa144c29c87350e521cccb388b49009e031c02b842f0d561acc311866f0fee1f241e18637038202f415988951ada18ac6ba8ddb1ae6192444d8b8d10760fd410648958c422a442f38a988fef069416980bc8cdf0e2c68c4637817601fc01984fd0a261cd439487332ce21aac35987c903560f0c0e0883d0c6e057c67b4637808600cc03f91dd01d20c2c5a486270c424fac025863702be33b231bc0570832188c3248ddb171a22540ae8d7307f20fd456d415d80ae00c43108623037e18ac3eb815d190914e639a87290e6659c41858b490096031c02b80310d6618843118d8f1af2351468e8de31bfe06fc29c84190c5619246ed8a9f190a22540d287d7078605745d845a7893233aa29cc17902fe02f41698dce878f0c2c03f804300664774313862127d603a41c583c68a67106422943c786162d24026804f018e35dc6c58d41037e05ec1e380c105660b4c6e483750887592c08a43c7821a0134028805709fa144c6228de1022e106440a889708a50c2e06b80d9078e31846cc807f071636720ecc47b0fdd015e2d3946d0b4e1884312956f00ae27740ec8057195a089422189dd06165ec4676816b195107660ec86210c4e4facbd88d908887015c4ee955f03b35ec40ec40578b4e110c18586210c4a015c62e8cab1971015e64685a70c421894bda85a7088653ac18586370886169ca758de513ba32b4659853316720c2c09f837f192233a43fb8cb700ae227c0b08d3929d633ecaaf95111a7601b403985390a02349466387091a520c545a4831304de349c159866e99f733ec27f8d04996f2ce4185813f06fe1fdc02b889f196d33a6ab185a69923110c2d394eb1bca27746598b39061604fc3108625005a015c44f8c9118ba32de2d394eb196e32d4a128cbe8a672ce4185813f06fe169ca7586210c4a111c2758a1b0fee015c44f8533196e058469d47f7805a00bc01587f7193d2ce6bd88b388c6f031c12c8a1b00fe18da659d3f90b4d32b66568cb3198132b62d39563088527762d384430c4218944ee8cad18ba3302656c5a7088627743948791061653ac3108625088e13ac65c8cb7195a1dcc3088c1c93bb2774659c30b02c235224eec30b13ba058469649dd991a0c2c394879113ba32ae0b08d3e992305ac1854c8d8616169c22194eb1be5110e2d3952d0885321e31086230d011fde653955f1959110e2d386210c4a1a8c22186b12ef5110e18585a708861fdc06c8de68fef1fdc1858c699a82057c67f47f798d2042c3fb830b069e31666a081631b8120f60228cb28fef321c185883d0b4e110c62c8de51a82058c6f38dfd1b5a37043fb823106ae026414c8d7700fe0c340178cdf056600ec9b08646990f042c634d7b30b4d2096412830098c3035c0688caa9673010401f8d86907b04fc09e8da884b3036412c482d8e9a2ce23fbc7290f22549caa18c348ccb03bcaa0430b8cca169c3108625199655bca968d6b191a352c115802f008600e431186271aba1214648946d1abe0c2c6a7883d01b61fdc416918b1a1603c48ee807f2f3a53a46a68c6927d91fde69087f71ac218843128c5d088e3294260807b05090c2e6ae86210c4a0c2c06a8ca518ba35824eec77318390c2e6468d4b169235340df80df192251b46af8d6b1aba1214115802f008600e431386250616329403f802701d203c4685813513ba0dd41b68d571aa20b4ca22430b9a9a00fc6b58d5d090a352c115802f190e1fa441d830b1aa235346b5822b0c4253bcaae8df72842342a185cd6b090a352c1158d4d007e00bc64387e91076022c0df86b30482463c2448d5b28c23184159977329b20c2a643d46d1abe04d46434c91992249fc6524c9180fe037431b8d60907b35446b587290b321dcc3c8883c991b35ac6468d512a5a1884313872928da357c3c88773107a4facbbf955a907b20f461a4c8d991a557c1a68ce91ac2324427595369923) (ReplayFast.packedGroup 6 0x4c223f8c9e113f220e44c5467193c20bac338897312ea25ac69e8939222a1fc2338c9e10ce226844c087472e3d19c64f086c107a219c243bc9e112ee25f441cc747243d19c61fc86708fe353344b446c787fe2612338c25110ed198e175896e8c6f0c6450845d38e8e1b3496991788a733bfc79b86111e750bae29c8adb05d619c431b825b0d8e198c4c289e1133227b4a66884d0ba514e633882eb07c614e22e9c5d3006600dcba38d3d078a53644d5467185d62b6c3318965130a1b1c2e9867113da1fc44cc927b078a0c944f096e70802444c4ad47f18ed245ea338c96505d62b6c4148999079a2b6c17589851052266433189652cfe1b944f045d38e961d1c4ea85a713d9158e01b80390daa190a1a1c6e50e190bae3638adb0cc6018c030803700720194033897b0e9e19c417589d50b4e1d4c32086430cea27b44f083150d421aa44ed85d307de394a175c96503ae0d0c4f682eb0d8e018401b803900ce26ac21889cd0a8e222c4f0434392ca075c30e86c70cc60f549428941127e24e4935885d224626143a787950ed20c643f8856306850bae0eb86c70cc60bac4e389cd0bce20e40eb8035006e0f4c07f87b71e0520e601b90668ce325ec3638adb0cc6018401a8033002a00dc033825b13c220e44ea89bf13561b74a0782ab078a0bc45a389ed0f3619c40ef82eb133251c44e389cd01fe26cc2a281590a563b9a5a3c6bf0dca00cc01c9285128223a4388852509ea12b425889b3226e271a41cc037007220e24dfc9e10d8e00d401c8431137e27b429c80ff0f6e3cca4dfc61d0d8e1d3c331879523b234f493289b3127e197432f89db276226144df876927ad2ce6031806507412c36acf89e895b72b6c4f442eb8db200cc01c82ea95b7567c33142eb8962175c27c42e585d646941724aa3807a4b2a548d1212266551a511c71d2435286e2f89546941f199c5074835906a13e2508c61d24ad281e8e892c493bb154c360949693af3bec72081651f4927460da81532e0926b636087aa92cf48b434e9398831f065c0c78f68924b3ab40c98e88912b3e7c9e58f608cc7198c44a89f291f317bca6148cdaa02170a44ac06300c2019403389b7112a33cc46687cb0bb923364e688cd036a256a466c0350066226a44fc6c10fad226e77e965f1f4d22560318cf300ce1f2c96e85b5137e256c4e6859b111f17bc9aa488b8a5a418241cc753269120d6256854490530f7c93d48259c163bd40b08ee28fef04f478d47db81764254a1b46638cc627a23ebc5eb2dc11d6622891b08cc7198c3638999011a2612364c75f0cce48ba363c06300c2019403389b68cc7484c331467187c214e2337c6c70d9e259a331d6ad144518de1ee927a85cf1b3c173462d8c3a47cc41f929a88d711ac2cb45d38d8248022d3c757135914e612d86db19dd0f1e07083c6891320940de445789125bd221ac0e10201107e19691128203122c08043c78916144c2a043a781c2122c2898c7b08d50c2e384848524a50bb6035806f2a5e45a212ccaf904130fec56e41dba7ba1d54a7240cf8f361e841f440c785164c92051c3391e5502663b689d0809f1b24316404d8bc21d642ee400f80a2003c685404b8e661cd439496710bb9003e04c80510e661acc39a86210c4e013469080ef001e357406780db1996353c03f8b49028636d49f588cd01f609bc1e081db10be354cbcb841f07a22c1a007c0511a4203bc04c82ed00a2348404c8033018e015c21786210c4e050c6658373019a01f46a793eb0b4e352cbd38663001e0124462848b2a5206a4924841f148d003e02b80511ab610646b5804b009e00c46a68df7037e003c3eb889d106a376c0518208809b0264028804d009e031c02b842f0c421a8c31387291a4203bc12c830b0286332c1b980cd1a9e4fac2d38d4b2f4e0e9c0ef893d09ca1ee4427830d062a0acc11a8d4d083e045441c8432874f34841b9862103522a8a185c25900a20264176c01b0716358212cc0511a4203bc04c87330e6a18843138d5d019e036c6658d4f00fe2d240a18db527d6233407d826f03be09640edc0511a962d246a681bf018e1cd4394833106ba4fb4120882903b655546ab425990be107cbcb8b0c828700cc313862519a9026604c814301a601446a7414384b2050ca9488c50132014402b842f0c42188c2d382ed0cc6342c6af8d6b1bee356c2bd8c752a72557c93f42ed84b2169c0a19529118a014433182ed0e521e446a886231abe35ac6fb877316f90bb6331841e84b3096404c41438132050c12cc0d500a23572106c057085e18ac6b68da506da34320a1c09901a603240288ccb1a9e083402885a7169237dc6b58d5b0086342c24b80c700ae10bc39986210c46359c2cb858118ea281ca9c92490476275c0a5924a81333294028c05100ae0344065830b0132286c64e85a716923304654820d196a106432481431942328c077817b04b2115c290953484b3083465a8581197d050e04c80d10616032c64e8b491952286c2d38cc1041a32d4324804300ae1ccc35987350c42188c6518259006a050c1768caf07822e341d38cb1034a521c2c78cbf2496060411d8a9f0c56329a176c09901a20c2c0658c9d169232a450d85a71982083465a864900ae1884311977f194e18ac611425981a20264105cca302be327a04cc0d901320c2c12c88cd1b72)))) (q (q (ReplayFast.packedGroup 6 0x298446f95a314b50dfe2f586c306fd158e5148a4d04a21e645338a570d8612843738a6d0826180c8ed83f9129e373447d45098d8614a425087530dce142453687950c06526c8ed8a65129e252c1ea88a7115a23a43f086a10d5e48648af965b05e20bdc47d808b144a1c5415683e1078a5d1c53545098d861f2c5308a6b0fae296a1bfc8ad06fe24ac53243d58dce23a4456852926290e4646b88670ec60e14a9283790cba57b21bfc52d115a23a4b8b9727067b1284373850685d7088c1b68391102e046a15ac2bd0576420a13ccebf1d6a0ae476540678d8a092c17b827c80cb0384a1a40638dba098404a82aa80c3004439b9765236a009a01cc135022d00de13380b9011100d62b887170ad500ce2c6942b004611b2014c74725a656b200ac6a10d5e0aba008c01100520bac4b78999006a2ce4019827905d600540328213007227844f9896f130a0c7c1f8803706fe21a44ed878b2bf500de01c82eb12de00a401ac9850b4e00cc01a803706b60f1491988ea807300444cc4033802200a43aa82eb00c200cc00a803700720194031896b1346158c320934b042626044cf8961061e269417b8067134e19d45c6808f040a3932033c01105d6018c4b580390052268c9a58961006e269417b86e90eaa190432e85a70e7a475a031c0290072018c9a589d480c7259419e85a7079e0f542d383cf0cc60bac00a806504261424486806313260fc44759237128a1e9c39e82b51425018e014875504f2018c030806500ce1ba417b870d1072197450b8a132bf619c2284c5a710f21f8447587a70e7a26521eac02900221d5401b803913aa190433a897513c10cf62d38029006e00e435e94550cdd0ad601b803900521d54320865d0b4e1c6439e9703186a21f433a88f51326251c50e401184f227cc00880290eaa00d401b914105d60f744b7896505ee2782008c01100521d5401a803722820bac1ee979312b627340da8972802300a403282eb002a084c3aa8035006e45041ee979300c200cc0088067255a10240608545139a25bc4d989e10a560ad472a816b20050ad673e8f0b05823c42122c24b079a57943f388ea80530cf4175801500ca1b1c01482450cba0ad451089fb0c7e285432f8977143d0ad601489ab056a2594175896f12f6091432e863f13c2210c4ea424593c2198c014897b067a1ba44f689ab0e921b0415a896507aa0bdc12242b585d601840328313067a1fc43434029805226cc15a8662856f141485642b593c2169c361897b0f261d243d285290d861bd4250806100ce00a426085410d8e004417580c1002a01944a08939115a23a4388870b0cba0adc2848cd908964b449cd82b5042a3aca15bc5290d860bac00a8065056e0aec96882131b11107617b956a836f1d24b71402984f227cc175896f0052278417b801105d601840db80bd05e21bf44bd833d00ce27b44ad89650d825abc4cc87f10c9a151c89241b7867a27b417589e10dfa25ec36083110f920fbc414896f0d822664076c3f1274d00a64f085a712f61d2467886630dd21b041f786fd05d6018c0308011002a019403393a7062626644e692ad017a256c1098985063200a44e394ed0a4a1c4448689b70fc251ea014c9570dd21b041f78793006a00a401c85e90f4a475c8048941127e19740db884b11d257ec38889db040a4db4335906d1e161074076825292d31d0caec48298dfa0bac1888969274e2602343c3e92bdd193601980372505169e4f6833d867a1b1c2d382eb00c200cc01b80650f96193418982a700ca019c34382eb12de27544bd896513d227843368828867b1b1c2d382eb00ca019c19e83e32f261f2c3db868712de27544b289e913c219b417b90bc92eb0bac4b7896505ee25d24bec16b02be389a4bbc2132bf5222e35f91be867b222c36385a705d60054032806704260cf434395fa92eb0bac4b789db133226142a7c25124e10cf619e888b078a0bac4ba89e912de276c4cc854f130925d64d28c35132602344ff46718ce2283a19ec06511161b1c2d382eb002a019c1f08687042657ec4f489d513b625ec4c289650e86198418c8385067925ce01a803324f1222e3e586c690ef03fc2d28f388147028c864833b1e3d20a61758061006e019413782f703ae0c3c82a46c784f227ca34fc7b7202519c633686611439130e3cb869e84f3198c36386630ce22c344f082eb00c2019418986f30f761e54019803710ee259412582f7098620a44cc8985081e59fc13c904e8987169c4ea82eb00c20194189803712f6075c26183d32099130e1e287b5098521de331867105d6018403283130de600cc01b86db2bde479415583c513320924a168984907300dc01c96810c821af4ac5462d8636505a261c5a704de0bac019803700725e4c4bd89d50d96075c316904d1c92414424f87b7098649ca338c67113d91cee07f8efc81470cd4051463f806e00e431f46718ce220e439d87470e8a158c4fe48398cc62614b8f89e08fe30bac0308033006e019436e825f06260aaa338c6630d8e19c44f088390fe2262c4ca94f71a791fc633887f1243e278241cc6710fe22784372932d13191fc639e8747140119c6338806300c2019403387f124f60f1441c8747136d20e64f086e527ee26123f8c7f110ee1d244f086c1006e5b8c900921f127226444c691152b7a472c4c7871d0862) (ReplayFast.packedGroup 6 0x2baa2c3caed15e61dc43a085a50fa21dd445786c90b0e2b94ae2852b229522be2a68929126247b445a87e3272a593c30a47758bd217945148ae519e210243ba8ad68b0f1dc43e886fd15e2161c2f48a2915ae0c443bac08d15b9161e3b8877515e61f4c2d2854d115e2b8c2c39179236e2bba457c7710fa21bf43ce87d30b4a1b648c288af15d216ccb5c88cf11ba4e5430986150a4a44343db8163280922be8fd8467039253e23bac76315ad19ae06c87790eea19ac45746918d2a1a44b644565ae42159456b49eb979a0bdc57149e98c421d4c39c48138f82179c98847138e261c744f444438dae44ea185c22f0615001611088130ffe029c00280070885279e0a5956493b306aca0481a893a70fe49e647c58ed21f048f785e70f2a15342e086950d321f1441b894a8f83179c4a887c10bce2544b7993b487670c7c0ac83b292f305644a8887f075a1c944bc49a9a76e2e3a4bcc8cd075e1c7cbaa4963ac5a57ca39ec1590e7925566268fa68ef71cfca55877a922b184cb42870a91db4b140ac931291530bdcae448a58f2e4b32318c4af085915be015802f006200b47848e0709d63c12265d07d21ed0a0e343874f0a9658c201ac9d913ce277c01a89c5099627ac1418963137a272c3db89550f9627c42f39227129e25344a5926b116e47b431889d3136a15bc9ca874f02b225e46308996806b132c4f5828312c626f44e58031005a175c4da89a911da274c4ef86e30d86132429688a5115222dc48a80350b321c2c32e92c72ace52ea476c8ed13bd132e4b189bd1396132c4ef94ad1352327c26444cb99222712141c963137a272c26589c5050627ac648c9df193a26d2141c9df050626a426488a1222a1f2c4f88c91244d0a0e015802f0db219bc3e583c513e23244913894f129a252c42088b723da26d42b7854d0e9e17044bc869d0d1a339414144cb92c626f44e5803100ae173426589eb0ea258ac97e89b11396277c295802b005e00b44d4853d11da41947388f3513a6071c1a58819053e0bb40f844cb8b9a26c4015803125fa26a425086cd0a4e132c64fc8a71282327a648c5e70be227142e689b091db18c447684c892c7272c65089eb12c61f2c4f84963992226d2141c28312c5132601580310991328e25192f8992317b42cd8c91006200b401a4ca19942272a64fc6cd193d3286650893f136a5b644ef4ca1805a22dc4da874727a1327e3d583d707a20f644bc89972bb6258a64ec7470ade4c1cb7145418922150264bc23d07313246a5888b28c631afc3184c8d805600c425086c30a52132a187c0e3061d22ae8cc95b48c6300bc018865f0c61132629684c8907b1c941d8456f8a9a15ba376c7ab23564eba2fbc76b08a21bb42fb84a50aa622ac2834011802220f2643c0112ce5321600896688f0f00443c34c7b802255f263ac011299d3186008963e98bb0044aea4c45802255ea5d8c01124092df600896d496f7004495d4b49802248925a3c0112b6507a600881e896730044a684b0d802247aa56dc01129a5224e0088892950b00446ca4a8380224922418c01110612a060089482944300448f44a1f8022503250ec0112289285e0089386942b00449f84a1380224a8a507c0112549280600892a093ff004491f49fd8022480a4fdc01123cd27e600891dc93e700447f349ed802245f2013c011004d01d6008807493d34ae42e149e18e661cbc39595a093b7156c2aa847093ab1bc43b385eb0f7a44ccad142158dfe1bdc10a49cd8022125c91c49c7826604524dfc4c12eb1231e3a588c693771e5c98e49b7864a4e4a4d9c3cb2e9d26ae3c991f0934f1cdcad247eb805e1faa4d2c7472e11268e3a396e88fbb00fc3ee49758e8a25d24d0c74725c1267e3aa959893331cbc0ed433d8a520cf24cac7a12679082620182089327126464349918f76344a4c7c6f323792636256952287130fc41c449658e9e2592323c747268914ce2f6931a886711d42994037897200da019c48d0065087e10f84328197032c323498b881226ea4c2c557236926063aa934e86bb1d541ae43638eaa0d8a1afc75506bd25ee3cc8d2a91071e4c4414933844e24ca3eec1bf0fb925de3af94c492eb1e4c9b149738dc64a1a4b7c755297d25aea88918292cb0c6caa749618e9e4f224adc74926b5255e3cb965292571d0ca4f49238e864eaa3adc75b2bd1003609a800c90d31d54a53484d8bce447241cc6c32c6d20a61ab94a8900308b449147f1884a55ba004c19d025e03ac2c080092a991f9e5358a4d079e28923ebc7d714da17cc5f247d78bea17c452c47a587b20f5c555473d87a24ac2363c3d103fd1af636c91848d0f1d3c9e9467182a25052337c7510f7119ae09f813d0ef1198eb6c884d2b391936166949086c31d541b0463f8c7e566c60e859b151518fe5418a810b422a122d3c4fd1a2629ec2f28a96815305ec08b40099002225c054800908a515c601580d50fd115ae05d8701080a4bba2b1c0110e02119c32d96ab2e96084490192a30242165a0edc14b03b5142635f87610b4252ca1bfca5d14ce1b9c52b84a10a521b0c1bf8a6d0f2a180ca4d91db14ca253c45688e90ad60f5437d8a290ac6457cb59850914c515ae5338a570d8614a43738a6d23b6253c474870b0cba229c2508a690f9a58545319499258d0dfe5338a5d0ad60dfc530456b94ba)) (q (ReplayFast.packedGroup 6 0x37020c1ce9b03063d3a6f2c18b1d0d378e5378a609b231bf428f851b096a11b2492cfdb030e3d4244ac0d71b21066e44a89251d26066c7a14dcf9b9e3be2166c2cd0619377e1b48f589bbb36146c84ddb9e8e06047ba4dd982f606140c38fd29baf3df40c08f489b2b04dc6ca4dd5885e015c14f82a5052218f4a0586ba9ba71e741da87389b0b036c6c24dd1a85e00940e185b89b9f3bc43848f009b9b3ff4384901688d3109c2344dc79652197c595445788ae10848c44dc1807e00ec7454db7808e08d403a438f9c3638e41c78e349b67183c30890b88fef1fe43fb4da9827204dc0978f5c951f010c5474da5808e01d26d1c7890fa534b64928d2d031206147434da199e21f3a6ced181211610321c7c36d071d366611d824106b5035606a80d101b2395206ace3701aa400a6cbc9fd22a129be296852b14dd078e0f183609b2b04f40988ed89b27010c06e807499df063c6774d91a7f64ddc75e4d8f949a0fd45364d89847609041b04b4d9e163c347888d8916990dfe1bf8a589b1729a43368a629b133c2c1608e7c906b20d42a349eb93d62ada6c3c2f715e9360e77c8ee702fa3a02498ca6114ae29ac52e893114bd2bf66c1852d15f714a45ed4301845a4e3c1804ad395f62b4c57e4d85819a3aa26c1cbd126a22f226c0c79d28ed35fe3c687d29afb33cc0604d7995860bdc5774d758316060c7cb4d738c4e1a8c39a916d06c10d961b2812683b301040ec4d7195820bdc5764d6d81c234a26afc0e50a8d35660a381269aaf159457c46d78dae18ee3a9863a9aa71e743cd87ce98a317a46284d4f8bca17c460a48038d461ac427a47858a021e1440184329a9706949b84c7d9c8205a47d2486f9c8a3ea40b49024844b1d541a587388447088c112822f044241da112c22320d208948474223844608c4116907090570b4408ac2350425002e114836b18fa21b4437880f1056002c08a4d3d81ba36d412e8e2a902f205c1c64d3ba6d2009a69cc7090d3a456269bc7570da6536c9634d35a11a434438490d69a630cb44d3461b904a05bc30d4d2f82ce05a470248259c762092696cf4d1f3e060c74c4925924a06540bf81911d11249644a817d02f63a3a002c2bb0009063e0ce818f02f60604748419d833a063c492419d9d263d0c0ce8fa888eb28c40da8b2685d704cc17540099dde3fe47f98ff108ea141400448cb8bca168446593ae9a57127c2834d298922151a693c55325be4eba68fc64f1329347636188e9114e131cb86870a9a2f1d3c9de4d15972623bc5b64d1393f6473a687c5530bf6170a686c6210dae1aea684d14f222a0c7c1fa94a49a0f1bec3be439d8f2e14b42518711121a47b4b6d839c80130324004489d839a1ce2332c1c503e116ae07784830cca566c2d547f9827604fc0a08ef288ab12642a2407988ea1064280807908aa22743fc4cfb8eaa4d0a457c937047222ba67bd4012266286a0c7c17d031d218618d80ff10c25d02677ce951f32060c7a34cedab3a4e2c9e84ceb8b3656742f6914c99d3166cace85ed2c65338ea99912b2e99337666e8826923305641d8923d1231337645d868699b340b4797815f1fa1335e086928902f6060c74e4a79885229e42364ccf9d523fd415d900281634b8c05880730a8d31c63b487650ece2dca54ec52d22512a3e06f807494a72a3cb778a52951f05440a98ba4945b28b45478a9d18e617ec64148ed849a23b242dc6c30a5a216ca47497b91b21852382c08f0d8a0934251961f02b2234446a88a7108248dc26695e50e0a25ea636c3190ed25a7a626d12b2de52d568fd81c92d452c16023823900e92c0e0da939702a6587446a4801827a20024bcc159079256444bc45c5914e47b43f185c495ff4534b7941f7838e07da56fc17102de3bfa547cadf18da2a3a56fc6012d7d091617b82448d171a2c71e901902e23bda345c68b02da3132569cb030a522bfa54bce671e5205ac81249178a5a245a546c3cd199d2a1e3a5969e945b28b42fa85ef0bd231c2516ca2d152e178c5464a2d8bda179c5434a27944e2b4c2018a2c944f0ffc2008a2695b32b645d78b7907e22c1256ccad915be0ffc5aa4ad987f20fd456c4c4782b25b5a127cc47049d33560ac881294f3008c012832e932326442f385f514f1334e7aa81831d3d19460398650849f093c92f8c82999f093436884c2999b0b7494e86ba907b21e48f68159266e170c34e883c998b1a3438b85c099831974b324cbf8e920f2cb6e4cb9879218b265bc74f2a311a2e72f8f208b8b128c361852d0d16171265ac32703e532ce4dd88ce9963178c8e687092c1932be2aa9172995b0314061801d00d6084a655c25107f20eba642c4bb190924ee30b893b0f55202640494cc99535ce43aa806f047a53941af439980d20e62653c4a30a5a327a650d59b2585327e2f48153036a47442e24c9d8bd24e22648cf290672417248bc3d3122d313677b816f1c191de61c287630ef1245e125891695e301c49a94a918d8614b4b8a49318d9a5254962480784ba201a003c007014d230e12d96f6915f0d741938212851f03941478359a4c20d6208cc03d023211e496445ab826a16ac46180388eeb17c4548468b8c2e058434545878ee21f4c2c3877515c9161e5738aed0cda34bc2c38ae315d612b4ad5477595da19b42848ae915ce34bc2c38ae32da6) (q (ReplayFast.packedGroup 6 0x35bc3e5947d0a361e1c0a381a903051e1e3c3812703511e1e092818286ff0d7c1ad8735054501e66a8814b0b66317c3288bcb00a6342c3e491e32aaa1e1c2da84970f1209bc3ce81db0a6201e20c1c37f033a063c7058925030614a43158afc9797014c6a8879d1ca92bf62948afd10e6197c5e54d5180a6186a002c36d000935362f08e8a9a171bfc18987d880a7014c31183751a16077ca3686b10e66317c3288d4d02960414009804d00362d326a6c05303be1aac6bf862306ea342c14f862528fa1ac4399873506c2353424b944b0b6a148c0a380fb0285353614c81df0e661ca476b85dd2a890dd63c483749a17014c39987350e52342c0a5967103be51b435586b10c421a8c2da84972ed213d42ec8dfd1bce550c29482932ef9342e02981df28da1ac439986a319ae013427c4b738c46359c6a88d5b1a1635346fb858106da2dca66bc5e118a733fc65d816b1ac127feb9d8a6889f71f1c0d543758936514c3424365831e335c7a941e99c16381c6974089842616e2029c5b30f961e3462f879d00a602240f486ad0dfe1f1c37b86fd295e5a940d681db06ea4d64a57865104320d921bac2a5053e13c4026873718a50d962d98c5f035a066c3c4878d05325a9414f84430f9617841ba41e998be014c148879d054a1aec0f492610b661e2414c836509b6115e0ed84459e2636a42208709084b3cd40af8fd886cb317c04d42159aea06720f4c4d51add02262d9878900a60a7c22182a505220a6432887810f1a317c3ce89e70926214c22b85a92d0e16d46ea939b003e009427581470dfe1f1c37e80c1042a06ac0cd837480a716cc3ce8053028e0d92031c1c30429014e02987c700c6317c37f86fd2d4a13ec0d580c31c99018e3578c5f0b661bfc37e96a50f8e1ab43e58789092616d402d81470356030c0cd808906fe397c02685dd084a157459c844503d20fa2029c6510b661f2c62f879d00a627fc24b8d6f2d4a16d436e8ea928e212b402d83131d0e1aec031825d1bb727cc2ee49ff8b66014c3e589ff0dba13cc27a84b10bb934be6ed818702f63ee24ffc5b30f961e740ed85e10845226e14d9276888337a481d40538b661f2c3c0878d0f12317c3ce859913ce124c22085b500b6051c02985a9095e10942ea84d78bba108e44d92951dd2058470940538dba10bc3ce828d05263a1c02984d30846135c25684b3273611149b781e707d227ec4ff80fb1bd659b49df85491cfa03047338d7508ea45940db8749127e22dc2b48a5a8883124cb4384410886108c74348259df205c471f461b8c362094697968d1db93c0e4be8ede9ddf29341e88a6a9cd329340da8b889c2f385c734816b1e553b660b6816f1c2115fe5c68b930afe2e2a76bc3e919cf339c765c7352ce1339e6e995b0994b0ce423a420ba4fe3294673820a9d932ca45928b1116621d1439e4ec584862a3a236c6250c461ac42368eb29d7f05bc7184eb5a046390c0b48fa69d671bf4a3c96249d633d9c81681911f4d0ad615a82789d5312b4abb4ea194ca197c5314e9b87920f5c5c947fb812a025c3fd4e539ca63a42629c36118a5395674a81da86eb3c4c6d48a470e120dd2523ca490cbe291a5e5c52d1795314eb3683e8988738fc0b48fa280fb0d6c19a847500f93106145829d0d7514a66208c53188214a46214e3b9caa38ea74ac6a30d660ab25a6c7fb013502ae791815f1f89000e7488e67000605b45a687091e69000e11180030e1202aa748d04721ee05b479f4e8f8d4e4d723ecc6a10fb13a2e7478e8b1df92c063a1891b16013a3eaf1816f02da384a745cec91c85391e8138f0102e2391a6d4d0471fc6057c79f4469a5fe11a26cacd951b513a26246846e9d0f0a349a64e8182ca38fa6c0c1471b0139f63e3879d0352102c06082612555399e1118de9067501e602b8df7199635746ad80791949375614884ed1ba911a63ce95fb273611a43294e5f8dba13da72acd7506fd394e3848f129c9b066c1bf4e498b0e2bba707c3fb24cd361e6c38ac89b9f575c1094ccf96b214b45b146358c6a3dba21bc52b16b50a8e151843698472c7c2958b2697bb1b0435f8c288c932e34282c65f171502ae70790d921de41ec86090ed21c23c8c76282b9027211ec3248505005a033405545f798462ff45ee85f718150cee7078dcf207e333c80790371d5239246ee8ff5005a04e423d864901550cd619a833b1e460ce482d4e49a07a3aa42829036866b0cec19b83351e0d390630790f48147028c82f4e3d8d8252f471ac7492e8d0cee82b8f1906764302707c041007e00ec7584e05805a00c40158e0e81ab035471a4da99b523b5c0998ef28b2738142c98c269c7706741bf40d581ae035271ac0d501b6034c71f4e0d94520bdc5124e0b9c1605ec0c08f969c173d5c0c38fe49aeb063c6778d751c0f1c244924d2d8a3612346c84aa5af4e5e745614aa18a5614b45df4a9f954a2a843338a9e86eb0dd48658f8906da42021bac3751eee0da47b5437586d60dd483947dd86d60dd483a441986d60dd47f6407da0623aa47b1900f1f46407c81f8fe9206e3fd403e80ef066a18ac20c87dc833734b40cd4aa58cda2a924fcc0fb13f13816336953e9aeb35d47504a798f3a57ec53c4843944a28c45358843145137ce06e807f1afa5062492c92502f606047c94de9a00e1c248234dc1807a) (ReplayFast.packedGroup 6 0x88e16991ae841b08f498541f382c6057c79541e99fc6058473b41a782c239c20c1d4e7034d016e02f805b0b7505760a595f508924c7c01189e90692041a05cc2992b9901e637f877c80270ad413c8013214d00267f0817b1f29000e03c814b0afe002437e807902960e3c2778c5f0306000c085810519121d5400d80f501e645d469680bd24260fac3194089916222aa03cc18300121bf4001879d071e317c03c84970a8e368c6bf87d3124a19442da87810f92051c0f484dd09c65904044851302ba103405c84cb199905769cd83150f3a484c05e9119043200746b98b7303e6088c7058d2f1af208340ae8b668447210c53141e980f2125c2da81470006317c00486fd071e1f4c3e48781030624942a3879d011207a420680b905ba132ca1d878683d358ec37e87c90f3a484c05e8c79003e006c042896b0abe0b046e9861a8113002437e838f00f21f4c3e484970006317c3c085471afe368c3ce976f118a0224214838f0f0d0226462879d0852484c111861a80f3060c9ac8c5f071e060c00486fd0006368c6bf87d30ca21e043e481e909de01c404485e1095a4a4c28c833b05be57ec53c93e507d601e219dc0090dfa000c0c1838f1b46317c3e987810f9207a42778071081a022632886fd24260cec25692930a3202f400f801d01110cee37e879d0bb211b4a7691190c6a044c36f41e980121bf41c7800318be194418a81831b461e7432d81e906ea0cea0f4d63b088207a43f389308cb7060c00486fd0f3a484c32d833b18f24a4a32dd21300121bf41c787d30f921e043288d7f1b46000c32d939b25fe57ec11194671b9d196e001800906ea317c1c7818319ae18d637e879d1a5a446405e86a7003e5da4a3e8eb288534c94a24422387da0ed4214404b8446012c704816f1e1d088e7ff8e3702e23bc20c1c2230012000c6da837501ca060a1bacdb50dfa147c94984b90139088e00486fd071e088c0a584ef06ea15fe24b85b489df16d4bb484e9896e12b42ec4375844600240a580030f3a042c082955d0eaa03d407981a922ea02ec1ba830d092755140ed44298f3a0d84a51842884470e3c0048003044636821c7c7cb0b650cee279945b095a124c4b584210a31088e2048786842b06a402180b709961ce47da86ba830745a400d865a81ab2c445908b09011a2cba004c0092aba317c004814b0006322462f800902960354082801b12fa02fa06ac651124a317c004814b00ea4bfc4f385b30f125a9406a40058266001206ac7cb0f3a46540d486211006060a025c16b02da3942004c5b30f961e044d9800900963602004c9b3000616cc3e588c30c6a1f1c62f879d001213bc8b4804d0e664982004c5b300061f2c31a87c718be28fc00480c324261e1a004c0030b661e243c687cb118618d43e389b3147e317c32883152d4a085462f96a50ca20c5406a8d950b661dc43ce804d0bba12c42ad861b2ab20fac1f6939b24260edc198821910c213a41118dc11c0a0e3c81a833b234200221c7ce0d0afd00261118d95254e4a2c6e6838f06da002251fc3110f0d13a6a3684e893f351b416749b3800616cc3c48c5f0ca20c54b528444884b109481d497d9afa06a231ac00318be194418a85b30f961e343e486af0dfe25f46f981ad26b206b40cd88612cce0fac3f38e0d0c6925f62d987c90f96000c35796670f0d230e461800318be194418a85b30f961e24b52809f1a9a0fac909840901864d6471d48c3800616cc3e587c90d5e317c04f966707d63532430ca45149628fc521889f14811e1e1f5861a8d8f0c94906465b9ab206a2319ceb50c6639940b08fc88c67058c75f45f79c2e391a2bfcf0312fa058470444698cb653e40e59174856f0adc75e436f82be05ac71642cf8d461ac427842c18d461ac427c407980f20d7a03ed4df06de34ea03cccb506b5014eb8986c680270b0483740038b6601e43c380970f3a1f2c328800313ce004c0ed87330d6201343fd400380f21e1c49286510f961e043c6878900a6000c37e84ad19e20fbcbb485b5028e1bf43ce84ad283a0dfc36e809509961aec145825d00fa27cc1678513273611a2265c7350e6627e2234c4e5095a0dfca2491f90492230c5ee8ec908d22e4cb0783c91f9111a64d983d709962e32167c4e5095a0dfc29181a9118a51248fc8d0b0492459423a86c1136639a203ec6fd0f3a12b4a0e809525265894a778dd10ff634f46ed40038afe1f1c03c8df300061e1c04b96a50ca21f2c3c687890dba014c2fb926f051646ec167846908163a249ac835b0f3a2d3ca3584ed1d2201f44398c231a1639041eb91648bef01e46f98787012e5a943e587810f12014c5a78d81035208545308a5d14d6296444f8a5a8aff01e46f980030f0e19443e5878d0f12014c3e4924d0d5a1bfc8dd885503a2018c32891bb012e06b49ed8e892d4a16642fb804d0afe152439b835f26b2066c5318a3114d6296c777874510c117de3fd85d11ca6399c21785f70c664592685d0231dfa2f2e0b38fa6969f31dc5a7400380f21e1c04b96a5124a19443c0878d0f120254029879d0dae110c21e84eb09b24c0c14a81e7283a009c37f87c700c652bc0014afdae6e2fba3c3c7870b65249602f805b0b691e1e62f8d6f0f1201e4a9b809b003e020c3c386f72736147caac47878f1201e462f809b003e57d436b801b2a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d2441889cd047647143db8cb509f20a64ba1851114f12d2602e804922a20c4a165c2cb05aa1aea552c67f2c464f0254fc2d1062529ee032849729f636840328497289e53ec25687cf14f60c3453fd21307d5221e360888713590a260328497289e53ec2c581470b1a29fc3cd8a9f0e7251d414489a694f30c34166915085131e6c256858d14f21b64b55830d051235ec0d64a9f8ea216f253cca79061a0f8453d840e94ff019424b94fb1b42019424b94fb289e12b42c68a79061a1f3c53dc79d0f8e226a53cc2d322a129de0cb8ea694e724042ee4a7186560c9c1f24a519f9e39ac0b28f2c949f1594bcf8d56833b11f43f5418f831e067466981871bc928fe5008d4703163322500c17d030233824c8c7b70bc102a607780a88e9b12b4b12468594a21794527406580ca1edc26cc5dd295a178222bcc1d01e31d345f5406588ae03c43e981df00ca136402b842f0c46188433e86ab0d621a144c897690b7a01bc0a5814d1ae5264631186210cfa5de4aa246858d561ac49ee86852ed216f40a380088d0b188c310867d2ef2111226cc6230c4219f454f8dfc88af264422b849b01e20d4cb0b806f0d0a1bdc3ce81db28462f2c3e987b508464984ae7846d22de1364321499181e21f4222bc0f114021f443ce84568b4f169c53d899114fd280624b80f10b7a508cbbc814b15e212b407887d10fa61e7437e86d908da108a4c2ce8d2bc121869ab886092cf08d48f147f7826e1fda454c6c5115102a609880a88e631b04b8b470781ae361233dc4af2d8508cebb88c8683db19ec0f640638466018a25ac4b51309124e3749600885307bcac743e78bd2259a185c0db06150c263cf8b48858334041848d6282bb0fec1f340f18f1a10a40788d5303b616c4632954481e30b0429e80650b5e10a42d88c651abe151c035805901c203c43e7879d0ae62f2c27e955d29ca34646a08d610e0e337a078c79b03b61ed40ae86270c4228040ef916d01e22a941b98a252f32058465d42c188522f2c2d88c650b5e019416080e510a6512c66b96412762557408287310f9e03d4004849322e50b0621485b118ca16bc16049f9830222760c58e9c885310a42d88a3e8d6b383c5b743f794f62644628425994e229dc2f38a728413096410483f71729085610a90a8885316c463285af0846357c5e588532c82039403284290e6a1acc35586b506c20a7c8b7918d1b6a006c174812306e6383478946b58852108c03286b507da0a7c6d68d6119fe32946bb46b588521aac2d88c650b5e108ca2593b11abe2f2c429964109aa019452585230b1a0dcc249cea11bf910a62d784231abe139ca2584d501ca10a43e7879d0dfa11b2214c5af0846512c2e680651796292c3e58429118a0d9452f8a610bce29b2236d26114f110a63cd85b12e210f9e62683ac842b3ae4800406580ca0534bd7878d00c9078e6da82911af5050e6108bdb0bfa3022032c1430fa616c43c481e32aba041400d80f50f9e1e7467981a9092601942cb41e383c6050c6d1844483c7050c3e986b5092e512c6af84d5028616c410a879d255a1bf467884290086144c03f8d93034a11b42cb83e70e6e078c50944298dfa06a42c68522842b1f3c0a1c6b50286335caae80dd0351050e0a187b10f6a1e6c35a889d19e634b4a9b8df313f212b4b1292ad0dfa10a42c68589042934b60a181a9023e28fe6328444913b050c3e8878908891ade06b80d92165050e35a8853092e357c26a944b130a1ec43da879b0d6e011408f858b0b1a04842de87cb147e06b403f8143004e22746bd4a3f808a069451f85230d561ce235bc6b501ca335c35b81a899af052c9ee83e319111ade24b944b0a2a010c6af84d50f3611b46da46b58846052c6328cd70d6e551435a4d0b8f36076a66bc79b0d6e108c0a58c6509251ade21186b71ade0384aae81a8947f0ed451f96108d6f108c6858cd70d6b052c9ee810501ea1ada352c7ab0e8e5b12160c78102964f740828357004616a416081db0d4a1ad427c4d0b8f36076c66bd46d058132d648f94ef0aae165a632c78906a52f7660e959f18c92f2e3d887810fa52bee6a78afa96e735c4bc285e72ee92beeb7f8be495430dac1b48f6c8d6f0d5c0ed88b10d4a1adcbc84a79885245a2398c7310e6a076a525d41918f254dc6da84ad2c4513b6217805705c60b742764a45a396474c1a14a438c4a188c35886ab2c1529066fc88c31bf651ca421c8431fb10c260af8d42860f0c241838074947f1c0484a8d9703960ba24f3d0f51fc2058c82249b39366279c77e81631dd1279e4d9816d179526ce793902302be3f224b5cf151e821c2479b4931a13a43e438490ec918b3f8479e815f2089230e73a8fe102c2411244acdc302c6350a430c93704360c9c1ae432faa0a0cbc0e682a890873edc3848fe290072adc55e8ac1258a2afa13ccaa104f11e1e81d8f3502d639c20f6c1ed08851b7e5608b8922362d8a32dc6bf0d8a2b0a004c65b001206040c38f528cb73e9c7b38193208918d67128e1b032639122ecc4f90d72073c4fd45bb87d60fa414f836086df16ec773836f1f4516ee2dd836f02c238422ddce811df115fe6978f5a89df0f341e88aca89972a141b1446d812a132c21444418392084a214c6dd05221aea1c7c4ad21c90dce1b9979a86771b7415642b5912a377213ccafb178d) (ReplayFast.packedGroup 6 0x111e224844700e6324a664c135199114860728521127933260a08f5c997b04f40988f78976332f47694521a64a50ea219cfa720823d9c5d89039206603bc2198521007133167d481911ed132f676786111d5532ee85d90b70c1a401a65ace751ce618347214bbd865e1ce258cc6d92cf92ab65568ab507a62c625a8c4b1096e14f258dcbbd16360f445a84ca58efe1ce234dc06d0d3531c663887bc990f04cc7b244e1a2d2138400e916c89231244245842c99031aec930826c98c718447ee4431982e2fac2188bc698a3128cadd4c4d8e9618743cc894d123a0c7c5b14bcb8bda5e0a53fca7f165a47bc4a8959c97633d9c81c857b20812d2637296d69607446c5af4a9394f22f9c2d28c0295074fa41e68aaa94ff2c949628b1c8cdf19bc3e84a7dae0e184a53dcc032e5e2f9a53cc5a10b362fca53acc1f07ae2c9a426c39710991e963d28acb07a62cc2277c4ef15620f645c94a2f94ea28bc306860f220d29d682090450c1640ea538cadd07a22bda524c5f10bda2f5a51dc25d004d28be8858611221907960f2973894334f04972480b983e0f645604787a1e2408c30690f48e7714a461a46eb9ac6058465e465b971e056460741658cb63bfc72281651f51196e32d8eeb02c2385232dc16b02be38ca327c6d52b2914a6b988bf089ef3ac427b818502f63f4227bcf5302fe3e2a069c4f7200e034c72144f781ae034472b437396b60e1458f425986e61ac412c865b23fd11ae358890084b311ac1b9862300ca1f2c0e08c2d0eca1bac27b825918c6320462b8a9a84b30704a9082591acd13de235865b0f9613dc23583730f96077c032859907be193c18685288cb71edc235458d80ae00c40078d19007a04cc077969088d7019460d846b0b1a11ac1b986ab00ca17743e783110cb511ae1b986b1120201942358c1a8cb754846b042598bea09622e9d2371015162602180490a35135e2a69242898b3b540be8fe086e70dcc26b8751098a58ac1da8786898b0dcc26b83df00ca196c2c4837309ae0f843d081db098a1edc0d68db50845135e1b984d70b1b174c3e744d786e61e842c4858d0532076c26b458d86e616243e7921306191316202830c86e70dcc3e583730f3a16240ed83eb05324b7426b446b80ca28ba1b9c73b0f6e1d442c485b10b5e0dcc27b962b2ee231ec1838a7086e7131439d87b70f121d442d7806506e613dc2aa962b0b9a47fcabc977118f61ab40e5846b081e195c841858d21f633f488248db87ea2da239dc06517e20f140328c370e8e13145c796dd16d116262c480651835162639d87cb14761cec03285d30b122fc22e9c5551796339a2c4ca3b0e76019453a8a49179601941e28599186e303c50c910f0ba633c437e88db179a374c30984ad0b12530253ad2ad14ea286661b8c0f14322f7a53acc0f0bca2f7a32dc3c50cb5286694091ab143129ce53985e90be6313a539ca930bca29f2524ca670bd2303a51dc73b0f9628ea517ca2f17e128ee0328bf1145e08cc1f44a2f80ca0f145d58b8f186e303c3a3854d2eee57145ef878916d24e849d8831f127e4db46164903a22a240c5b14a19878a4e824d4c0ff1dfd247e3d58cc50f5121361ca8074906b0fd45ad473b80ca16643e787b71a1620d41d283df0a522fc460d89a92a421cea294d19b0a5230e241ac7cf0f6e466c27bc06509ee30e23c3d7711761196e5f88c0f1836299c1778b2c8a532fc46078c1b165a2da465b87c517be0ffc8e08af28a234c6446c44f797e22e3c6078c1b16d20fd416644f18cea1b5a262c0651871130e369949287071d1c2a693b510990dce5c783f915e50bbe07f8b02859b153466a4289a256274a12cc5e7152508ee53a852714f9039e2f3861280cb019411d80e70fa6077c27c40e785121f2c11d82890f6e358411d80e700ca16bc14482cd0c42188c923977f0f6e02e417785cd03be0c3468882d31bce02ec12c42ef80ae10bc3108de70a52542cbd342cd80ae10bc35886a30f6e13c2144c23b0c42019431185af248e039c02b842f2efe0a2405c85e11bfa379c65d977d14310a2602b842f0d621a8c53984f084b3015c65d8df91b92131412c40e78476019414480e703be1f2c27c40e780ca039c24b823b0e665d945418057085e5dfc39a86a30fa616c426c8835053232241b083ec8513019424b94fb0476039c2928057085e5dfc35586b10d661cd431086a30c460bc40e086e50f9e077c55297ad061a196c6db87b70e2220d44858cd729c636d488a836100360bbc1f283ef0c9e472c8fe925b0ed20dcc524423b84760e0c3cd806505121bf40ed87b70f6a5d0c21142898fa201941c1879b09ee076c16684f70511110e12884c284770e0c03284f7047613e414c83e305274f74211423b87061e6c0ed84f700ca08ec14480b904f21e1a144c5b10b5e0e0c11d80650db2319428882990526110c1444511847601941c185b118ca1e6c2d786d90a22471493781db0845144614494e32e86007c48f95ca89ef1edc1c143db87b63082144c28909ed0ea651d83a9145d09660c68258818312cc060446b8cae11aa1c1d2dd0f9e1e740ed85dd00ca108c14c8a7f070513e633f9423245216f2166c0b908450a2625796208477019424b944f29f612b453d879b0db208ec28a889b059908ee032849729f6513c256828914f61b64552879b01ce)) (q (ReplayFast.packedGroup 6 0x2d8460889691819328e6518bcc98a32be45798ae915d631445714ab7959a2af46518ab69107199c4414dc98c3e1bbc4524dc3880a44c2491c923129937065928b61070a30426d4c6c10ede0f5661983d5166518de5b7876f166618dc6154da396da18dc6144d9581fe135a6c2cb8f170e31445bf459d861a0f945c88ab115ba2c445c7859d07a603fc17b909927ba3c3a5e7cb61179e2fa26c0d2d716b92a362518a8d079a171a6bfcae705122c826bec3cd157d356655f83cd2cfe2d8267cc2f715d132e67248af499571b1417b824b05012f3e0468c1092cf32ac5e74705879a1c123fec7fd014d241630e89048b8f1c542e3483192ce090cafd4655a78220c2019c51b006606a222ec6f908ba19dc32a4cabae522f02648c3f516d52f760a294768fb723d437186672c86192c0fd844b0fb526b618d89ad26c92c063b3876b18652b6e1fa8b608b8f1c8438d8723070e171a4b5c31b12d52b3e87390e30aee3e02543c31b1601236e9b78b1091a7236c46949bb91d62dba4d6c939242224fc3c98553296d0a261e4828892d703fcb684603a2ce080205cc0b90c0624763e58456917b1a3c969439186320e42441d6df117a22a2301cc1b183e220c05c84090c0629d4993880a8c07220c36080b9255a262c3014883817226b460f8b8919e62bb45b188eb246e25149468bea906f22f438546ed8dba0a8c27a460397f630243768bda88770fe465540b9817230821eac61f110502e660d80b907aa180c21d83df2b862a1c41b8d3517f6570c192876707820ef4a3386af2e8a0fbc8e5894f1096302497c868d148a197432b8aed15822d8c439d645183120de05c95db0c0510ee1ef843a8dbf25344a5937f1375180e5fd8c1b0c062c9c3728c090bf2154c5f58b630e9e31b2301cc1b01721d9c1ea86030dbe10140d746df81720f543728d35106e0fbc8e5894f11d259ac56786df0e2258eca0885250e6e16243db8ada906f06bc05c46df9a6a25aa301c7670f2a0f8412f8adf226a4f541e083ef0e6e472ca08894b0a7a2fac2a58b270c0609e407f8cf887ab2fec60d80b91ab202e43b383d51ab2307c37286c117d61d1c98783ef035d0f563728c09183e49748dc41af835e2ce205ccb891842324405c8c20809f1d2c02740b997f62f7405c87cf0ea20f542eb88730dbe175c3cd81df22fe51c46728bdb2d3a1e645f58b271832152c18d874f12390f561ea8ac1079a1b7a1eac0b90f9e0f6c36d81df04b6493c1ea460396c620dc59343d5a23e1d9c8e48cb9129e1bec60d8603178e2f6c36183d49973306c5e38bdb183209e4bb640b988ae2fec3e780b915da1d9c5438ad90bae47244a588790ea221cc626c8eb16c502e6576840f15b202e4626830d1a6a42945f590a90aea15dc8518f712ace539c85085671e2131363b38ad9150e32e48e4894f11ea2fac5b1854b189a305c9b793fd0cba251c60c4cb98ece32e4593491982b2246434b96d6870f1e641c34d7581fa0d824f6d7890d0227b424c851a9ae701342e74d718ea652726afc3e90c35356e6ad816302ce3c026adceed02da3eaa0f9cfcd03e6409a05cc0b90b65356653a95db1015354681d81a71fb102263d0808898d331a46b04d359ae2306a648cc1b0dca30245fd8c4717110a261fc828912411a962a580ff0d49322621187b70c352b7e1f093da8dbf1b7c60d4a878dca4eea4d6cc1f07a22e224b5cbdb24322f1a439c3c5079a5d6c5604333a46e25144d640b98172000c60d40b990e60ccc4b58c5f0ca21e6c18a831303be44fc12d955d017251c41278165118a51ac16a82d7035902e62ed8423017226ca4b5c8730666317c2ee925d1186279c462829902963222492cc91218d21ce199892518be1944189913f028e1e7c3c08d5086672b7c3c483330c42188c60d925d10e637fa199c7cf0f361e043c4878d15be076c6ad8d590f9e1edc30d84e509d64b1c6af873706be306c92e8a87164e34d4199896a9abf4b1c3cd8739062e2a1e5fd8c211812306c92e8beb182e152c3b386e5150d356e2ed8d59a4ba231256fcc5f0f9e19443a8879f1aae076c56f84231a9a174256fc7510f661edc2eb8ade9aaf1ccc7654adf8f121e343cf81db0c36027c04d8d4d2b9e007c00e85d510aa57d439b835f285d180e5fd8c210c062f6a2a8c5510f6e2a5e56f8a96995758e48958caa98e759dc30d4adf95be39140b68e14923b187c48e96070eca31ca002c0cd00093546a3b81270c4e1ac400d89f29a9f09e460d4d4d8f3e1a9c35684b12b9d334e7ce81931ebd15962b28cd3205d351e66f8f9f033e3d0a589cb1302b62cf20eacea5032e3e72064c0c903a934f613c93e08673404c77e83391fd534ee2c98c252e6630d2697ce95044a0a9a537cc0114de30da696cb830b362e12685cbd118264b146024d0197ea166c60241f1847a07c2662cb370a5633125a0c07128352cee1218790966f2fc42cd8c0094df2f3459692b7181d169653785a50b362d02537cb370b422cea11dca6f047533f6394879099cf26e42cd89c0998b2f542cd8bd68acb334c6624209841215945364ce19aa651aa0bfcce102fe3b32670cfd303123a7a669ccd31bb23d540c68f4c99bf064c0cc8f6099af1e0c0a2956099a705fc0bd8f8c9493292460385eb17c9271e1b589c6992709746c98b0503c2073a224c4912899) (q (ReplayFast.packedGroup 6 0x2e40e0840b06f62bf439d87430cce4734497892911ea22d43438ae72dbe2d721bdc03507de0ffc95681df0db61d0c3b081c101720eac221837b00062e3c1c38c0e88872d845a9838787920e1a1bdc7430b421d841cd8319070a1de46d58da721aa24a449385e3123621942be837a87575dac37e879d096e1aec130825d13e50a0e05c8b6b0632133c56483d305062e4412684430b0a0eaa141c0b916d60c643b78409131649346088c2f0f2e187c1418bf2899f2dac3ce86db03be4ab45c883c9088623ac57a840b2c46096ca38924d096e12e4a1b8c1122ce178c0ac820109871edc7f0444390f622dc3438bf2883b1f6c49743ff8fa6070601a87cb255a5a3c0e08b3116222cb45848ad506670f4419988ea838300d437e87c907de4ab43e5968f017207046028b8512b62ba20e0c1c1171e30dc4ad8af283833a6c0e0831b07fe0eac490868f15ee2b9c2cd86a487ff21ec91b88b7128a1a1c71a8bf483833a6c5c98b831a5a07021c3c553063605641c3438198061d0c5498d9517cd0df69f48a8316210de64d7894c86875dd4607427b916e1a1a01ac0350fa1070636086a4835f1ba4221411196062e1201ac035038230041a18bf90172179c3728b2317ce37543a78c6d16bd00d601a80b903820d0c0d787cf0db212b40888d1f06f2303c5968b8f155a09ea1bcc5ed0dca56741bc8b25188e2c421bcc94d116e252c9f48687170620f45f441118bda1d9c0888c0f165a154c98c88b30d0e2fc2088c5ed2b3a253c4a888410fc604445558b2515aa2d241be8cab02c60de21bec16106f31854129c59b16410446ace894d116e253c47488410db21d443438abb07a6043e5738abb083a019c45495b717d900d605c81c1068606bc3e784ad2c4617b43b38771006a18dc33c8b25165a1d9c2f68553263222cc25696230dca311c58886870c6d00d6256962303be1e6c36e85ed04be461c8c286e1006a31c44a7894d12a2212c47a88b710ce1f8c0878bf10d0e2cb2087c5ed0ece043c5928ad516562c2459092f9040a0ffc4a38d3919d5043e2f687670d0e2fa44dc8ae716ba2fbc97c8319040a0ffc4a3837d06f204440878381094e37b4129857b0c250d0e0d7966b0f9d0d0674d8b1107a22cc213dc31b123106be0e080b9035e09ec5fc8bc31802179c13e920716bd09f64a7894b0b8a254213dc1af038202e453f827b04fa4fa41a08b8f181e2b1c3168bcc86831b946c28c471ab109f6137827d171e303c1e488d284fb17b43b386e52b3a36144a789510512311c47487e3138a27245e2948f2d1214b411786130c2e167c2d181bb10ad09ee0e080b9068206bc53f87510e1e09f46078ac7179a0f4c96286d1011e128c46888a71082133c217834315e647042b582f122aa09ec0eb968318490d0e1e987950de6092cab491270986309213ec0b90dca56744a7894b108223a48f688030d8a0f4c3df83432d1219745e292f90d3a09f494d81d1238a2f223dfc2f123822ada387c75107c2176cbad462d863623b21a0c1af017207041a08bf9180a2f0c60085e71292496490d4341835e02e40e085ed14fe29bcace894b23da1f840db8d0a835f070405c83410f9e06bc3168c0116462af45c293e9160518b61f285ed0e1e1c04b1a933115e2042c54b41af8ea21e7c0d79411080a1524399963d0c5a2c8c5968b1d19d22c82316c62d157a2f0c600891715d118b63ca87670bda18b45f88b6901fe1a1c3a783191a0658c2316c6e52b3a253c4a688e9116e1a1c5e08ae72d322aea1a0c4b7038202e43e787512c460d043878b8516462f0c6008ae917ce0f2437283f904a218b407f874f0f7e1c7442c88b3121625942b68cc1291d1c3e3b385ed0c6e19e45968ce9163919e62f6876701fe1a1c3a788b319da44545c789d315e518de6bf8b828683097ca0883e10e6e0f020e0c0b9180e0d040e08acd182a154c2f18c39153a2f4c2568b3307a61f3c36c86371a3e0f945ca81591f9518de599830d2f0a2fdc2cd80ff21724f7478a45758ea619e421f43d58aea16047c14341966602e460381c107aa2fdc34388b3229e22e44208acd07a630e431b83e5172a44d4a468bd307de0d048988af88c6f30e45668dc32cd62be41a08bd287ab2b345998c3f13ee44b20e0c3d516022e54599831b07921e64603879b038202e461c89bb182a154c2f18159119a20f4a8a83ef121a234446788d5114e48dc1d896bd0d1e1a5c34e8af9017651c49ce8bd305e214b4263870f085e197436b863693772c041ea8b9516660f2460380b9096e2fdcb11868715f222cc8a789ba870f0e1ca8a44ab82be3a0a20dc41b0955079e12e81e727192c0659980b9187e301c9b289f7960224fa1eac0b90f42097c1ea83e10db62ccc4fb8c0716de1dbc18c8c5d182a1e5c2a983c128ce0cb450f8c330c3e2fdc3a78cdc960322dc3438bf687ab326c05c8da904be1e8461f8b33180e30543a485530bc6498c5e986dd230a30e458086c107aa2dba6d4c25f0f425044b668c3f180e30e42a48b6f0dba46146d44dd58aa615345f34dd396422fcc1c28b5c9ba3427480481631f71314617b8ae6956f2adc6284dcfa00e3edc0b08e56956f1bcc55b4dcda026584c78e437b9b820dec5b04ca3ab82058c0b78e26956f328cbba82f7156d328e6008ca3181d30360d59157191125a66e08b25181e) (ReplayFast.packedGroup 6 0x1cec5c48b8317222e1cb458b808733097c36d87d91d1e1aea1c4d0f30af63e1a1c3d4e11d6d031e07180c728d50e060d68df318190de60358398850709ec2928a2f0f6e4094305902084f740ec3db901e84a71a7c80541a78bc614b4503410f8ed61d62076d31912f500d605c80ed021e094c60187cb021e300401a8bd70a56069c5fc85e50dce12946038be72b8a23448f788ad0f82142c1f780a10359094e05c8771006a043c5eb81a717f2129459185e50701069e08780ed0172094c60187cb021e2c8c5f380ff017200d40768a49034e175c20e8f3c834f02e40878c01180e00d45248b2317ce03fc5eb852b0dce094c076853d034e1edc0878b2317ce03fc05c80ed18061d443cd827b07920f4c5c28abd15be097c1f793d527c6058c773427b9b7258f479141a79e6a0424085903b1fb2006c034809b034d094e3b8810f01da00d45918bd71386300429585b315262f9c1298cf721d2301c1e48b7b1709094e5a0853d0216175c43b410f8172094c076810f050609ec59293af242223643e58b2f06f22cb206ac40901a90de62f5837885131f2c06a4283821e03b43e5827b0172094c2f58a7905120a0c9d78cb724222fc446c83798a565832141c5eb181e2fa4295828285132fcc65b8c1084f7043c05c825301da00d43e585eb0b6629e413d853d1a7a442213dca790bd6175c886410f821e2ccc12980b916422cb412ac52b19d5043e12980b9021e095413d868711664454bd28a1b243a32445c8427b97e636045c14255821e02e4129825504f6166c3438cb711661e3c60a427b97ee2fa45c186f1188d095605c82530bd6095434388b3222a476c141852b1871095612a80b904a62fdc5f891db12a21f8ca00425581da1d4408780b904a617ac01a81790b36339c6968bf7136a0c6c1e487671afe0a2413d96a107ca2cdc66291db22fe253c4a58bef115a23a443c825516b909ee5e0838717e1043e05c82530bd603b408787710b4216cc13d8df51be20de49d78cb723de4dd45fb43798b421d8460a8be923b6152c1bc427b8b421dc413d85d7083a44e443b97a5073615246e98b5d0f2a476c6d3892284f716843b897a523b61dd44a6827b1781043e05c8253021e4ebc46791ef116e254434391db17ed043e12980b9021e30f41c48bf2821f02e412980ed006a043c2288c1517d21d3c07f8ced181d1146b35845087130e248ed44518bd634f422885eb05062f0412b8aba88a32b7c1f7828317ee2bfc5f8410f8ea2166c5fb8be90de2166c59b8cc52b3a253c453884111d211445e086d90962175cb5093d9078a569c889810e88a3128491186c32d12133455d82f101161b6c1f09346883b04242ae913884a702e401a825317b2178c2a98797083a2f842d08b1f0e862f5434380ff1166135c34c892b16b5094e01a841d04a6262c227cb8117c22f540468b5a883b094c3e580ec84a700d405c8b1f17ca2f543a780ff19da2f7a076c0ed164603b41298b3087ff14ac465425381720ffc2f580ed083a2cac3b58451089e2c941298d26889f03b43e780350172262c1f48b1107a2439c74489db08e211bc88890f30922110e87686112049107605c83ff01da1f3c20e8b25275e23448f788ad1286129437b85eb26562ca42218b2f222e2c82221c675165a4e6c373852b11c910764c5924d16222c241f7923b16410ffe01a80ed163d0e46659928081db00d41c88bd701720ffc0768bf90bca12941c043ff8722301401a80b9138226f45eb877101da2fe460085e507ae1d2437386c10a5656044d188871c7a24ec243822f037606e49dc40ed872230143e7898b19e62e145748c010d8203b45af42838b360a0a1c8c3ff01720e443e7841d07d23a6c61b80b90bd6000c68090f2883b262c60993af11a2233c90888ad11b2107461d88cb0a5630da20ec98b182612942a987970bd630dc373852b0a0e184c225928f0af24e046d143ff81724d9449f88b70d0e2fc41ff83e9072200d405c9365128223a41eb85eb0f9e1b9c2958731110e1f4c178865d07ae1e7487a89311b8a14f45a084e525da2a5a1ffc39101721f3c9b2893f116e1a1c49c9211275e262c5f44391806a2f8c01a80b926ca24fc45b868717a90e269c5868684af149c451922284ab1bc41c483f5285a1a241d6869d04ae095438881550a0e142c22780cd0ff90e261fc85d32e050e1eace89510fc6253c47488ad114e1bc42f684c9291e20e419e9299243244849118481008208bc06685a310ad0dee17b8886850729f434341c1af6e1e4201ac0350506070495680d4850700d40e0828316be300c3b183850e860dec574840b249a2ffc600841d0eed0dee3a18b5f070a0dec5c28409249a2ffcaec8c0086f70e141e488eb07e20e2443d839117fd0a0e01a81c107fe0e6c05c86fd05061d842d0874306f615ac92683871b860f949f484cf08860e1486390c30bc6000c60744cfab7258d489a848b245653fa1c3c03507fe15ac926837b0172070414185a10ec20e6c2ce84cf070e1e5c2a985e30af9133e1bd803503820ffc14180b91316133a2cec30d16d22b5c557800307a6161617b96288afb1d0c18c83850ef236c4a01456b86f600d40e083ff050602e4204840b099f16849f483e5073616cc6df8dbb2186374c4b5859c86f700d40e083ff05060dec678438792d22baa1bdc035255a)))) (q (q (ReplayFast.packedGroup 6 0x108c07289b3014600d409d8043020236d403f953705220a9414f84d5019e1f3c0ef81e30b1e380c39b8a1328c6073a09dc02d0066108c07289b30146033c3e787d10ea21ed404d8f13038223140d6813b0e020ad435884d52b9d0ad6b118d1f07c904ee20793d9027507063e887cf0ea20394a258455038100b601980a3005a26cc3e787d1029f1e6c0a7402d805a028c01a87cf0f361ec43e88259013608762288c8881370a644278b3b291100b6019802d013618ca0fad02d02c239b204dc3370136028c06787cf029f1d44228409b805a00cc211402d814600cc01689b30f9e042408580230042006c038806f00d2026c8b488192eb607d419a402d814600d4016813984b21f42016c0a3019e1f3c3e8875108a2028c3e88033005a1e2c2228a2f183500b605180330f9e1f443b887510f2228bc6e681391e26109406d803502f200b40218db501ba01fc13793d9053e08740d28591142a16540a78737091e324a10ecf131b9a08b466c8c21164e2e2419c83f9091100b6116813901b600d42b98179005a2fac4e58b27043a03fc2418f38843b06f441192552e561fb2016c139056a404c77e903b200e4104755822d005a120c10e433781461f4219ad43f27cd0b5e0b48e44800b3da480490151ff2001475642cd8c16401210ec03b0cd1079e2bd8f9881570a2405541398fee1fe409c40c1a33e030427a806d253d078609f8cc8838f40842ce8fc681835a4c06084f4806700cc2ed4139827240420b5c50309fe3aea09cc139027a3bea0a1c16b204100ce05180330fa104eebc28b732e0104de5b18c2118124af45ed40938b6216bc03a407d8cea18ea030cafb028500ce26080a3006a15cc3b881e1095a04ec3db87b30f5e047430d84eb09ca12d42c49385242a0cd40f39467142e01f410d832d00c20fbc05b8095012606a428d8033061a598c0e3811f08b60ad42b78075043a04dc1cc8b0915562ccc5968ad50d8a1da417b8dc7148904de33c813683cf12b42729215006a4e142c484eb096a103c0d581ad021a048408f80b3016e36d4013825d03ce174c16b8b27149e2ccc5928b21059a2c4216bc40f149e0a2c31b862d066e0f2418c82d71e62179c5c342d7986630e46158af90cbe21aa145d0191f82057c79041e1814631ac01a80a302761e6c08e861b09d60ee42d887890f1a16bc5a781e108de519cb2c94af035206b414580450242162cbb386310e86009a0f0c035023a186c272833509d61ebc05181e128ce5964a5781a9035a0114090858b2ece0fbc50b8631004e02540e38699006a028c2b981790992183c492850683c300d408e8b4f0c36139419a84db09d61ebc3d9879b0146121c35285070d3e010c6da807f28c6364c3be82e30356048416b824703c2284c5de469f8ae605e40d481210b165d9c39c84c92a0a183c49243b9806a04ec08e861b0f5e1e6c051869f0e62519cb2c94af035206b40228121142e1cd48c983b9051651ac3818b470e87025469a81431ba11cc609d869f014611be59383db18422f6c6048b89028611ba352d4af2c211a7e01a811d0c36139419a87af0146554c33c848728ce5964a5781a9035a011409083ef142e464c1dc8ce10e062d1c04a86998a0e0e661e983988cf30a0c30894048c9f2c9c31bc3c9171118b658483c916a5121e24383c9171e14ac5c0413b81461f3a09bc6370c9e18b409b8ef502764082327c48308fa437231bc03f00763aba09bc13f026e3c92316c6692b7e43cc2818ec68ba74b9464b8e2a815702ac80f45c59bbe3d7206ac0d51db220922cec1611cc515f677081631de50cde0b683372bb909ee7ce86111f8d07de15e8eae838f07dc0e3864e81ab3c8c06a827a866b0a2419a457b82ce3bc22bcc5791886058c0b78e2c8af339847e2816104f5141e5998b1f164a2c245908b270ed25b02264cf9d1d4a406c3c2901c890f308c5964399955e2b3455f8ac10f8a2aea145d467061a46748dd828b018e201412183c10e060cb41cc446f894a25e2228c85f02164f74a87963c87332d1c32c438183be0e6219ac0ab04f505ae792816b1cc50c1612e8a1285130a240b1816d1dcd0a267d181671df103560b58e60814700d406a92ad225e028c144803501aa047489792ad07d20c120f9cd5b03e5028e01a80d5255a0cd43e5811d01460e6c2288dcc8147176c25687b7023a1f2c1cd86fd0f3a322427284eb0e760dd43a693851a6e164c0ef86ed0cfa356c0514335806a035495683e9023a0c162ee89b281ab0cd424387cb01aa0cd424387cb070233cc9268ad516122cbc596830516410e064168c1c866b0cd401a811d090e1f2c1cd83812336373420484519b82374c07f845102b23ba2228cb91070a2d4a19ac4870f5e1ecc3db8035023a1f2c1cd8cf30f3a32241c084c91be610243e3812108a2135c6e9837301fe141c73f8f290bb611bc28184e50b160cd2283ccf30f3a11ac89a8caf0a0e59d2228c79d27d211440ef9135195e141e283832e8ad734f46a74335866a541439c8c771ab9141e18680e303be573a1b9c37317c1135e7dd8f1702be402a267ce7f02be3a5a264c1a91be6186a08ec10b02124f7408e44918c1a182c80f4487806a4b742ee848722ae26cc21183e91be610240d64487835606a42048df307d218ca237cdc11ba603fc7718f2502b2566c5c844518792) (ReplayFast.packedGroup 6 0x3c97645d3801e53922dbc00f287916d600791948b3b003ca3a4597801e21a22c6c00f28e515f600794428af7003ca35456f801e50ea2a1c00f223114fe00791988a63003c8c34507801e1aea281c00f0e710ff61fe8b6e89eb28fc69144f38bfa150c94044d7979e2e1a25dc65d0cda044c5c5448d97c2220c57243398eaa0c9419c44818ed2315a237c6df22b911161f9923a879f0564546439da6de07bc3c5835a86bb007c01284bb13e5074e0e9868a85cf1354092c46f14990276a9b809d013e063c00d806902490b3e9fa92e6853b5574085810900d2006c2ae9411017e063a0e9c1d3152d093e5f980ff165d08fe0c58444847708bc42b422b896e597210bc3d1171d082e6288aba83cf33e455e41df99a606040c38f4a80bf159402f8d471bb23d320e9c18d0342135c7524195831a351a0bfc1d302fe06640c681a11d2505fe0e9817f1f52065475641d383a6077c53b8f9e83bf06040c58e9883a705fc8174185abb61b1a0a6ca21161a0fa209fc29d2b9904b62008ad6823301ac418400b8262002a075d6ed12dd017e0c08cde80bb17bc2db405b8bae2c6202bc6c30739002e0c2800a80a31a4c3484047826a046200bc3fb19c5003e02380171ac2014402f800f0b66508c9af857300ae01d424b800f0c46188400b935f00b637f4a8f84f280af015c00b805b1bfa120401886230c4e04b40a5814d028e33fc6d68d1901d608c4551836d042d016e0079794808f003c02e8049008e011439986210c465d9402d81d31416280c5028a090cc223246fb4017802e017e02f800f0c42188c69d8d6b1192115a00bc017001e1ccc2d98b4b091a55742cb4017802e2d3a02fc00f2a55005e007975c80230f3c173400f801e017c00780110a0e14fa007c00f002e052c008849704b216d200bcb4f18d2082c311800f04b2004424b86ab0716079c03f80168023003c00882590a7e003c00882590456017c0a5810b0b5e04fc02b842f0e6a1a8c313878d06ba425c035916d03be025c2f040118022017c0088057085e1ac435184f513225432008c22b027e003c39987350e5259c4008878d0a7e015c21787350d46189c9ee85dd0ca20d740ef916c80231cd43948733001e08acb38814b00ae10bc67a82cf002254dca8b81a88023003c11587350e521cccb388cf500ae10bc1678a432b0650640c780108457003c11f8057085e1ac435187290456554462984f50f6e355c2ef422b801e290c11d86ab0e661cd43949671169e08ac127878d06221f2c2dd423b801e08ec11fc259169d08ee105800f14865064311862528fa1ccc39a87292ce2140c62d822b145a000c5398c548457359caa58d04827f1e2400740118476379a007c00f0e66543402f87b70099003e298813f19fa00444c984d1047e557400740118e66554c11580b90b1e16449608011016e3442115c73304560044ac1807f0b1e3444960422baaa61aac35887330c4618942c8956d0a32074ca0c818f151104fe39a87290e6659c42b78aa70f1615ec298955f0ee21cccaa9813f101a02e209fc6b30e6a0f0439487332ce2015c018862114a635146908d3f1a4a3524028813f045618ac54c8a0d18fe17ecb37457baf5214c2007c00f00ae188c3128def1ac235046bb8dad1a3211fc114943901de05ec40a858d19b615ccab68de089a31394268456f8a625ea429fcc591ac114c639987350e5259c45a78cf518d1141e66881df1775140e6638ccb02be330a09fc13f1a7e058c6de405f8a62556a02cc05f00b2151a27fc2a3190113ce6458c1c89b722546b144d79cf605c4700405d80be017434144d582a605445c344cf94d2566c52d438786d228f211dc23b070d1326b9a8be0896b2d6c2958b6889231d54a3b44899c1a299a1b4c48906d60da470e8f4502c23d62244c48906da393c7f781611f6100666518018839f073c72d448f946229a41c28a3c89133d8470f81611e99121e806836d1fdd11be0ac8a5e88d715ac055445b82b22952228c59b16e911162678ea48887139429e43b99fba0cd619a904083cf139429f40b5816a079c0b1816d1dbd07860f08cbd190e40421ccc6230f3e12dc9e743879bc62a6a1acc35914a901960328002838f071c63e816f02c638ba1acc159152907e633291c703f10ce650783c2827304e41c341f783ee135a19bd15727ba323a19ac1611ce50cbe3cd81df056b038c15a42bb857605bc0b18e188577386c0b48f42857300c40179062856b031cae741fd8216042403481fc853f1f745508f7a843b03941ac420186d61dcc43a41cf8402073c71c420182c605bc71441f78afa05b4aee41cf82d23e6a09dcc891abd04e615c81f6814741e484882bb1d8501b6a028491088500d6307860b13ad00b601a802d233601b4016879f01461f3c3e887af043901b601680a300da54dc2eb87ce80db00b401a83372ee211ac036878104b258ac62e8901295a06a43538d4d2dfa048409c406d805a00d419b977108d615543cf80a30b22163c0908901295a1a9c35c86ad097612f46a696fd18d60804013806d18ba54140e18935194a195a09cc0e3065d040614882a50d75033e6c38c34806713cc4fd87fa805b00cc0518035005a033c09c863327ba03948ab8595020206a209cc13922ae04ec0e0c0e10202165209dd1570351033e01980a3006a26cc09c802d0066)) (q (ReplayFast.packedGroup 6 0xfbc256898d0aea21346b8879118621974a2b863d2c1e4aa42e884dd269507b60f6826104ba024c50e437b88ce4e02191c6c315ee1ba42f192c500ae23449548dc92ec630c20abc6bf0c3a06dc3e98cf302aa2bdc12886e916da27bc60f86fd0f920fbc3cc879d005a055c60983b310fa21fc47a88fb114a47bca9d849f17a21fec6188c05101a5a8c2338acb064e0c149d1415782aa33cc57b8c1f0dfa1f241f781b70e9a44bc6028b6d0ede187418f879917ea1d2c2a58727104e48dc45d8d152e06059c9e841558dfa1f241f78cf3036e13f436084a706f61d142a9898713062b5c374825107a2520439e92b313565cb449f8b6102aa055c19188b7225e5b345af84c116ba106cb7c45538e8a1b04679874d0dfa1e7418f833314e2154c9808249049a05645548aeb096e5b3436e8506894f33cc0db8b6306662bb21bdc6c10dfa1f4c3e483ef19e606dc3a6879d06f612b4253831f06662bbc2a986d50ec1129e37e898d095a1b043e483ef19e61e744c48ad716ca094401683d129021b542ba89390a0e21348a79703075e1c6418b815913d22d842ad855d225e2d740c58b5f0ef22aba1bdc4a715ae1ba41bd44a78d820c7c25386970dd2154a253c31f0d820ccc5778ae30aa600b4a40852d049a25042538aa88aa729c4471948089530f44880948086f71b0456b8b65199e00b4a40837b12822abc253c8e9296a4dba182c6dd0a0e09841824321a25e2d8217cc777276106de3e98da108160fbc3a68b9315ba06dc55882f917161b0456e8b5317065d84a3d8b8d05f72504425964485f30bdc125874d16a62e4c37e874512e6241c5c641b78e9a21646d0840b15ba1ba45c986c10f262d4c4ce899713360fbc37e879d036e2dfc25686dd0a0e0924130825d10ca5d8c1d596a329f2118c5c58b87170a112c013861d0bc6154c3b780e9265625d44a0893f0642124c47d88c105f20bec25384a90b061f542d1859f0fbd21963a68add17262d4c5c6886517161d14a9d88f10fc25b8a432c6fd0dba1e74256850704ba09844c6874d133a00b42ba8753269621340f7843d004e2a1429f8360836f1d3442c8da108162b743748b930d822d4c2968865171a06dc385865d0c924dbc01641b7921e243447987e12a76251c0db8b8b0cba236a432c52d15ba1ba436086fd2ec62e2c9958941127e23a445b870b0cba4ec45c292cf1705217e9d880030f2121663a68b8890af574c2f18ba68ff7178c3fd437b87b20dea3a6c4091b410e165918b5f070a300a26ed1a909ba1d32238c04906ba11c2076c6090de20294076483d8bce23444a78a230b81064e0cc81931efd1f769b886a50b211ad60a8815c89ab13547cf87dd0d6920e62089018806f189401b40518e9e15343b4831900a11fc67c3817b204917265c485c918411d66520875882fb063c9b8817c8c733ea47e5816d02de3bac71993710b1a063a24ad34b26de12543c494a0844b18e43f88224906f120ca2e48318aee046a416c3ef035916ae0a48c96846315dc30585aa83b308c40ec4825803e109c5a645a7835606a4a5782dd05c615ba1fbc3f70b4d203612582f70925200e3748667106e5b7a392c6f923f6141c8fb84408e3b056466a87c10e3a1c948f793370d3a1a54a8e47fd87ea1da43e091ef266e1a7434a888107651fee0ac9512834718040d147f984b21e42181c30329d21e423fbcd8f0fbb10041f98b948c7b1bbc1029604856b5dbc578413f8b3a496a063c2b5018e04fa2dec48b2735142e29f93ff0c79125e24b85bc841b27a43a9864129e2595c2db820c898f1674095446f898210bcab384c7093e148c6b6851881db142c45693a480a3014423740c58bce03b2043d329010e0312344c6891a125d22336c61d0cda23fa3bcc941127e210445b806703a235d49e845f98ece49d42fc855323651d660bc87591189137e3bc8ae68317098451d417d82fa3bfc73d81971db905f60c58e8502fa3baa0c5c18b030239e2269c4df09a6141a2b2d4ed0a361be4a3e41958e8e1d14633405f8aca065402f47db8dbe06a23e2c7552ae51efe57e8c2e8f4f27f4b8d80268f1f100452d478595b62e1a3bccadd15ae023457a47778f1622ba3bac4672642482428d86a700d2150a014c15b0e8e0c6c1e587a7005224e434e96b086f71ba41bd4087810e141a3b9c96716fd1daea9b955705591b4636186d1158d116e17b8adc87ab054c22d4389959e0f541c447618492141a27ac4f5140235a23acd583031d087695782e30d65003e007821c83f3003c0fc4491801e1242063c00f018d0ad600782b48203003c0804743801e2f721d5c00f0755022600780888ddb003c3764739801e338239ac00f19ad0896007822484c7003c13141e5801e0792399c00f1881148600785208e63003ca6a44ff801e13fa165c00f0595078e00781e288db003c2364729801e226a36fc00f28ed0a8e00782a28d8f003c68946bb801e3672359c00f19991ac60078cae8d57003c654428f801e0a3a352c00f11551936007864c8d47003c4ca4287801e0a1a34fc00f22e51a66007899883b7003c0ed4693801e5d0a348c00f2c551a0e00797388cf3003cb884669801e47e2332c00f2c79198600792168ca3003cb4a4637801e2232318c00f28e118b6007957486ab003c1aa4627801e22c2312c00f24c1188e0078d7a8c43) (q (ReplayFast.packedGroup 6 0xb43ce87cb0092493437b84090816113c03586db07c610a419181ed28fe081450f41ed808612b48c281ed040b118c0c54157a012055c801404986421f2c189802d0f3a08145c08b89172201ac02486db07c60b2456e840b06be588a164d2f517050816102804916b5081602183210f960c4c016836706f60f8c43084df0592081432e867d059e515c96a8159161a3042102c7cb07c608149b7859328ae41fc0b18ffa8593199c18f86e304a208141f896df10d623dc08687e5059202840d4437b80d6123455c4367805a1e7420586ff06ce01ac22743678db60f8c3be844f06bf096ca1b86310972180a190c7cb0f7e0c4e016840907be4daa022c1db06bd010e021804506260c821a9c0b914c10c860c7895e8627011402181a8859b0f841e042af831e123a136c5110c25023604690ae839b096c15482af05aa031a0e5c6cd290a51ea0e4c6e72d9506de2f292448233577c6eb818702f63efa067c0cf2866051c9d883530f124ec2067d3b118ca162c2ac872b276247ec37c964d2522033c28c93850b5a1a9c4fe81c30c865862067d29101631cbc39593b123f61be4b0c8af1095a1b54291850705b61c92046cec10a0242d2035c0990f9601ac37e83110e7501ae016875500d6023437e9331016202643ce863300ca28bc6448af10ba501ae046806b225e176a058c91d013101ae04686fd00d602c4a7685db00d6000c06741138c1642ea058c06b000602c4067ca2f017102c6058924d016e01ac04c840908165dac001808d0dfa1e743db87b30f5e02e4036837d019e1cdc34185db04da0e62067c50304060c9c231406b8162023406780e101321f2c04680b1019e2bc43ce806b0d361d5c3ed406b81321f2c04680b1019e01ac926840b0812000c37e879d0cae4e6c49b84410426143432981cb0f661ed43e280b906fa1e1a067c54728b216f2058c08d0dfa033c20580bb022648ac05841138176102cb63915b1b21033e06780030172044c51786a7013202e4001808d0f3a2bc428781ad081204643d887da82331ee40db878682271bf404680cf01724cc42e8830d1b9e230c0f385e30685033e04680b90dfa026400187cb0f6e4cc418680cf0032071c2d081e6819f0c340678018811b0264b4786fd06221f2c26f808d022600b40248cf107de211436280992d1e1bf418887630f961d5422b8afd101a21f44978119170612ec917408d8dfa0c4408980491562023455d41b78eaa0df2089c0990f962b2404c87cb2d1e033c67883ef0dfa0c4408986d90f3a12b4283824900921b146178b9115ea124c43e8119879a23aa089c0990f96044c08c83cd255a2e4208cc0990f962b22089c0990f961bf436c879d095a141c3228049022600b45c88cf307be0c344888af5019e0814835411381321f2c0248cf315ea033c2a74049ad1e00b404c8b5d00922d645b486c315ae1ba43e58b6b0eaa115c667811912ee1b4c5b3924d0226102432e8b530e16243c48688b711ae47b41b3961f06422d7a08ccb6b16b22d7495f8b6480932da404c802d009202e408c87cb16d62b5c5af8b6716ba1b24333892f28de23a45b088a90bae339455741578c1e0b3208cc0990dfa26349268119036e53e402486d90f9607241d581cd02ae2d720e6c45706260732191c42907c6165a189cb5f0bc62d820e6cb6908ae16cc22590b916d62d7c5ae8b61280e1d04b5c889911ba249c65841c981321f2c926840900920c34b358b6908ae16cc26f8b5f15262d8455785e305ee42e20dbc099249a102402486fd0db21e742568507131a1f2c0128021039209740e281b7039a195c2d9845706260c8c40c83c516d2137c5498585155d0c8e3ce83132ed61b64ab793250bb10c4e3d785d70abe140a024c6fd01321b643ce84ad0a0e2d5404c87cb08ae026402486fd06225b4c25687cb0f3a2da45a98b6b09be2d9c5ae8b610f32187c3af86672b361b242a68a87125e24a458488e92bfa1d544548317155e0c14281420fabe24d2a0abd59b08a2307204cc15516d205545f883130e9a055404c912f181e055c67883ef265624e49b38b8e82af0c4c3a6809919e605540ab873b19e20fbc5798b8f17e2256c18f8d9b165a309424a8ac6832b44043d4415799e605543a6873b15e61bf44c684ad06261d3404c912f175633c41f78cf302aa1e7402c804902ae06545d98c67192a0c7c128854d041d055e0ab8b8f17e25b94563431382aa30da107c6ef0eda08149f7936d08962124b4b409982aa30dc6d0840b01321f4cbb081550e9a083c5ab8ba3173e2eb45d9876f10ae166cb8c933b127e250c5cb88c10fc612b48d8913d08961494b12420f82aa2fc46008da102aa0fbc91d8b688133368420583ef02aa1d345c78b6917e230dc6008af3185a1e6418f93730e8e152c04c895b002225d432e8b2d158e4dbc612411982320c4a101c755150a140a0f6c6dd04ba141a0dbc30d050e1ca4399820280b35a8c8fd846708ba083c6d2811f2521013e32f804e8093010c02485892ede01620abc4ad131a07b46864155836e1bf43e987c919e60fbc0aa8b6d15ee09440ab8c29005a0c8c897837b1826583c61883b328ae21f432e884b26de5914565432382aa055c61481b70fa633cc57b8251183e1bf40018c0508362f4419196cd1825106e5b68c050ede00b43a98cf315ee09444f786fd0f92) (ReplayFast.packedGroup 6 0x38840b08f66879f126c582435f81de0dac0998817138d0c566c4831486732fec3038c2085eb4dc40cd42bf8b5a058c0b68ee4840b30842008b62823307dc9b8811880a7115c1af891d0362298417a8c1f183630243608053036229845f589a117120ce467883ef16c657443238bc7108e0b1410282be8673306c0d88a610d82014c5f589a1171230245ed89a507ae202caed8b2680a7306c0298aed24262e2217ac1531811014e17a83d10d8206c4530805316c50bd648e8c1e8363306c6798aed005a06c45c48409067106c648e81b0857f21cc56041b1983e1b041e8971307a231320d7c5eb17f1023e0ac86d10946023c1e68aa9035e5e14a9e83f90e421c5438d87232bed06be04783cd158e2aa437483a509de128c0ac850d158634d42968589193e2344706930503d9023e0d783cf011e1ba43828ae6811f06bc1e7824d011e128c368815913c6277c57986f305e60bd437a82bf2f0a2f7c1d7881b00d621f4a908a67114e06c4266948b0a6d06be25181590b8e1b4456381af1551143612886e9094605643cc96b310fa23bc5574307860e096c36e833b0552025c0f58074883f16144c796ce880b189c20843bd88ce1434ac380588623157401342c58dfa19a207dc0fb004d0b0e2a68d16840f081c41d857083f7033ca5c405797e22fa40fd80570f960e6c6e9802d14b632745f5405783f6015c36d83e10cde068c2ed41fbabb6015e5f4805703f60f7cac48beb0b22082c186831114b617a45f58a5b036a40220fdc02d03f62fa2124d0450f6e409202bc057005a2fa402b81fb97d62aec5908a5b07a6054c0da8954816323444a791df0b85028637284a30b1220f202bcbe90fa202c45fb8beb0bce1b941ef83250eaa14441de83c107de092435786b904ca5bcc105894f00ae212c4748bc104161b9455d8ae717ce1b1416282c3115257e438880a103f619745ea85252b8e4f9428e40b197da2fac2028be90c522aec5fb80b124d623a43e58bf32cf2180c45495890b0d02c63e5841f14b617a44978abb0c522fccb3c873f239a2f9c30e8bd524260c3465c80b105ee19f485f461d8a56129464f441f95761afc3cb806b17aa14ac37384a50f962fcc336824b19e6161a202cbe917d6179c202894f0ca510165f58be90c7a2aec321865f17de197437286bf0c5218743cd88e90caa2f0436c840515ce092c4ab8bd524d24634322802c880b099420f84050df656341bd85068cab23a445386bf0c3a1952321c65f17de2fa42f386e50d7e187452d8653129e229c42588e90c862f0432ac52d09462294b4482710999194e9038b5c8c871b6432e86e50f3622b4474864305ee1c2457382650df64c3435e8507089634ac5ea46438db21b943cd81c917aa12b435e92690d4609240fd8ae708060b0a31ec5e70d7e18f4487890b11224454b79959d07de190a322c79b07be0c9434146438c0612345f3463d8dca523c386971717821b6455d8bd505ee12b43518ae68c3f12b435146039576326459040518c0201422f8c5e70c02298224fc02d1459081624f8205003a5a8a26ac52b0eca17c495a44818d0a17a42f98b9881631bdc3ce8467019e531c90480b10ee90f269e196d886bf15543e58d7283470d7c5b787d103460d7c1e4802d08221d4461084810fee06d4a1343c9805a29b21afc1a3005a0d7c5268a3d14620fd41e488092cd604921afc02d034610443e887511c1e0d7c3b491cb129621e424081ff1cd2509a240c02d08220f1432796a1036a13521afcb0916c62d4c2fa83c906361ad20d1c6030dca0f8401687d10ea25a8412f93d509022fac5f495ff14b62d74a7a8153036a1e3c4a88b4910261f8c40f8be70a9218540d1859906bd120601684811812297c59285f5036a26a2240c02d0a9a12043a7861f0c7a315c0da876916c512060168a3109022c2230fc54d0e9e03fc30f863d94c228f42f38c6c8c3f180477f460387c2097c9ea87d10ea25a840168c21166629b45fb8c15036a17a44d4456f852215ba2eccfa91dfe17160b390248b7b290446280fd02f916b67cf81671ded118e37c84628973098425c85068b2f2bc451743ab8756588a2c9d5c507470e8c0e442f191d2229c36184cd0e22022c178939e8b231abc3e391968b13128c2968d1c819f119c06745438d5e1aa407085428b0b1bccb874583882a2b7a174c6db273e292c174457586f615f2101c53f25b5010e0218202860b010c182418b8086062a2b1c0430f4d0536021814c86bb010c1ae433980860ce2049c043012500ce02180328aa7010c32a454f80862132183c043060d132e02184ca8a33010c363451180863182287c0431399143602185628a03010c64244dd80862ce225dc04318f5129e0218c74893f010c8b8449580863172249c043188912360218b7c8613010c184448780862c3222ec043112511460218a848883010c4db442980862a0220dc043143910660218a168767010c50943ab808627f21bdc04313f50d9e02189f2804f010c0134075808601d21afc10d0b210cce39c856f145d0c8e6d990b086430c8420c8486864317147b043139b6642d2167c2cf2206184487f42cf8c1a43f2164c7550d621772102c04323f64ec423382df04221e242c785591b2d07b66798049005a07b420493270f921abcb3341ed809202645f18b8115ca0ccc5ad40498086))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff2060c7a10701022634c8088815306c405c4085a76247ec11c8467019e1be429182df042648240348bb480f703942704075a95e030202cd50313d90156080837e808f1e8433c403f8f36076a01ec28f0a4100e614f814880670d641ea8151175100ae0158f871f96064486d402b83263f040cf8f4a801b00341e883cd15a1003655a83d9176d002e09181290ab203dc34f4001801a00042c68dfb000200342c6800b1b96350c0cc879f0f420492006c0011b6a003414c800b04de00b41989327007a00ac3ce82c11ac6367c1a780d71b5e04f452782b32d5a0c02015c00100720034016802b0172124403881471b6a54dc36e80dd145e078c2a2402b800236d4006802d0072002c01e955d264e3394148897f00fe54dc08f8121007e00ac39b83b306c255c40198395008e33cc170833307b5011e06e94af00b20862015c001001a00b401c811f024201fc01f80dd0b1e010c21a802a807f36d46728755053225fca9b86dd00fe03742c5942b04b2010c33d8503095e4a5c1a2846d00ea00fc12390930f9900fe01282e12386118ca57403d8072002caae8cd88073002c0d54033804255c4082899f074216ea018c451008607941d9402b88422092006c0011b6a002c9ed800d0b1a1e7c1738d42801b002cb0489b2801700046da807f01ba011c01681a519ca576c01c840f001a0004a9b80dd00fe00ac0238db5005a33940d280392afe05e436e80bb05be0b4c16e84ed0b4e55c40198055055226cc4f3835103d6040ca83847300f6002c01e80311fed002e01f803120260db4005403182c6426c86f90eb1c824314018880080f73e140b18f6680ab000401580472a6e069400680bb0b4e13b416982df056600b40bc8db504de25fc15c8055007e01ec7b38f911f2a3e3c7b9815f0c1e11f476d8801069e3dea03dc02d066201ec803903320763fac23e80db0fd604cc0979013069e3bf203dc02d06621adc0988085044201ec42893ed20cd021682990b3033a42aa03dc15f007e0ae4016833102f2088442893ed20ca418c784860f08fa0d3c400905880ab412c8378f6d1fee42148449087044e035c01e813100aa183c40a80b90ae602a2006c0012a6e037403f80471b6a00b467281a5007255fcaed833102f2136c1608d631bf6346c14c834f1b3e36bc006836d081e0b7c6c64047a2ee1632015c0011b6a01fc06e8d430b1a00b40d28ce5005600e604c897c805700046a1858d1f4e06947a98131007a3f846da802d2bb605e4a9b840f13b244fc16f84ed0b4e3edc35b8fb32ae23f540198fd9044203a4307805501722054158400d8262035c116838d10da21c4407882302362f2c0de40018002003402384231f4e00b4319834f1f7a04f41ab8faf045238c4068833102f206f4411887101e20e4a006c0470846350c7f08fa70c1a0212005cb6116b617f45b74001808e108c9b88f531c623e9c319803906620d5c1a78faf1f7a01ec000800d1b9e09d40058fd105be32b2006c2d1235d000602384230c6600e41a78fbd06ae3ebc1148d4326e2000400680848003011c000807b084618cc01c834f1f7a0d5c7d78fa726e23d4c098803d06d63f4416f802b003a00849d980bc8057011c7ec8fa71c6200ac41592fb1b9e3f8c4218275090a54c2000c07b008e108c3198039069e3ef41ab8faf04524dc47a980e10a263f84b1d800106d63f4416f80bd003a086cb5194f9145900067a98fe10a263f5c2c080e109fa38c47d380d1026200340008fdd08f6052c1e78fe280f7011c211863300720d3c7de83571f5e0cc46a1937100f602160ed8fdc80f73d4c7d9836d045238c47d380d1026200f4015800d00f63f6495782b3043e20cc3ef847312a501ee0df82290906081c49982b3235e3eda006ce311f4e03447a98131007a00ac27e800d1fae144c7ec8fe100120d7c41840398846042421180e9008e38c47d380d126e20a4c0048fe11ea63e9c0988fdd0c1a15dc6258038808f108c31986eb008e0d3c96d80f501e6128a023ce5d00f60cd40a08423008e1bac6a583f901de230c004810d0aee045c6a88815112e04d41a98cb50c1a00ac21a80d908f2021403984992aae034a042c0e11a9600242a385452afe13f428a843308a6134c20b82dd010a150c0168755008614fc2af41359a960702069d04701a60762086c3f91186002411840d9a072058473740918a2a1acc2a18622808f108caae8633021a108c27b83f901de07d403d8335026a024472e8047138e390c4078821040207a465a81bd01a6036416885531aa1024611b977280f71bac0ed8422808f108c08686331cba0da41fc80ef09ee07d44e3880f026600f441b8d5101c2011c11a8a9e808f043431984230dd60fe401e8e5d026603bc27b81f5138e205440887f506d201ec0b0880f106e3544048849b00560dac6e780d3050a011c26083c720710246070835710524554069826f051a0a8433980910c4640cc260854086d308a4116849b1052373a1afc483102a203c3f7883701b2390a0a4d083053e3e2c1b690cc821b0524211810d2aba0fe2086c10d0355052621181490c660d3c72e8357093608a4198937109ee0fe41af81f48293108c8ab8387029239741b4915709ee00b451e43878846041c21180f301ea1bac8ab838709471cc41cd438789ee00b41c38e5c89373fac0b08e4a87f3) (ReplayFast.packedGroup 6 0x35947fc903d0ad612d4b50840106ee015c60a8b3307222f920a4c40307f904b60968af8825f1abc51787b70f8e0efa092c06d038e04bc2bc860b0249050e3e387d0808b1e34022414182b2130a01bc263006e0d9a09ec1871c3104d60da97048267179c13e41318f360d6c27f8c88825f183430881631fb5049603682d71f5103de30d84e5015503d6082836281cf12f401340c58e0200da050c5250a72183c3058efa80fb2f2c5fc85e7180d019e18e885480b7054c31c401194c2019c535805b14ae296c53396d91282229c03e859b14ba004453188c70ac25c7452f40118022031452d8a6100fa166c52e859900ce29ac53396d91272484402d867527621f3c52c879d27365714ab3845f14be4904106401180ce00443e7407d94b6019c5358a6114ce5b644a187e31272445402d8a570a5a184c03e8a6d0fae567407380a114b901f652d806714d6298453396d912861f8c02d8a57127248444a088a7018a004407a8a59039657142b095a3085e297c5318a5d00fa1554353833e81eb296c0338a6b14c2299cb6c89430fc6016c52b852d0022493437b86191282229c366846f01ea298c463933b14be44bc52e40f587de1bdc530806714b629acb6c893f116e03143a387530cea571c36b86412762217c8aa8a2514ba0d341a393d1126e4b640af8913149900460628a5b00ce29ac5308a672db2250447488a700b6295c29686cd0e8e299454886e30cba3a84b4480f514b21bf4678846f07de1b5c5128e0d080e004207aca6100b6295c52d806714d65b644a088e914ca1b8cb448a911d42197445380c50d9a1e4c0e584a1229258bc21782710dae2892062c0670fa50286b538a5e80232934008831f1479019e530805b14b61e6c0338a5d0b36028452f85db0bc644340ed88c48143296c0338a5d0b36016c52b8a670d8614b46748a6d000626fc52c87cb14d24afc4bb8a6314ca1b4c1cc84a72e79019e02d8a5714b6299c29680c5146203fc033811d0142176caf58f351dfa1f2c578860d092e3ce2050c0a11e6a1edc055406794b6031451880ff00b6295c533852d14da019c52f8337225e1f5c29e8f36814344bc29e406780b6295c52d80a10be2019a062c23300b6295c52d8a5f0bb618bc6728a4d14ce1c145124067a35a298a02dca5b14c2016c03380c514da03d436c85d719f6107451880ff25fa3cf42f68a5c81eb1f3c062ca6114b603d4535805b00ce031452c84b114ce227c4808a5c81eb296c02d8067018a296453096d30bae1f2c52e863f0b6617ac88640c5acd629ac3a382c5144a1bf425887a10f92484c53383ef094e28a43748e0d120e141c8eb86d51d41019e02d8a5b01ea031403380f714b212b43e58cf1058a484c53583ef010a28945148a67147a1d1c53282fb26f503de52d8a6114be57148f7894301ee29acb6c8a6681ef296c02d80f5018a1f2c033ca5f14c229b42f8806714b2571425291ef0f820fbc07b8a6b091a047451895eb0e9e03fc6ca85990a72110c2a8406794da1534530806714d603de07b944680cf29b42f8806701ef1da451e40678db2187c5338a2914da4c6490d883f1216252c8f685c30b821a743468583144a3834454865d27623a84b2a81d100ce05a413f40c581ea296c52f854d14c2016c260895d12b229a4267874101ee29b42f8932f0eba0314136931914d65b0445989270ad219ac917842f0cba4b1c6c540f794c229a4533968b14b212b46788085058a484c1f78a65144a28a44228a3c81eb296c52f8a6100b629742cd85e314ce03d453485b307fe29643e882c524260c3470690b881eb299c5308a5f14ba178c2cd854d01ea2964256812514da1b9407b96d70ece4c5c062826d089629ac292851b2c36292c2c1830d1c1a058472c412581ea29645308a5f14ba178c2cd854d058a289436287cb14d61d1cb6c923529ba24fc45b964e81eb298452e889f04aa29ac3e58a6c80b7299c5308a5b024a29b437280f514ba1d9c2f686632b3a29ac4a7894d0db2210445b88c122a6112c0978a5f0962175c33783c50d0e33ac518852519ca016c512808b149632ac514825521ca2962097ca5d14da16fc17396d681eb04945368a4d14c2296c0988a310e9e03d40978a5e81eb0494b6980f514d504c65368a4d0eaa04c452f8a3d0fee5334348894b10f21f84b6c8a6b0db25a842eb969b07c60934512413194da293453080d1147904be8698a3c824b298452d8125025e52b452f8a6b2db224e4908893f0e8e29343cc854d036e29642568cf1010a2994b5a8a3c825f296c52687cb13fd04960928a6114ba166c001966b14be0b9c2f18fde824b298452e859b000629ac3a396d9113e24fc52c88b727a203f409287e707d643c40a18bbb06e90496535889f14b21b043ce8a4d0c6228a42548a3c82431e94083834082370e2401585951455045e24783730bfe3702083c86304be0a9c1e0832d064a50c403781070c3501ee273807a821b05e427a863902fa057c2e24109859e40ac814902e8207040c62785e31891040e2f585e518dd00361e296a1001904061fa831f0ed21a2207bc59b0ece179c8a985f9117e1a544f240f58f461f3a079c2cb061903c62ad842c81df079c60040e98dee11a2070c3f51011037636d832e81b70afc1454075874e01d206cc72b0ba5035e397830481a7179c38e40d18bce)) (q (ReplayFast.packedGroup 6 0xdc008966b01ea02cc3eb856b0a7a06d481e40b3806e02cc008966b01ea30845ed86f1178e128400b8b270ad6306c0848ac10db60f8c90580ed129e0bc45764109806e0044b3580f518422f6c5e391471206228207ac7cb0212115c08a8a930b6603d208ac457021200440da82068213115c0088017006e16fc2f785f317ae2c7c2aa8b5b0c4e13240fa40f5a6aa0042078c5cb0a01019e03383a8816703c421c83ef0f9602ccbab85b2816702cc1f787cb08ae00dc89a853d024a1f22078c495016702cc3db85d0816702cc1f786ad0f921f42060c01708e9019e10f806681671f2c21c83df0f9600440258067802e2cca025c401002e2c2201bd63b0f6e012caae8037040202cc008404b8c36012cb1d80371496175c1ae912f18be35bc2b2404b809658ec2eb8037040212dc033861b17760614b1184110412036a007d413001d019e114804b00ce030454b4067ac761ecc2eb84b70f362eec429838b28261344a26800f2c465044963801d2cc20b1c03340c1806e080400b8011164e17d4599404b809600dc525861a81671254208805e8097012c01b8457096e0206092851e809708ac0258037040210543a884b70f360c34552867901b61b6c01b8201082a005c25b820929be4c9c298811508ea289c972812506422de2025c03704021054b1d85d7002e036c104804b01024c9c5138b32809700dc060804b03a6122201bd63b0402088407880b30f3606b42078701096e1ecc01b40f1ac761e6c016822d044208042eb84b70212151c5788d29091656e4078840f035a1ecc31180b708a20d9c01081c501e90426118912f0172088410084b7242a293c2078108846308a4116802d0f36121c022422d8f6e58ea0a3c1470dbd08a610087d08443089c016420189fa1f2c10092ad0093012439d4201a25e1f2c2d98457002e13f42df822108ea1694821839b202208042f7848e84430884113c3df0929088600887cb225e115c54985b3111e29ea10fc3fb162108565c08ae507e22d6a106c785182907661ef81d884172f6c5ea8ce917ad081618d83fb075907461fa9429225623f2028c5b31526443200bc017041a1f4200bc20d066200b40088017036a01440d990450f6e0834198802d0022005c02881b3036a40941e981d1040a2afc60781a30dca2f14296972327c508161988017005a274400841d1805a004460a8c39159a329c0d18bd2836717a42fa8c1480a30cc40168011002e06d402881b3041a0cc4016801104320834198802d08220044817829d1c1e08520d9c331023a0cc43a881b30b9a4bf42b5853d084906ce3cd81d080a30cc43a8820d0f3601440d981d18f6e19942eb912f0a7a11aa0d9c75104421a4204ecb51145d014601680110432014404e85bc82bb082c5f8409d805a1edc04e837126664f5204ec5d7013a1542028c3e10929005e198802d002208346108c1b0f2a1b9400b805107a62b040d1815d17d61d3c07f822704322fec3b3854b0f7a253445b8d17085e10c427881d1183105761068c1b066201441e98ac103461c3c00b4051841a306c00b8c210dca272c4e78331005a004408c815d181218040a980570e9e03fc9ca854d00a2315c46788d50e3e22dc42e881d058615b44b0974102ea11fc11481b3234505761068c1b002e3084198802d002208145f580ff044e08645fd821f2de61d9c2a5815d1299089e01680110ea21e6c348912f0cca088464485d70a7a292c2b58d8284430cac19685550925087e1068c2118320cc401680110432489c4a68bfb0f2a1d3c2a581d1a78e2d8a0aec15d06322d8a0aec85d18421e54ba081d11422305c9fe91c4802f30843728331005a004432785c91712302418d8151002e05745fd8609225e2f6a10cc3390bde17d46034215866200b4008820d184206d44d48bf6841b1f2c1068011042a04641988c1d036a16fc1cd824f053a3bfc77985f30bde080210ac91d041a004408c89d10f963042106c33100590466198802d0ee2046422b4207ada644bc29e856b2079078e5ea8be70a122fb208cc0110ee20cc41cd81e30bde17cc2f481b50ee20cc408c82019b820e1489783728233094c1e2811883eb2fa45ea912f17cd078e0da833103c606d43b8839b1ba640520f4d5d3181d078e19880ff2b363bfc9ee904283bb0b9c7d441d783ba2e1c0eb8abf07c200b452f839b1b8204620ebcc0b182237045b0876303c6075c365877b2b362fa20f1d6bb181d07761d2839b1b8200b40b582e71f3507660168010839755744ec41c1811e2e3a0dfc297261a08445a341bd8dce1b945f241b185ce3f4a0b5c011036a3022046c16b01190696010801b06cd05ae0b582b68343054c9698d0e82730a5418740158dfe4e4400a40a38272028a0cfc6af00c61fcc155419d80be00420ccc1ed17bd063610a81990342063475141999d820624804419380023aaa0c8c001113a3e9a0c3c4990c461512017c1671dfd001e01d802f0fd21fb441787ff000e07720b6ca2f14c1052e34c804c82931d541a28502825b0c4c80440a180da02ac050816d02ce3e943058fa8824b04b40929181021104963cd8a2f0f6e04942c683ef025f05fc008412d825e28bc3db879b002206d40968109092a04942c68415021a1c041fb412d80221abc51787af0f6e0fbc8cb94df07760c5c3e88149025a1c0437d87d70606) (q (ReplayFast.packedGroup 6 0x164039838b0ac501ce00f80150efa576c36d879b0a0e097413083b3001a1f4402a805909fe0f8c0548ce5295e110c0d4811f00c20d6c050935f27e501863aa879b0ba501661f1879b1a5e322202ac6db003e1e6c00a85070efa1d5400683e324fa0a1c84f85d306b5005600f800d07c61f4437e80790f8e00543ec94af0359005637e81ad295e037c00a401f99ca000c00f80030f360f8c02c8ce4801b0f8c67280030f36576c006805500b300c425785da80ab3394001801f8966176a006c7cb0006003400f8beb18120f6c2a68136804b009400e8030803f00343e583e32c462b64207801f05f2218200fc3e319ca1d5436d879b003e4dbc07680550f22076c1ad81eb0126025c29d95932b0d0156672879b07c603b4ab8878d06aa106c04a868a803f55c48fd8789003d00361f18ce50db61e6c006962300c21e2c3c488af23f655c400fc41b003e02dc25c826100aa07bc9c1875a80ab0164039805480c31f2c0069623081e293c1f187550f364ec4430957100c21e440ed80da80c3003467280030f1a106c05b8041900a176a006c0410f161e341f18ce500061e6c2ed800d09ca018404b854e801b339400185db00821e6c1aa83e30f164dbc00680b30156035468385f701af19245c740d587c6469c06a40ab8fb20a9c06b85b6808302cc1f18ce50eaa1b6c3cd80e90a7a2d04a2084430b6a01043c885af0a1e0c1c087404187c6339429e879b168216d402084430db602aca7e8d07021f1f6409840e981661f2c1f18ce50db6000c3cd80e9081e07341658d07273e07ac0f785db07c61d5404b80ab01261e42074c0b30f960f8c67280030f3603a42d785b103b6176c1ad830703d6293c04990d91e5a025c0b88e6a81d302cc3e5817907c61d543c88109008202ac6838a4f21b203a4087410999ca03b600185da801b3394001800d0bb50156923868103d62152006c0b307c61d5402080551a0e003405587910b5e16c418340ab8f365e24a8184550b6a02aa006c0b300aa1e6c1f18ce5001a1f2c36d800306aa03b4221939f0596042410685e5152d04261f1868a81db0f8c1cb83070f3633941aa878b0f1a0354030c4eb012a127422c803080ab1e6c1f180f500821f2c0bc86db149e103c074806101da1c0c28380d704c200c402a85b702124364087cf2d02ce3f3a084c3e319ca469c22482a680ab1d543cd879100aa5e2422a8a5080c31f2c00185af00c103d619381e481db05e407480410f960f8c36d879b01da1e2c1ca82130cae1964232845f29de00c42a7809529ae1f62076c75500061e4433b806181da018487f40eda8961a2a074c77107c61d542b986db0f36076caae85b506aa2d049e0879121963e2499192fb05d64202006c7cb001902ce3e580370a5600345c0404199ca0f8c3cd96f1073a4e0c93e85b4806f1f2c001803717722e745cf8ba72d821da45ab40378f9630e40018c0f01a22da2006cbe5106a000c0698bd88007000c020800d016600b43aa80e9006e2f0c36c85d72d42339467d83c502222af201bc0ed008200dc00680e917ae14ac00187bb14921b9436184a117ce2d7c903894f114e34744448bfc81d302cc119802c8083003400b8c0104662cb2006c00301ea0424089810f01d201043a8800d0de22b1c5c7967f16d1044e08780f5008203b400191db129e229c56392231799043e07a804101da000c059802d19ca175c5f889d5179903d6020803717bd0106084875100825a8407a800301da02cc0bc803703b22e0412a8b82808315cc0018037022603b429580f5000617b43b3921b12a21f8c4a788e9115a229c3728795021e12848a1922319d20cf46469219291e34740dd81b90082113411d915f2d662fb2087c0b3005a089c5bf40f5800603b42f687672436252c43c894f114e03d408796b7022a488c5ac4115800603b42f687672436252c43c810f006e5adc5ad410f81ea15cc0018037021e044e1058bbe821f03d401b856b000603b42f68767243625443f1894f11d2229c67594010c2e2f044da89b90b46167c0dd86c32432523c8b59149047605bc21d40f581ea044c08785d7006e339455c4113821e04243a896a1078a000c07685ed006e07445ad410f8bae043c076800301ea339412a8aba821f03b408487512d420f1400185ed03a209545ae4109adf6000a07ac02d016503b6059802d046602e2028c017164d000e059800301520142074c221016501460018c20809f044c85b40038166000cb69804f180e00dc524802d0962175c36c8bf70b363394566803717ca30e429586c50c26237c46e88e911820724087978518661bec184404f816600b42eb8ce52da600dc3e585b315260664679830d00a217ac60081e7216d000e07687cb006e15ac059898b0e761dcc22786c300062fcc5ae804f0f7e200c67984de809f2e0c5ae8bf30ee600b43aa8cf309be222c1228bed1576083c9a5956701d1000e059898b0ee600dc227873b0ad600b402786f719e603d4acd82330e76000c4df8a7a81eb137c37387730d862e445b5879904a209144828ac9184e1b6c1f1967b2c064d2a027c0b313161dcc01b844f09421cec37386c30ad600b43df8977009e309c68e88df2b4608cc53d40ed97a600dc059802d17ee30e411986c3037a2f942938a49180e4bcc2cd8c2b01da2b349b7865d122903b62cd82568167) (ReplayFast.packedGroup 6 0x60a025cb95171e179c5a9920702662dfc36c894f11d223d43b480050eaa1e6c5c6803f0096197406b850b0f21012e372870b09aa192c2928b8108965922023c159049a0104644804716de239c43f91ef260a072c5f240478bce0142020c00d000602a45608b891836302461083cd02b203845b14017801a000c00b8e6902d600440da802f95820f3448e85c8802f005c00182e72d51005e006800305ce38947ce8277158209dc008801700060b9c09a4017801a000c6be8ab2800b0034001802d0182019c0029157008e010400687d124260e6c01780170afd00160028c88808f00140a78c88808301043e5800d0cfe00140018047093e042c0b24047800a04746444041801a0c3491087d1000a00b4060800d24260df41f290250c36073c8ab81df091d0016002800d1b6a00b41bc916900364bac025400580821f443a8802d0f36001402380690cf200346da804b831e0042023c00d0f36027c8b486d90c49010603c8075001a1f2c909802f002e0152017c02d01820034017400580f200346da802d018200143e586ff0f8e05fc017c48f09123ff2002c00d005a0304001800500821c041fb8fa9049207f40174041805a105200bc0172e1500163e887510d5e01e403a800d1b6a00b4060800324a20f0c1df87370f6e01f4023821300964dc402082f5093e0012025c02d001a3c4c66c978500961222023c75100f201d40068db5005a01bc17680471e26066c244407d8d5e01d41df87b7005a000c9288079001a36d438082e507ee0bb4462407980ea00346da802d0182000c3cd830d0cfe00cc93795cd29c6038c6db94890db2006c25986250482090c09180c501e6198437d91c503360c841fb8b69148e412203ac02d01820034001806786fa0f941738f9c80b3051433c4055801a36d401680c120123a8c0cb8f9880a305640a08fca80930344557403d82ae04b43068322806700348ad40258122087200ad3270059003600b8025001a000c00a849f005a030401983e1007a019c8174033806603f40018025001a0054016849f01823ea43cd902502d239142c6817d14c228dc51a8a39034e068c519403d805a0094a844033800600940068015005a127c0194015802a009400686db0f3633941f195db00920144644840f0822073405c80a10db61e6c22187010079014602495db07c63394012800d0db61e6c207841129ce096c0e6913f03520ab40f582e30af61daa024c3e319ca0054006803729ce03ac64480b9035a01fc1c580a0806f06ac0ce4027858e2a3a00ac027004a00543a8800d0f361e343c4804907c60114aed873703b6051c0188c7303e6014405a80b90e12276401b40278006009c0244051880a0162024c015004a1d4400680030f36127c01686a5006703044628eff1f521edc2e240258f96005600a81090049009e2ed8ce4804b00b401380150006176c9ec4015801a005401283e307c200b4060845700925aa40168003006604642d08b131469012601680030092075c58a8b3d146e05442f78fa8809300b402485e90bc62a2c08c8a34809316cc8214027818200340018017164a014459185e303b9009622b800d1526009c02a87d102320094aed8457001a06d400880030a52135c53d83ff009101560138119004a00342d9845700ea01e41d2805480f3000c1738fa480eb009c08c8025001a16cc22b80150006410c03e95db00ea13f40f6873a80eb0034001807d0206078c0cc968b035d01ce063861a80ab339400190432bb612040e384ad012a0e2c5258080804f01543e88c3519ca009c00685b308ae1e6c0e380950716025c05080fd2aba01cc008858d02f901ce0f684fd12f9009e22b800d1525005600a802700ab005c5974027802a0464012c02d0182003400184570b6616948218a2d004a0b141cd81172021009601680c1001a000c0088fa50bde2c4a00acce507c61d543cd934b03de4e0cb78843d04b609849e085d309950036006802d002a0034060872d0e6e0104012802700aa104402cc43901b50156001832d0656160c1d583f70bb1009e00680150e5a1cdc02080250c361b6c3cd87cb00aa097c196832b077e34c40a185310c4a109c0134055801a005439680250e6e010430d801114961b6c00a872d0f7200343cd817f031e1f1c206859d01ba096ca7982e880831e6c3ee402587c200343db80c10006009200ac00d000600b406080150f6e0f84012c2e71f4d00560068025023a00b43cd801525d232244d981f714961ebc281858b055d005600a800d023a014c00180a10a4a00c42ed89b2806303dc4d940258f96005200fc79b003d0056006802d0029007e3a88502802b00540068411018210e400182e71f3d005612f82cc801b1b6c001879b0eaa33941f1800d004a140c2ac8557002a0ecc2ed86ab085220141bd864c801b00346728329064e0c9400f8031008259444d3924d00061b6c2ed8075025d01060068329064e0c9400f803100060f8c67286db0f3610348c089a700f207342ba8427069612fc041861a806333c41d5840c803f1b6c00683250f361cdc202843900aa1174194801f0316141c1f18031000633944d385170081015600183f70361007e006832908c2269a00ac3e319ca000c3cd85590aae009401380950bb5003602a86db003e1e6c00a850704ba09841d98755001a1f4434f832919ca)))) (q (q (ReplayFast.packedGroup 6 0x77c2c6810c803b000c00e963b0ba2466c3c586ad0b9e01040e18657222215749ff86a70e6e55fc11e849506821e3448483890056201c223962717cd00aea65863b2f6e4c7a00ec003047a12543cf87830f9e00bc98587310d22172c00e873500561f1c0fc85e08057000c1a0802b0021007600181f1003a026411e890906f225f2017c4950f1a011400183410f9e08f448487c7005e16ac30d402f8f3e0a8c25b8b511be62614036802e808b000c3e7823d092a0d043cf878d2eae33c492687c908e21a8435786ff00c601146f98139014600b439a811a808b2864156404188561574073403f800613ba01dc003183d00e6b6c92f100b900ce00183ec803f3aac1b28e9d26e212aa00cc0031825005eb71894111d222b436085e50a5653248af872112ad00360018b8507a23012003c003009900163e7800380060014003862f002e001400383df0eaa007c3e585b3001a484c18684570db233ec3cd936b003210246da8bbb098e063c244803c803f001c00f8269000e007c1358265000a0f7c322879b064a1aac3aa87d1008a1b6467d800d003245a4275806922da174c3c589808033003418680170006001c00283df00ae00640e380ef0b3634d200fc005000e0c941ef83c0802f001400383df0eaa0c9420c4007800e005c00f8005001a186c6cc9488803f0034003867f00c2001200bc00d000e19fc00287550f36005c22b87b70f96007c2da8c8904b2026a00fc00301720d4c5168758802f001c00b801f0f6e0034186879b08461ed43e886ff0d25007e00b800d000e0c3400287550f361f2c3db84230f6a038c4278693062a56bc16a96570ff233640a3913f0871005e00380170f96003418686ff000a0d3c3cd8cf326e21edc3da869309f2230c019800d0f3628bc0f083b9245656a4a7d860d095a08d427e8e431f4e064c7b380f30072032200bc0070fa2003433f800506921e6c06c801e800f001c00b87b71e2600fc65d8007002e1edc789800d0076373a00bc007001a006405a8017007736d4aae8cef005f06a45304017800e02d400c800d007e32ec5dd803c800f005c003800d1b6a000c5c7865b183600bc7d39521105a306c0018c0f001a2b1c1e680d300a230e2017cc1b0006303c5c7800d158e0f3412689df13c6196c6da8bbb0e0e00bc57981c1008e0bcc2758bf10f6e3f1474b8f9d1f8606e415e847d12c614d2017c00d158e0f3415989df13c6306c3db8fc51f3a09eca9081b906163f343c48cf30fa1001e003804102b2003400b803b177600bc00182e71b6a01245c48cf3172a179c37283ef0f862d4c099876916fe2e0c279806a80930034af34041801a005c003802f00060b9c6da8b8700ea00340018d7d00962afa01dc007005e000c173801700fa001400680171b6a000c00382e7005e01e43e580410eaa1e6c0ac8ab1172a1b1401d8521127a039438086fb289611545c08b8d087e141426a403b8006001c1738041001a005c6da802f00f21f2c0ac8b950bce2ac417f82fd1336265c15990450ee2058c0af81b900761ffc0658e83007e2ec201dc005066221c43f683930a5e433c212834f21d500be00680030686056422d8ab0800f003400b8db5005e05e4040804900823a747d380cd0372001c02a8aa915ba25b417e803b1fb2183c7f0403b8d8a00346da8e9d00763e9c3cd85250a42039442986e122d23f54033807710fa029c47487ff073e1c2a003cfa7037200346da8e9d019a00140bc83310f360acc03c807f0a4224f407288530e0215147ea8455288211cc03d8fe31f5e08bc315800680ff210c7ec878918c501260408017005e00346da808b177601043db808f009233cc15987b702f201fc41680d280ff1c1c0068acd13e227d404140498f6e012404782b300821c1c0bc80050eaa00343cd89971562266c17e807f04e633cc3e88b9501221c241448fad0a7e2212024c08f00821974024809119e62e52048c00d15621b1437285e710b602c45bf88e92e2e01aeba98b8080930acc00680490e0e05e400682fd079a3f1474b852b04f600ec3c4807f0fa201ac4d8408f80821c1c0bc800d00aa2aa456e896d12e2020e17e83cd00fd0156020800d00060bdc5588055159a2dcc20f4081802e00bc0068003068601f603e8b8680ff3e747e28e97037214ac29780ac80fb00340018d7d157e36d403c87cb009501e603a87d0805f0034001879b00f200bc1a18c091afa05ac7ce87b700fa1bfc0328521050501f60088003036616f2017c011001a00bc00681b50bd23e9c3db8f9d079a2aec2a68ca127522b243e58acc80f30044045800317122e1c73485e9194e3e9c5bf84eb17063e849ca92c311aa159c0b94075881606b2033c159001a36d499f83ef031206b4008404b80963052023c00d00060d0c04789ea802f005c00680030082011c5588abf009301540248acc80ab00340018abf158e1f2c0358ac915725a2c55d4047802e01040238055171e0bdc6798adc80ab0f3402a8051801a01ac02885e503310156006800319e60d0a023c00d0006011c5c38c15181e35f4025d11b16c1011e02583cd008d012e3e88041191200143aa879b172a2e3c2f386e50d8a0bdc56e8b53240e253c09988e916fe1b64025853f00aa197438597170a4a2e04b4980bb077a507c1c740558df6195c108837b0a0e0b6c13382d9037e) (ReplayFast.packedGroup 6 0x5614008801304be0f0200ac7c708120edc00a805308121f1c1db8015001a019400882b30126012c9578a2e802b0acc006801105ee005401083c5002e00cc023801a802f0f7400b40218bde17cc5eb4017802227440da85bd009a1ce4316816517f22d848ab88f8802b004401d8ac117f62f6c3608605010a30242de862d0099002e26e800a8027003417b82b31a6a11dc55c400b8f9233c4006801905ee0acc0058d3500f22afc55c86c1002e1c5c3a494972e160f142c8400b802a00dc928924d0566002c10d80590025006e0068d3500f22afc55e89dd1571006600d857f0031006e00c817905661e8401187c700ea00ac00d802100a600f40128cba804305e403a802b0041009602684e300a2016200dc01b00a600f465d802509c60132015c781027d008e0bc800b0319008603a82b3098e04a4095877f00e201bc03480230042084c2dc802b056a1512015c51b007a02345ed400b99e200ac061872d00d2002a00dc129025601a400d40198032004400686e9255a262c20480a9005a019c204898b088201641e28065009e221a033d3270d82019c1ec8abf1572164c55d40678d821ba43d58887128224e4295884124222ae45ec8bd704960a04a8a8161246a2f5200cc011015210244c592ad001a00b431393270a92015c00c80670bca491436283a2810b00ecaed8b270e92097c1e08053078a06845fd4047808e125203fc1b5002101760ad805c80bf00b423a405da2c20ebc34787ac80a3129c25887a10a0d01160a9860126f100365f88045001a0e94028805d1872085c0808b6880bb01440068cf315e60e943a38217032a2da2006c05d078a2e3c0068495181d0036028800d18720e0c60d400d80a2306c5c7800d002202644c58bdf181e17944d186cf002a2b1a02ec005008a01744c58b8e80bb303c022854d00a2306c3a387a9127248440db800501322f7a022c011001b01440068b8f008a0174607815b272a47bc4a1928c80bb01140068b8f02f2014460d9521125a085c9468c391272453c82290250ce20134570865115e501160228c01183617a42f9975f181d003660d83a5001a17a40f4400d808a30040288c1b0e8e00343aa83252bb62b1c9e2937b181e24e4358911516d253d461c400d983605e4a908051165a0f5c07f82ef001a303a022cc1b02f2548460d859b0bde185446e88c100ba2da2014c15b00520f2c18d868f0d1a0ec491e95ac801b3bfc0bc829c800f001c0bc80590aba024c006812b00bd00360bc804d000e1cbc02c84b10d76013436e806a80071634059861b26e2067400180df05a6555c05e806f28c9000e2c683c50112000c0e3808526e202b404e803f00fe3a3c3ec82a7008a01341a5816f0afa21bc2098577014e003204ec49500b102261e2858d0c6502169b8858d0575006e00d80bc80c707ec23380cf010a15642ca8123014212b42cb405591aa251448f404b80963e9c75581972089012e4fc84c4808f011c02c801f82f2000400f85bd032e0642023c07b008e576c3d0875502f2001426380b6808f012c02381b50eaa01ec0bc95db0f420f140318055098e36d40c7406384322fdc99a8c0680ab06d419295db0f421d540bc93bf061a131c2bf815d01de166c2f7904301120592025c1b50eaa01ec0bc87a100aa018c26388f8808f06d403d809d013e011c025409d8bea06d419295db0eaa02749ef8939222a53d491380b116be14cc5ae40b18eaa47845b3409d957614cc3488abc812b01342e8401588120052015c02b0785020621c8838803b00743c840438f3a076a015c2652651009e0bc937106c900763c1801d0f1a00ac002808101e206941ca8397013a17543cf855b009a03d40c586510086201404a8027067502763cf8783003a1e340158005010203c40d281490aaa156c026874303161b7428387c7006d02061cb879f016205242aa87430ba2027404040b18f3e16d44d9408180120d4a015c01d016203c41cb879f0f1a16d40268005005602d427284e30102137425387c70a0d0206035861a805700143cf878300a602043a18353016e01ac01540b7a4260c3469a857e816b00143cf806d09ba129c3e3857b006b0dbc01a816480db01ac01f806c8167077c3f88fca816300741cb879f0f061e3400280b10cf216d42118db50ba2063c5a8816c81630e541cb898b097651a434880b9007e01ac3c340438f3e0c440214047a672015200ec047003a262c00240038006052a056c003024102ae0018a748133000c04c40a780060b22051c00302a9028600184e8813f000cb92409b8006053204bc0030681024e00184d88123000c58d408f80065b32041c0031ae50206001880a80ff000c777407d800659b203dc00325b901e600192a880ef000c8b2407580061f4a035c00307d5019e0018aca80c7000c5b6406180062bda02cc0030bb9015e0018be280ab000c6024051800630da026c0030bc1012e0018bf48093000c2ef401d8f061e7c023801d00920164008800307da063c02585e10c5a1f1c635404b8ba258ec25e8379017d012626e804780060fa400e40458c6a01140c0813c808b388c0bd8e32805f000c1f4401d800600bcabc87830f3e080c00e849506821e343c5878717d6589cbdb85a8805f000c24a8341000a1e0c3cf8203005617843c6806d0a4a00c2015c79f00a602a439a83530c36)) (q (ReplayFast.packedGroup 5 0x1da00ac02d0022077c0ea91570b1a186a009c02d005e00445c481510026193c7e54013802600b4008801500a6005c5a18b450c1244bc59a4017802a014c0098017174a320c65f8b76802f0054029864f005a004400b8baf0c1244bc5cd40178022054402993651272453c0ff820516f100560168011002a2c5c59f8b0b088a2faa00ac64f005a00445c493651272453c0ff8b62802700b40088013002e014c32780150bf62cfc5d093651272453c0ff8b70802b005c327802d0022054c389801300a6005402f8e6917f61d244d64015805a00440a98014802f00b400881b502a6025c00ac02f1f39004e016801102a6004c3008045241e23848f793ad12864d945834013802602440168011175e06d4017808080270244016801100262d142f4805d07e62c3a009c091005a00440a98749002617a48b09341117a0f9a009c02d002200a45f5400f9366108c2b782a5001d002e00592ad1316005cb23802c8017004c005800d003e00642038014803333c400c801f8026023c26e800b080e004c3d0800d0a7a2b4c3e38095092a1a9c032804d010e28bc212802714c1005600a80108033484c00b401595da2bac6538ae28027484c009898b003201fc00c800b002600544c5800d00222b9c1e494ad15d1006e3e3862d008e00ca009c00b00c2005c37e86690016004c00d8aea8027004c00b401b8032002c2f48153036a2aa41ec8055103a05dc0ba808b01fa059200cc00b15d9005e005801515da002c575800d0d82002c57285e513462b9a00ac00b00c1004e95680108017002c15982c727820c3403a87a1001a576c00a8a19002629840298017015604a43e3818f01660a6c31b40138566002c18695db1432005416393c100ea003400980170021004e00582b3278201d43d0830d2bb6188400687c70026006403989b28033019414c8034802f576c9ed807d002e01947629656802f01f40cd832d02450056159800b061a576c16393c100ea003420493db00fa286403296571d8a06b2009c2c7061a469c334944e8017003400c82f70566002c20480130036005c69a80110f42125400a4017801a0bdc55782b300f234d420480110f8e1e841e283b7002e12b428386d51af24a144a088f52a762b140318abd0072057200bc409002e004200dc0130016102400887c70cd2005e026801e802b2afc2f4805a8027003400c800b081200443e382f70566004c192832b076a0cb424a8015002e01e455c8aab24da2afa00bc495065a0cac00881070a3231e4024804a802b003400c840900221f1c17b82b315822f6c60481070a3202942ff8c790a7a09e47684013801610241598019002a) (q (ReplayFast.packedGroup 4 0x1c03280930022049a004c003000206b40d4800b000e01ac05480650f3a28bc3e3955d001d00060008003014637cc005800700d602a4032879d005a1d5402c835d01e2007402681a50dba062c28386f7033e55c41b380af030e002427d4011a9ce2d0401a40078022001400180070f3a004c67993c10b69004e00580130eaa001c0218791002a028c3ce800b00261d5429f81052aba2d0427d80a900261e746f9806d145e0a9c747804d044a1bb200ac1a92aba001a008c005000e1e741aa4007802226cc02680070061004602c89b28013557401a4007800a001ca568003001a002c00480a919e614ac10a8bd517ae015c5c0923b086d002600680a30005001e047856a8007000c02c8d53000e4dc400884230b1a012a003c003002201640044003802a17542aa89e10006125400a8011006e025400d800480070054008818f0ba21e7c0038002802b005425b86ad0d4e0d743cf8011006e063c2c68223010e0b7c00b809b00324efc0024019897a1ae4353801300d60aacab88357008203ea00bc0b3092a4e7c01f4015802a03e4041401580f604aa009c02f012e00b40088013002a34cc0c08d54802b00b400880970166455c0098017002a163411f4017827600b48ab80970022005c01781de802f00bc009c097204a00b400881b50026) (ReplayFast.packedGroup 1 0x68075000a00040058007000601ac3ce802d035a00240078291054a1f1c283873901e20122007c009000600b43aa879d000206a42ce80a90146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33869 : (runProg 6 (evenMask 217) (s33869,get4 s33869 0) p33869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h77 h78 h80 h91 h96 h106 h111 h112 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33869 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R Z7425 u80 80),(R u1 Z5 1)⟩,⟨Z930,(R Z4578 u106 106),Z930,Z930⟩,⟨Z1572,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1572,Z1572⟩,⟨Z2417,(R Z6716 u80 80),Z2417,Z2417⟩⟩,⟨⟨(R u65 Z207 65),Z3596,Z7599,(R u65 Z207 65)⟩,⟨Z1100,(R Z5012 u106 106),Z1100,Z1100⟩,⟨(R u4 Z1834 4),(R (R Z5819 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2715 u120 120),Z6895,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z464,Z3803,(R Z7787 u46 46),Z464⟩,⟨(R Z1203 u32 32),Z5291,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1984,(R Z6156 u46 46),Z1984,Z1984⟩,⟨(R u117 Z2848 117),(R Z7080 u80 80),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z709,(R Z4314 u91 91),Z709,Z709⟩,⟨Z1396,(R (R Z5510 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2207,Z6410,Z2207,Z2207⟩,⟨(R u128 Z3090 128),Z7250,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R Z7448 u80 80),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z4714 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6760 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z281,Z3671,Z7652,Z281⟩,⟨Z1120,Z5044,Z1120,Z1120⟩,⟨(R u53 Z1874 53),Z5962,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),(R Z6930 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z532,Z3840,Z532,Z532⟩,⟨(R u57 Z1250 57),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2028 u111 111),(R (R Z6234 u77 77) u80 80),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2926 57),Z7128,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z725,(R Z4382 u106 106),Z725,Z725⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5552 u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2248,Z6486,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7299 u77 77) u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3531,(R (R Z7479 u46 46) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4956 u91 91) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1760 u106 106),Z5657,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2610,(R Z6788 u80 80),Z2610,Z2610⟩⟩,⟨⟨Z330,Z3719,Z7691,Z330⟩,⟨Z1146,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1146,Z1146⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R Z6979 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3877,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1312,Z5387,Z1312,Z1312⟩,⟨(R Z2079 u120 120),(R (R Z6278 u46 46) u77 77),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2949 57),(R Z7170 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z833,(R (R Z4435 u32 32) u96 96),Z833,Z833⟩,⟨(R Z1498 u77 77),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2316 u46 46),(R Z6554 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7353 u77 77),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3569,Z7540,(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1802,(R Z5758 u106 106),Z1802,Z1802⟩,⟨Z2668,Z6842,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z367 68),Z3762,Z7748,(R u68 Z367 68)⟩,⟨Z1174,Z5234,Z1174,Z1174⟩,⟨Z1963,(R Z6092 u111 111),Z1963,Z1963⟩,⟨Z2806,(R Z7057 u77 77),Z2806,Z2806⟩⟩,⟨⟨(R u14 Z654 14),Z4134,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1338,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1338,Z1338⟩,⟨Z2138,(R (R Z6334 u46 46) u80 80),Z2138,Z2138⟩,⟨(R u57 Z3002 57),(R Z7193 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z891,(R (R (R Z4454 u32 32) u96 96) u120 120),Z891,Z891⟩,⟨Z1535,(R (R Z5605 u32 32) u96 96),Z1535,Z1535⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6638 u46 46),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3331,(R (R (R Z7392 u46 46) u77 77) u111 111),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,(R (R Z7431 u80 80) u111 111),(R u1 Z14 1)⟩,⟨Z940,Z4604,Z940,Z940⟩,⟨Z1595,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1595,Z1595⟩,⟨Z2421,Z6736,Z2421,Z2421⟩⟩,⟨⟨(R Z225 u77 77),Z3632,(R (R Z7627 u46 46) u111 111),(R Z225 u77 77)⟩,⟨Z1104,(R Z5022 u112 112),Z1104,Z1104⟩,⟨(R u68 Z1848 68),Z5836,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R Z6902 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3823,(R Z7834 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨Z1211,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1211,Z1211⟩,⟨Z2000,(R Z6170 u77 77),Z2000,Z2000⟩,⟨Z2878,(R Z7091 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z713,(R (R (R Z4320 u32 32) u91 91) u96 96),Z713,Z713⟩,⟨Z1404,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1404,Z1404⟩,⟨Z2217,Z6425,Z2217,Z2217⟩,⟨(R u128 Z3095 128),Z7259,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7455 u80 80),Z35⟩,⟨(R u4 Z984 4),(R (R Z4924 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1700 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z6768 u77 77),Z2560,Z2560⟩⟩,⟨⟨Z303,Z3677,(R Z7657 u111 111),Z303⟩,⟨Z1124,(R (R Z5060 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u53 Z1891 53),Z5978,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2741 117),(R Z6940 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3859,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1271 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2033,(R Z6246 u77 77),Z2033,Z2033⟩,⟨(R u121 Z2932 121),(R Z7134 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z753 u77 77) u80 80) u111 111),(R (R Z4421 u32 32) u96 96),(R (R (R Z753 u77 77) u80 80) u111 111),(R (R (R Z753 u77 77) u80 80) u111 111)⟩,⟨Z1455,Z5563,Z1455,Z1455⟩,⟨Z2266,Z6514,Z2266,Z2266⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7304 u77 77) u80 80) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3539,(R (R Z7486 u80 80) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z4961 u91 91),Z1023,Z1023⟩,⟨(R Z1764 u106 106),(R Z5721 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,Z6794,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z335 4),Z3732,Z7695,(R u4 Z335 4)⟩,⟨Z1155,(R (R Z5124 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z1946 u46 46),(R Z6040 u77 77),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2759 53),(R Z6998 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3881,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1320,Z5407,Z1320,Z1320⟩,⟨Z2083,(R Z6286 u77 77),Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z7177 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4439 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u14 Z1506 14),(R (R Z5592 u32 32) u96 96),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2321,(R Z6586 u46 46),Z2321,Z2321⟩,⟨(R (R Z3263 u111 111) u123 123),(R (R Z7358 u46 46) u77 77),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3577,Z7567,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R (R Z4988 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1813,(R Z5776 u106 106),Z1813,Z1813⟩,⟨Z2672,Z6846,Z2672,Z2672⟩⟩,⟨⟨Z387,Z3778,Z7754,Z387⟩,⟨Z1178,(R (R Z5238 u32 32) u96 96),Z1178,Z1178⟩,⟨Z1967,(R Z6110 u80 80),Z1967,Z1967⟩,⟨(R u53 Z2810 53),(R (R Z7064 u46 46) u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4194 u91 91),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1346,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1346,Z1346⟩,⟨(R Z2157 u46 46),(R (R Z6340 u80 80) u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3012 57),(R (R Z7199 u80 80) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z899,(R (R Z4458 u32 32) u96 96),Z899,Z899⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5609 u32 32) u96 96) u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2405,(R Z6662 u111 111),Z2405,Z2405⟩,⟨Z3351,(R Z7405 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,(R Z7439 u80 80),(R u65 Z20 65)⟩,⟨Z956,Z4676,Z956,Z956⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2472,Z6742,Z2472,Z2472⟩⟩,⟨⟨Z251,Z3641,Z7643,Z251⟩,⟨Z1110,Z5030,Z1110,Z1110⟩,⟨(R u68 Z1857 68),(R (R Z5843 u112 112) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),(R Z6914 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z509,Z3829,Z509,Z509⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5327 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2009,Z6194,Z2009,Z2009⟩,⟨(R Z2883 u64 64),Z7109,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z717,(R Z4350 u91 91),Z717,Z717⟩,⟨(R Z1419 u32 32),(R (R Z5518 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6442,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R Z3102 u123 123),(R Z7279 u46 46),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3496,(R Z7462 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4939 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1729,(R (R Z5645 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2583,(R (R Z6775 u46 46) u77 77),Z2583,Z2583⟩⟩,⟨⟨Z315,Z3696,Z7673,Z315⟩,⟨Z1128,(R (R Z5102 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u117 Z1905 117),Z5994,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),Z6964,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3863,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1288,(R (R Z5350 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2050,(R Z6254 u77 77),Z2050,Z2050⟩,⟨(R u121 Z2941 121),(R Z7142 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z759 14),(R (R Z4425 u32 32) u96 96),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1472,Z5572,Z1472,Z1472⟩,⟨Z2278,(R Z6521 u111 111),Z2278,Z2278⟩,⟨(R u128 Z3197 128),(R Z7323 u77 77),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3546,Z7504,(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),Z4971,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1782,Z5731,Z1782,Z1782⟩,⟨Z2649,Z6819,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z345 4),Z3738,(R Z7720 u111 111),(R u4 Z345 4)⟩,⟨Z1161,(R Z5188 u120 120),Z1161,Z1161⟩,⟨(R Z1950 u46 46),Z6054,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2763 53),(R Z7024 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z602 14),Z3885,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1328,Z5417,Z1328,Z1328⟩,⟨(R u57 Z2093 57),(R Z6306 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2973 121),(R Z7182 u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z864,(R (R (R Z4444 u32 32) u96 96) u112 112),Z864,Z864⟩,⟨(R u14 Z1510 14),(R (R Z5596 u32 32) u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R Z2345 u77 77) u111 111),Z6602,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R (R Z7366 u46 46) u77 77),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3583,Z7576,(R u68 Z172 68)⟩,⟨Z1079,Z4994,Z1079,Z1079⟩,⟨Z1817,Z5795,Z1817,Z1817⟩,⟨Z2690,(R Z6870 u46 46),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z415 65),Z3786,(R Z7759 u46 46),(R u65 Z415 65)⟩,⟨Z1182,(R (R Z5242 u32 32) u96 96),Z1182,Z1182⟩,⟨Z1971,Z6126,Z1971,Z1971⟩,⟨(R u53 Z2820 53),(R Z7070 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4203 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1353,(R (R Z5474 u91 91) u112 112),Z1353,Z1353⟩,⟨(R Z2162 u46 46),Z6362,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3052,Z7229,Z3052,Z3052⟩⟩,⟨⟨Z911,(R (R Z4465 u32 32) u96 96),Z911,Z911⟩,⟨Z1564,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1564,Z1564⟩,⟨Z2409,(R Z6677 u111 111),Z2409,Z2409⟩,⟨Z3357,(R Z7415 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3430,(R Z7444 u80 80),(R u65 Z25 65)⟩,⟨(R Z968 u91 91),Z4692,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u1 Z1663 1),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6748 u77 77),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3647,Z7647,(R Z275 u78 78)⟩,⟨Z1116,(R Z5036 u112 112),Z1116,Z1116⟩,⟨(R u68 Z1863 68),(R Z5895 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2731 53),(R Z6923 u77 77),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z517,Z3833,Z517,Z517⟩,⟨(R u57 Z1239 57),(R Z5336 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2024 u111 111),(R Z6218 u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2918 57),Z7122,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z721,(R (R Z4370 u32 32) u96 96),Z721,Z721⟩,⟨(R (R Z1441 u91 91) u96 96),Z5534,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2242,Z6470,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7295 u77 77) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3503,(R (R Z7470 u46 46) u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4948 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1738,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1738,Z1738⟩,⟨Z2602,(R Z6782 u80 80),Z2602,Z2602⟩⟩,⟨⟨Z323,Z3712,(R Z7679 u111 111),Z323⟩,⟨Z1134,(R (R Z5116 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u117 Z1913 117),Z6010,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),Z6973,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3873,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1302,(R (R Z5375 u106 106) u112 112),Z1302,Z1302⟩,⟨Z2056,(R Z6266 u77 77),Z2056,Z2056⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7163 u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1484,(R Z5583 u120 120),Z1484,Z1484⟩,⟨(R Z2292 u106 106),Z6546,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3209,(R (R Z7340 u77 77) u111 111),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3563,(R Z7518 u46 46),(R u68 Z160 68)⟩,⟨Z1044,(R (R Z4980 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1793,Z5740,Z1793,Z1793⟩,⟨(R Z2663 u123 123),(R Z6826 u111 111),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u4 Z352 4),Z3758,Z7735,(R u4 Z352 4)⟩,⟨Z1166,(R (R Z5215 u91 91) u112 112),Z1166,Z1166⟩,⟨Z1957,Z6077,Z1957,Z1957⟩,⟨(R u117 Z2787 117),Z7042,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4069 u32 32) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1334,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1334,Z1334⟩,⟨(R u121 Z2125 121),(R Z6318 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),(R Z7189 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z885,(R (R Z4449 u32 32) u96 96),Z885,Z885⟩,⟨(R u14 Z1520 14),(R (R Z5600 u32 32) u96 96),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6618 u111 111),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3321,(R (R Z7384 u46 46) u77 77),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3591,Z7588,(R u1 Z176 1)⟩,⟨Z1093,Z5004,Z1093,Z1093⟩,⟨(R u4 Z1827 4),Z5804,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2706,(R Z6885 u77 77),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z428 65),Z3794,(R Z7766 u111 111),(R u65 Z428 65)⟩,⟨Z1189,(R (R Z5246 u32 32) u96 96),Z1189,Z1189⟩,⟨Z1975,Z6145,Z1975,Z1975⟩,⟨(R u117 Z2844 117),(R Z7076 u80 80),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z705,(R (R Z4261 u32 32) u96 96),Z705,Z705⟩,⟨Z1363,(R (R Z5493 u91 91) u112 112),Z1363,Z1363⟩,⟨Z2197,(R Z6390 u111 111),Z2197,Z2197⟩,⟨(R Z3075 u64 64),Z7243,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z916,(R Z4474 u106 106),Z916,Z916⟩,⟨Z1568,(R (R Z5617 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2413,(R (R Z6690 u46 46) u111 111),Z2413,Z2413⟩,⟨Z3380,(R (R Z7420 u80 80) u111 111),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R Z7428 u80 80),(R u1 Z7 1)⟩,⟨Z932,(R Z4596 u112 112),Z932,Z932⟩,⟨Z1573,(R (R Z5622 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2418,(R Z6732 u77 77),Z2418,Z2418⟩⟩,⟨⟨(R u65 Z208 65),Z3599,(R Z7601 u46 46),(R u65 Z208 65)⟩,⟨Z1101,(R (R Z5014 u106 106) u112 112),Z1101,Z1101⟩,⟨(R u4 Z1836 4),(R Z5822 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2716,(R Z6897 u46 46),Z2716,Z2716⟩⟩,⟨⟨Z469,Z3806,(R Z7788 u111 111),Z469⟩,⟨(R Z1207 u32 32),(R (R Z5294 u112 112) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1986,(R Z6157 u111 111),Z1986,Z1986⟩,⟨(R Z2857 u120 120),Z7085,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z710,(R (R (R Z4317 u32 32) u91 91) u96 96),Z710,Z710⟩,⟨Z1397,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1397,Z1397⟩,⟨Z2210,Z6414,Z2210,Z2210⟩,⟨(R u128 Z3091 128),Z7252,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,(R (R Z7449 u46 46) u80 80),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),Z4726,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1692 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6761 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z291,Z3672,Z7653,Z291⟩,⟨Z1121,Z5045,Z1121,Z1121⟩,⟨(R u53 Z1879 53),(R Z5966 u77 77),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),(R Z6934 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3841,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1253 57),(R (R Z5343 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2029 u111 111),(R (R Z6236 u77 77) u80 80),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2927 57),Z7131,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z728,Z4398,Z728,Z728⟩,⟨(R Z1446 u96 96),(R Z5555 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2249,Z6494,Z2249,Z2249⟩,⟨Z3158,(R (R Z7301 u77 77) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3534,(R (R Z7480 u80 80) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4957 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1761,(R Z5687 u112 112),Z1761,Z1761⟩,⟨Z2611,(R (R Z6789 u46 46) u80 80),Z2611,Z2611⟩⟩,⟨⟨Z332,Z3725,Z7692,Z332⟩,⟨Z1151,(R (R Z5121 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨(R u53 Z2756 53),Z6992,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3878,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1313,(R Z5390 u112 112),Z1313,Z1313⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z6280 u46 46) u77 77),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2950 57),(R (R Z7173 u77 77) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4436 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1499 u77 77),(R (R Z5589 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2318 u46 46),(R Z6556 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7354 u77 77),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3570,(R Z7542 u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R (R Z4985 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1803,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1803,Z1803⟩,⟨Z2669,Z6843,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z372 68),Z3763,Z7749,(R u68 Z372 68)⟩,⟨Z1175,(R (R Z5235 u32 32) u96 96),Z1175,Z1175⟩,⟨Z1964,Z6094,Z1964,Z1964⟩,⟨(R u53 Z2807 53),(R Z7058 u77 77),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4137 u32 32) u96 96),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1339,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1339,Z1339⟩,⟨Z2145,(R (R Z6336 u46 46) u80 80),Z2145,Z2145⟩,⟨(R u57 Z3003 57),(R Z7196 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z892,(R (R (R Z4455 u32 32) u96 96) u120 120),Z892,Z892⟩,⟨Z1544,(R (R Z5606 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2402,(R Z6642 u111 111),Z2402,Z2402⟩,⟨Z3337,(R (R Z7393 u46 46) u77 77),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R Z7434 u80 80),(R u1 Z15 1)⟩,⟨Z941,Z4612,Z941,Z941⟩,⟨Z1599,(R (R Z5626 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2459,Z6738,Z2459,Z2459⟩⟩,⟨⟨Z228,Z3633,Z7633,Z228⟩,⟨Z1105,Z5026,Z1105,Z1105⟩,⟨(R u68 Z1851 68),(R Z5838 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z6904,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3826,(R (R Z7837 u46 46) u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1229 u96 96),(R (R Z5320 u91 91) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2001,(R Z6174 u80 80),Z2001,Z2001⟩,⟨(R Z2880 u64 64),Z7095,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z714,(R Z4322 u91 91),Z714,Z714⟩,⟨Z1409,(R (R Z5515 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2219,(R Z6434 u46 46),Z2219,Z2219⟩,⟨(R u128 Z3096 128),(R Z7261 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3489,(R Z7456 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4928,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1703 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z6769 u77 77),Z2576,Z2576⟩⟩,⟨⟨Z304,Z3683,(R Z7663 u46 46),Z304⟩,⟨Z1125,(R (R Z5075 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1893,Z5982,Z1893,Z1893⟩,⟨(R u117 Z2742 117),(R (R Z6942 u46 46) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3860,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1279 121),(R (R Z5347 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2038,(R Z6249 u77 77),Z2038,Z2038⟩,⟨(R u121 Z2933 121),Z7135,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z754 u77 77) u80 80) u111 111),(R (R Z4422 u32 32) u96 96),(R (R (R Z754 u77 77) u80 80) u111 111),(R (R (R Z754 u77 77) u80 80) u111 111)⟩,⟨Z1469,Z5564,Z1469,Z1469⟩,⟨Z2267,Z6515,Z2267,Z2267⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7305 u77 77) u80 80),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3540,(R Z7497 u46 46),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R Z4964 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,Z5724,Z1765,Z1765⟩,⟨Z2634,(R Z6802 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z339 4),Z3733,Z7699,(R u4 Z339 4)⟩,⟨Z1157,(R (R Z5125 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1947,(R Z6042 u80 80),Z1947,Z1947⟩,⟨(R u53 Z2760 53),(R Z7005 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3882,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1322,Z5409,Z1322,Z1322⟩,⟨(R u57 Z2086 57),(R Z6294 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),(R Z7178 u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1507,(R (R Z5593 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2326,(R Z6588 u46 46),Z2326,Z2326⟩,⟨(R u128 Z3291 128),(R (R Z7359 u77 77) u111 111),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3579,Z7568,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R (R Z4989 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1814,(R Z5780 u106 106),Z1814,Z1814⟩,⟨Z2673,Z6850,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z389 1),Z3780,(R Z7755 u46 46),(R u1 Z389 1)⟩,⟨Z1179,(R (R Z5239 u32 32) u96 96),Z1179,Z1179⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R (R Z7065 u77 77) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z663 14),Z4198,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1347,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1347,Z1347⟩,⟨(R Z2158 u46 46),(R Z6342 u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3013 57),Z7221,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z901,(R (R Z4461 u32 32) u96 96),Z901,Z901⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2406,Z6666,Z2406,Z2406⟩,⟨Z3352,(R (R Z7407 u46 46) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R (R Z7440 u46 46) u80 80),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),Z4682,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1603 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6744 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z258,Z3642,Z7644,Z258⟩,⟨Z1113,(R Z5032 u120 120),Z1113,Z1113⟩,⟨(R u68 Z1859 68),(R Z5844 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2727 53),(R (R Z6917 u77 77) u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨(R (R Z1233 u96 96) u120 120),Z5331,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2010,Z6202,Z2010,Z2010⟩,⟨(R u57 Z2914 57),(R Z7114 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z718,(R (R Z4354 u91 91) u120 120),Z718,Z718⟩,⟨(R Z1420 u32 32),(R (R Z5519 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2239 u123 123),Z6454,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7280 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,(R (R Z7464 u46 46) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4940,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1734,(R (R Z5646 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2585,(R (R Z6776 u77 77) u111 111),Z2585,Z2585⟩⟩,⟨⟨Z316,Z3707,(R Z7674 u46 46),Z316⟩,⟨Z1129,Z5107,Z1129,Z1129⟩,⟨(R u117 Z1907 117),Z5998,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z6965,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3864,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1291,(R (R Z5351 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2052,(R Z6256 u77 77),Z2052,Z2052⟩,⟨(R u121 Z2942 121),(R Z7148 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z760 14),(R (R Z4426 u32 32) u96 96),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨Z1473,(R Z5573 u120 120),Z1473,Z1473⟩,⟨(R (R Z2289 u106 106) u112 112),Z6534,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u128 Z3198 128),(R (R Z7328 u46 46) u77 77),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3547,(R Z7508 u46 46),(R u4 Z155 4)⟩,⟨(R u53 Z1039 53),(R Z4972 u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1787,(R Z5732 u112 112),Z1787,Z1787⟩,⟨Z2658,Z6820,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z346 4),Z3739,(R Z7723 u46 46),(R u4 Z346 4)⟩,⟨Z1163,(R Z5193 u91 91),Z1163,Z1163⟩,⟨Z1951,Z6058,Z1951,Z1951⟩,⟨(R u117 Z2784 117),(R Z7027 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z603 14),Z3886,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1329,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1329,Z1329⟩,⟨(R u57 Z2095 57),(R Z6310 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2974 121),(R (R Z7184 u46 46) u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z873,(R (R Z4445 u32 32) u96 96),Z873,Z873⟩,⟨(R u14 Z1517 14),(R (R Z5597 u32 32) u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2346 u77 77),Z6606,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R (R Z7367 u77 77) u111 111),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3585,Z7582,(R u68 Z173 68)⟩,⟨Z1087,(R Z4995 u112 112),Z1087,Z1087⟩,⟨Z1818,(R Z5801 u112 112),Z1818,Z1818⟩,⟨Z2692,(R Z6874 u46 46),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z421 65),Z3787,(R Z7760 u111 111),(R u65 Z421 65)⟩,⟨Z1183,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1183,Z1183⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨(R u53 Z2821 53),(R Z7071 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z4206,(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨Z1355,(R Z5476 u91 91),Z1355,Z1355⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨Z3072,(R Z7234 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z913,(R (R Z4466 u32 32) u96 96),Z913,Z913⟩,⟨Z1565,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1565,Z1565⟩,⟨Z2410,(R Z6678 u111 111),Z2410,Z2410⟩,⟨Z3359,(R Z7416 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R Z7445 u80 80),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z4693 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z6749 u80 80),Z2507,Z2507⟩⟩,⟨⟨(R Z276 u78 78),Z3649,(R Z7648 u46 46),(R Z276 u78 78)⟩,⟨Z1117,(R (R Z5038 u112 112) u120 120),Z1117,Z1117⟩,⟨(R u68 Z1864 68),Z5903,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R Z6924 u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z518,Z3835,Z518,Z518⟩,⟨(R u57 Z1242 57),Z5339,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2025 u111 111),(R Z6220 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2920 57),Z7123,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z722,(R (R Z4371 u32 32) u96 96),Z722,Z722⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5535 u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2243,Z6473,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7296 u77 77) u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3505,(R (R Z7475 u46 46) u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z4951,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1741,(R (R Z5650 u32 32) u96 96),Z1741,Z1741⟩,⟨Z2607,(R Z6783 u80 80),Z2607,Z2607⟩⟩,⟨⟨Z327,Z3713,(R (R Z7682 u46 46) u111 111),Z327⟩,⟨Z1135,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨(R u117 Z1914 117),(R Z6014 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),Z6975,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3874,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1305,(R Z5379 u106 106),Z1305,Z1305⟩,⟨Z2060,(R Z6270 u77 77),Z2060,Z2060⟩,⟨Z2946,(R Z7164 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z773 14),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1495,Z5585,Z1495,Z1495⟩,⟨(R Z2293 u112 112),Z6549,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3211,(R Z7343 u77 77),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3564,Z7525,(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1796,Z5744,Z1796,Z1796⟩,⟨(R Z2665 u123 123),Z6829,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z353 4),Z3759,(R Z7738 u111 111),(R u4 Z353 4)⟩,⟨Z1167,(R Z5217 u91 91),Z1167,Z1167⟩,⟨Z1959,Z6078,Z1959,Z1959⟩,⟨(R u117 Z2788 117),(R Z7049 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z615,(R (R Z4070 u32 32) u96 96),Z615,Z615⟩,⟨Z1335,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1335,Z1335⟩,⟨(R u121 Z2126 121),(R Z6322 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2981 121),(R Z7190 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z887,(R (R Z4450 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1522 u32 32),(R (R (R Z5601 u32 32) u96 96) u112 112),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6622,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3323,(R (R Z7385 u77 77) u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3593,Z7591,(R u1 Z180 1)⟩,⟨Z1097,(R Z5005 u112 112),Z1097,Z1097⟩,⟨(R u4 Z1828 4),(R Z5807 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2707,(R Z6886 u80 80),Z2707,Z2707⟩⟩,⟨⟨(R Z436 u77 77),Z3799,(R Z7778 u46 46),(R Z436 u77 77)⟩,⟨Z1192,Z5247,Z1192,Z1192⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨(R u117 Z2845 117),(R Z7077 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z706,(R (R Z4262 u32 32) u96 96),Z706,Z706⟩,⟨Z1364,(R Z5494 u91 91),Z1364,Z1364⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨Z3076,(R Z7244 u46 46),Z3076,Z3076⟩⟩,⟨⟨Z917,Z4506,Z917,Z917⟩,⟨Z1569,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1569,Z1569⟩,⟨Z2414,(R (R Z6692 u46 46) u111 111),Z2414,Z2414⟩,⟨Z3382,(R Z7421 u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z7429 u80 80),(R u1 Z12 1)⟩,⟨Z935,Z4600,Z935,Z935⟩,⟨Z1593,(R (R Z5623 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2419,(R Z6733 u80 80),Z2419,Z2419⟩⟩,⟨⟨(R u65 Z213 65),Z3613,(R Z7608 u46 46),(R u65 Z213 65)⟩,⟨Z1102,(R Z5018 u106 106),Z1102,Z1102⟩,⟨(R u4 Z1837 4),Z5823,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2717 u120 120),(R Z6898 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3808,(R Z7792 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1208 u32 32),(R Z5297 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1995,(R Z6158 u111 111),Z1995,Z1995⟩,⟨Z2869,Z7087,Z2869,Z2869⟩⟩,⟨⟨Z711,(R (R (R Z4318 u32 32) u91 91) u96 96),Z711,Z711⟩,⟨Z1398,(R (R Z5512 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨Z3092,(R Z7253 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,(R (R Z7450 u80 80) u111 111),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z4908 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1694 65),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6764 u77 77) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z301,Z3674,Z7655,Z301⟩,⟨Z1122,Z5048,Z1122,Z1122⟩,⟨(R u53 Z1885 53),(R Z5970 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),(R Z6936 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z541,Z3854,Z541,Z541⟩,⟨(R u121 Z1268 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,(R Z6238 u77 77),Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z7132,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z748,(R Z4406 u120 120),Z748,Z748⟩,⟨Z1447,(R Z5559 u112 112),Z1447,Z1447⟩,⟨Z2254,Z6502,Z2254,Z2254⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7302 u77 77) u80 80),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3536,(R (R (R Z7483 u46 46) u80 80) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4959 u91 91) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1762 u106 106),Z5717,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,(R (R Z6790 u80 80) u111 111),Z2613,Z2613⟩⟩,⟨⟨Z333,Z3727,(R Z7693 u46 46),Z333⟩,⟨Z1153,(R (R Z5122 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1937,Z6034,Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6995,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3879,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1315,(R Z5402 u112 112),Z1315,Z1315⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z6282 u77 77) u111 111),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2951 57),(R Z7175 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4437 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1500,(R (R Z5590 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2319 u46 46),(R Z6558 u111 111),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3237,(R Z7356 u77 77),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3572,(R Z7553 u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R (R Z4986 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1805,(R (R Z5773 u106 106) u112 112),Z1805,Z1805⟩,⟨Z2670,(R Z6844 u46 46),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z373 68),Z3775,(R Z7750 u46 46),(R u68 Z373 68)⟩,⟨Z1176,(R (R Z5236 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1965,Z6102,Z1965,Z1965⟩,⟨(R u53 Z2808 53),(R Z7059 u77 77),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4138 u32 32) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1340,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1340,Z1340⟩,⟨Z2150,(R (R Z6337 u80 80) u111 111),Z2150,Z2150⟩,⟨(R u57 Z3010 57),(R Z7197 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z895,(R (R (R Z4456 u32 32) u96 96) u120 120),Z895,Z895⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2403,Z6654,Z2403,Z2403⟩,⟨Z3339,(R (R Z7395 u77 77) u111 111),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,(R Z7435 u80 80),(R u1 Z16 1)⟩,⟨Z942,(R Z4651 u112 112),Z942,Z942⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5627 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2461,Z6739,Z2461,Z2461⟩⟩,⟨⟨(R u14 Z236 14),Z3637,(R Z7640 u111 111),(R u14 Z236 14)⟩,⟨Z1107,Z5028,Z1107,Z1107⟩,⟨(R u68 Z1853 68),(R (R Z5839 u112 112) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z6907,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z493,Z3827,(R (R Z7843 u46 46) u111 111),Z493⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5325 u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2004,Z6178,Z2004,Z2004⟩,⟨(R Z2881 u64 64),Z7107,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z715,(R (R Z4330 u91 91) u106 106),Z715,Z715⟩,⟨(R Z1415 u32 32),(R (R Z5516 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2224,(R Z6436 u46 46),Z2224,Z2224⟩,⟨(R u128 Z3097 128),(R Z7262 u111 111),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3491,(R (R Z7457 u46 46) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z4937 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1706,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1706,Z1706⟩,⟨Z2581,(R Z6773 u77 77),Z2581,Z2581⟩⟩,⟨⟨Z306,Z3684,Z7667,Z306⟩,⟨Z1126,(R Z5084 u120 120),Z1126,Z1126⟩,⟨(R u117 Z1900 117),Z5986,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),(R (R Z6943 u80 80) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,Z3861,Z546,Z546⟩,⟨(R u121 Z1280 121),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,(R Z6250 u77 77),Z2044,Z2044⟩,⟨(R u121 Z2934 121),Z7139,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z755 u77 77) u80 80) u111 111),(R (R Z4423 u32 32) u96 96),(R (R (R Z755 u77 77) u80 80) u111 111),(R (R (R Z755 u77 77) u80 80) u111 111)⟩,⟨Z1470,(R (R Z5568 u112 112) u120 120),Z1470,Z1470⟩,⟨Z2268,(R Z6518 u46 46),Z2268,Z2268⟩,⟨(R Z3183 u46 46),(R Z7314 u77 77),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3543,Z7502,(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R (R Z4966 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1770,(R Z5725 u112 112),Z1770,Z1770⟩,⟨Z2635,Z6806,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z340 4),Z3735,(R Z7701 u46 46),(R u4 Z340 4)⟩,⟨Z1158,(R (R Z5126 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z1948 u46 46),Z6046,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2761 53),(R Z7006 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3883,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1325,Z5411,Z1325,Z1325⟩,⟨(R u57 Z2089 57),(R Z6298 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),(R Z7179 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u14 Z1508 14),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R Z2342 u111 111),(R Z6589 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u128 (R (R Z3312 u96 96) u120 120) 128),(R Z7360 u77 77),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3581,Z7570,(R u68 Z170 68)⟩,⟨Z1070,(R (R Z4990 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1815,(R Z5789 u112 112),Z1815,Z1815⟩,⟨Z2677,(R Z6852 u46 46),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z396 1),Z3782,(R Z7756 u111 111),(R u1 Z396 1)⟩,⟨Z1180,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1180,Z1180⟩,⟨Z1969,Z6118,Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R Z7066 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4201 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1349,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1349,Z1349⟩,⟨(R Z2159 u46 46),Z6350,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3014 57),(R Z7223 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z903,(R (R Z4462 u32 32) u96 96),Z903,Z903⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5611 u32 32) u96 96) u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2407,(R Z6673 u46 46),Z2407,Z2407⟩,⟨Z3353,(R Z7412 u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R (R Z7441 u80 80) u111 111),(R u65 Z22 65)⟩,⟨Z966,Z4686,Z966,Z966⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5631 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6745 u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z264,Z3644,Z7645,Z264⟩,⟨Z1114,Z5033,Z1114,Z1114⟩,⟨(R u68 Z1860 68),(R Z5853 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),(R Z6920 u77 77),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z514,Z3831,Z514,Z514⟩,⟨(R (R Z1234 u96 96) u120 120),Z5332,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2013,Z6206,Z2013,Z2013⟩,⟨(R u57 Z2916 57),(R Z7115 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z719,(R Z4358 u91 91),Z719,Z719⟩,⟨Z1435,(R (R Z5520 u32 32) u96 96),Z1435,Z1435⟩,⟨(R (R Z2240 u111 111) u123 123),Z6456,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7287 u46 46) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,(R Z7466 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z4943,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1735,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1735,Z1735⟩,⟨Z2600,(R Z6780 u80 80),Z2600,Z2600⟩⟩,⟨⟨Z317,Z3708,(R Z7675 u111 111),Z317⟩,⟨Z1130,(R Z5111 u120 120),Z1130,Z1130⟩,⟨(R u117 Z1909 117),Z6002,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),(R Z6967 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3866,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1299,(R Z5366 u112 112),Z1299,Z1299⟩,⟨Z2053,(R Z6258 u77 77),Z2053,Z2053⟩,⟨(R u121 Z2943 121),(R Z7159 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z762 14),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1474,Z5574,Z1474,Z1474⟩,⟨(R (R Z2290 u106 106) u112 112),Z6538,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u128 Z3199 128),(R Z7333 u77 77),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3548,Z7510,(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),Z4976,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1788,(R (R Z5734 u112 112) u120 120),Z1788,Z1788⟩,⟨(R Z2660 u123 123),Z6823,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z347 4),Z3741,(R Z7724 u111 111),(R u4 Z347 4)⟩,⟨Z1164,(R (R Z5195 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1954,Z6062,Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R (R Z7031 u46 46) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z3922 u32 32) u96 96),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1330,(R (R Z5424 u91 91) u112 112),Z1330,Z1330⟩,⟨(R u121 Z2121 121),(R Z6312 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2976 121),(R (R Z7185 u77 77) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z879,(R (R Z4446 u32 32) u96 96),Z879,Z879⟩,⟨Z1518,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1518,Z1518⟩,⟨(R (R Z2347 u77 77) u111 111),Z6610,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3317,(R (R Z7373 u46 46) u77 77),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3586,(R Z7584 u46 46),(R u68 Z174 68)⟩,⟨Z1088,(R Z4998 u120 120),Z1088,Z1088⟩,⟨(R u4 Z1822 4),Z5802,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,(R (R Z6878 u46 46) u111 111),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z422 65),Z3789,(R (R Z7763 u46 46) u111 111),(R u65 Z422 65)⟩,⟨Z1185,(R (R Z5244 u32 32) u96 96),Z1185,Z1185⟩,⟨Z1973,Z6138,Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R Z7072 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4214 u106 106),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1358,(R Z5478 u91 91),Z1358,Z1358⟩,⟨Z2194,Z6374,Z2194,Z2194⟩,⟨(R Z3073 u64 64),(R Z7235 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z914,(R (R Z4467 u32 32) u96 96),Z914,Z914⟩,⟨Z1566,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1566,Z1566⟩,⟨Z2411,(R Z6679 u111 111),Z2411,Z2411⟩,⟨Z3373,(R Z7417 u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3458,(R Z7446 u80 80),(R u65 Z29 65)⟩,⟨Z970,(R Z4694 u120 120),Z970,Z970⟩,⟨(R u1 Z1668 1),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6751,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z279 u78 78),Z3651,(R Z7649 u111 111),(R Z279 u78 78)⟩,⟨Z1118,(R Z5041 u112 112),Z1118,Z1118⟩,⟨Z1865,Z5954,Z1865,Z1865⟩,⟨(R u53 Z2735 53),(R (R Z6928 u46 46) u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z523,Z3837,Z523,Z523⟩,⟨(R u57 Z1244 57),(R (R Z5340 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2026,(R Z6222 u111 111),Z2026,Z2026⟩,⟨(R u57 Z2921 57),(R Z7124 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z723,(R (R Z4372 u32 32) u96 96),Z723,Z723⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5538 u120 120),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2245,(R Z6478 u46 46),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7297 u77 77) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3517,(R (R Z7476 u80 80) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1744,(R (R Z5651 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2608,(R Z6784 u80 80),Z2608,Z2608⟩⟩,⟨⟨Z328,Z3716,(R Z7683 u46 46),Z328⟩,⟨Z1137,(R (R Z5118 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u117 Z1917 117),(R Z6016 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,Z6976,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z563 4),Z3875,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1310,Z5382,Z1310,Z1310⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6273 u77 77),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2947 57),(R (R Z7167 u46 46) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4433 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1496 u77 77),Z5586,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6550,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3232 u64 64),(R (R Z7349 u46 46) u77 77),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3566,(R Z7528 u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),(R (R Z4982 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1797,(R Z5755 u106 106),Z1797,Z1797⟩,⟨Z2666,(R Z6835 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z361 68),Z3760,Z7743,(R u68 Z361 68)⟩,⟨Z1169,(R (R Z5222 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1961,Z6082,Z1961,Z1961⟩,⟨(R u117 Z2789 117),(R (R Z7053 u77 77) u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z619,(R (R Z4071 u32 32) u96 96),Z619,Z619⟩,⟨Z1336,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1336,Z1336⟩,⟨(R u121 Z2128 121),(R Z6326 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3000 57),(R Z7191 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z888,(R (R Z4451 u32 32) u96 96),Z888,Z888⟩,⟨Z1531,(R (R Z5602 u32 32) u96 96),Z1531,Z1531⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6630,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3325,(R (R Z7388 u46 46) u77 77),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3594,(R Z7593 u46 46),(R u1 Z186 1)⟩,⟨Z1098,(R Z5008 u120 120),Z1098,Z1098⟩,⟨(R u4 Z1831 4),Z5808,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2713 u120 120),Z6889,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z440,Z3800,Z7782,Z440⟩,⟨Z1195,(R Z5251 u112 112),Z1195,Z1195⟩,⟨Z1977,Z6150,Z1977,Z1977⟩,⟨(R u117 Z2846 117),(R (R Z7078 u46 46) u80 80),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z707,(R Z4274 u106 106),Z707,Z707⟩,⟨Z1367,(R Z5500 u91 91),Z1367,Z1367⟩,⟨Z2202,Z6402,Z2202,Z2202⟩,⟨(R Z3078 u64 64),(R Z7245 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z926,(R Z4566 u106 106),Z926,Z926⟩,⟨Z1570,(R (R Z5619 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2415,(R Z6694 u46 46),Z2415,Z2415⟩,⟨Z3384,(R Z7423 u80 80),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R (R Z7430 u46 46) u80 80),(R u1 Z13 1)⟩,⟨Z938,Z4602,Z938,Z938⟩,⟨Z1594,(R (R Z5624 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2420,Z6734,Z2420,Z2420⟩⟩,⟨⟨(R u65 Z214 65),Z3620,(R Z7619 u46 46),(R u65 Z214 65)⟩,⟨Z1103,Z5021,Z1103,Z1103⟩,⟨(R u4 Z1838 4),Z5825,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2718 u120 120),(R Z6901 u77 77),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R Z490 u106 106),Z3809,(R Z7833 u46 46),(R Z490 u106 106)⟩,⟨Z1209,(R Z5313 u91 91),Z1209,Z1209⟩,⟨Z1998,Z6162,Z1998,Z1998⟩,⟨Z2871,Z7089,Z2871,Z2871⟩⟩,⟨⟨Z712,(R (R (R Z4319 u32 32) u91 91) u96 96),Z712,Z712⟩,⟨Z1403,(R (R Z5513 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2213,Z6422,Z2213,Z2213⟩,⟨Z3093,(R Z7254 u111 111),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3486,(R Z7451 u80 80),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z4921,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1698 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6767 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z302,Z3675,(R Z7656 u46 46),Z302⟩,⟨Z1123,Z5055,Z1123,Z1123⟩,⟨(R u53 Z1888 53),Z5974,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2740 117),(R Z6937 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3858,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1270 121),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2032,(R Z6242 u77 77),Z2032,Z2032⟩,⟨(R u57 Z2929 57),(R Z7133 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z752 u77 77) u80 80),Z4410,(R (R Z752 u77 77) u80 80),(R (R Z752 u77 77) u80 80)⟩,⟨Z1450,(R Z5562 u120 120),Z1450,Z1450⟩,⟨Z2264,Z6513,Z2264,Z2264⟩,⟨(R Z3180 u64 64),(R (R (R Z7303 u46 46) u77 77) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3538,(R (R Z7484 u46 46) u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,(R Z4960 u91 91),Z1018,Z1018⟩,⟨(R Z1763 u106 106),(R Z5718 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2622,(R Z6791 u80 80),Z2622,Z2622⟩⟩,⟨⟨Z334,Z3729,(R Z7694 u111 111),Z334⟩,⟨Z1154,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1154,Z1154⟩,⟨(R Z1945 u46 46),(R Z6038 u77 77),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2758 53),Z6996,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3880,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1316,Z5405,Z1316,Z1316⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z6284 u77 77) u111 111),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2952 57),(R Z7176 u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4438 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1505,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1505,Z1505⟩,⟨(R Z2320 u46 46),Z6562,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3246 128),(R Z7357 u77 77),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3575,(R (R Z7561 u46 46) u111 111),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1808,(R (R Z5775 u106 106) u120 120),Z1808,Z1808⟩,⟨Z2671,(R Z6845 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z379 68),Z3776,(R Z7751 u111 111),(R u68 Z379 68)⟩,⟨Z1177,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1177,Z1177⟩,⟨Z1966,(R Z6106 u77 77),Z1966,Z1966⟩,⟨(R u53 Z2809 53),(R Z7062 u77 77),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z658 14),Z4166,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1342,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1342,Z1342⟩,⟨Z2151,(R (R Z6338 u80 80) u111 111),Z2151,Z2151⟩,⟨(R u57 Z3011 57),(R (R Z7198 u46 46) u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z897,(R (R Z4457 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1548 u96 96),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2404,(R Z6658 u46 46),Z2404,Z2404⟩,⟨Z3341,(R Z7400 u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R Z7438 u80 80),(R u1 Z18 1)⟩,⟨Z947,Z4674,Z947,Z947⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5628 u32 32) u96 96) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2463,Z6740,Z2463,Z2463⟩⟩,⟨⟨(R u14 Z248 14),Z3639,Z7641,(R u14 Z248 14)⟩,⟨Z1108,(R Z5029 u112 112),Z1108,Z1108⟩,⟨(R u68 Z1854 68),(R Z5840 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),Z6908,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z503,Z3828,Z503,Z503⟩,⟨(R Z1231 u120 120),(R Z5326 u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2007,Z6182,Z2007,Z2007⟩,⟨Z2882,Z7108,Z2882,Z2882⟩⟩,⟨⟨Z716,(R Z4346 u91 91),Z716,Z716⟩,⟨Z1418,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1418,Z1418⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6438 u111 111),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3098,(R Z7268 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,(R (R Z7458 u80 80) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4938,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1712,(R (R Z5644 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2582,(R Z6774 u77 77),Z2582,Z2582⟩⟩,⟨⟨Z309,Z3691,(R Z7670 u111 111),Z309⟩,⟨Z1127,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1127,Z1127⟩,⟨(R u117 Z1903 117),Z5990,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z6961,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3862,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1282 u91 91),(R (R Z5349 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2047,(R Z6253 u77 77),Z2047,Z2047⟩,⟨(R u121 Z2940 121),(R Z7141 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4424 u32 32) u96 96),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1471,(R Z5571 u112 112),Z1471,Z1471⟩,⟨Z2276,(R Z6520 u46 46),Z2276,Z2276⟩,⟨(R u128 Z3196 128),(R (R Z7316 u46 46) u77 77),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3545,Z7503,(R u4 Z153 4)⟩,⟨(R u53 Z1036 53),Z4968,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1777,(R Z5728 u120 120),Z1777,Z1777⟩,⟨Z2639,Z6809,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3737,(R Z7719 u46 46),(R u4 Z341 4)⟩,⟨Z1160,(R Z5131 u112 112),Z1160,Z1160⟩,⟨(R Z1949 u46 46),Z6050,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2762 53),(R Z7023 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z595 u80 80),Z3884,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1326,(R Z5412 u120 120),Z1326,Z1326⟩,⟨(R u57 Z2091 57),(R Z6302 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2956 57),(R Z7180 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z859,(R (R (R Z4443 u32 32) u96 96) u112 112),Z859,Z859⟩,⟨Z1509,(R (R Z5595 u32 32) u96 96),Z1509,Z1509⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6590 u111 111),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R Z7364 u77 77),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3582,(R Z7574 u46 46),(R u68 Z171 68)⟩,⟨Z1076,Z4991,Z1076,Z1076⟩,⟨Z1816,(R Z5792 u120 120),Z1816,Z1816⟩,⟨Z2678,(R Z6865 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z398 1),Z3784,Z7757,(R u1 Z398 1)⟩,⟨Z1181,(R (R Z5241 u32 32) u96 96),Z1181,Z1181⟩,⟨Z1970,Z6122,Z1970,Z1970⟩,⟨(R u53 Z2819 53),(R Z7069 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4202 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1352,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1352,Z1352⟩,⟨(R Z2161 u46 46),Z6358,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3015 57),Z7228,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z908,(R (R Z4464 u32 32) u96 96),Z908,Z908⟩,⟨Z1553,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨Z2408,(R Z6674 u46 46),Z2408,Z2408⟩,⟨Z3355,(R Z7414 u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3428,(R Z7442 u80 80),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),Z4690,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1659,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),Z6746,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3645,Z7646,Z270⟩,⟨Z1115,Z5035,Z1115,Z1115⟩,⟨(R u68 Z1862 68),Z5854,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),(R Z6922 u77 77),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z515,Z3832,Z515,Z515⟩,⟨Z1235,(R Z5333 u112 112),Z1235,Z1235⟩,⟨Z2022,Z6214,Z2022,Z2022⟩,⟨(R u57 Z2917 57),Z7118,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z720,(R (R Z4369 u32 32) u96 96),Z720,Z720⟩,⟨Z1436,(R Z5528 u120 120),Z1436,Z1436⟩,⟨(R (R Z2241 u111 111) u123 123),Z6458,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7290 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,(R Z7468 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z4944,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1736,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1736,Z1736⟩,⟨Z2601,(R Z6781 u80 80),Z2601,Z2601⟩⟩,⟨⟨Z322,Z3710,(R Z7678 u46 46),Z322⟩,⟨Z1132,(R (R Z5115 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u117 Z1911 117),Z6006,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2750 117),Z6972,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3868,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1300,(R Z5373 u106 106),Z1300,Z1300⟩,⟨Z2055,(R Z6262 u77 77),Z2055,Z2055⟩,⟨(R u121 Z2944 121),(R Z7160 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z765,(R (R (R Z4430 u32 32) u96 96) u106 106),Z765,Z765⟩,⟨Z1475,(R Z5582 u120 120),Z1475,Z1475⟩,⟨(R (R Z2291 u106 106) u112 112),Z6542,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u128 Z3200 128),(R (R Z7339 u46 46) u77 77),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3550,Z7516,(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R (R Z4979 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1789,(R Z5737 u112 112),Z1789,Z1789⟩,⟨(R Z2661 u123 123),(R Z6825 u46 46),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z351 4),Z3756,(R Z7730 u111 111),(R u4 Z351 4)⟩,⟨Z1165,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1165,Z1165⟩,⟨Z1955,Z6074,Z1955,Z1955⟩,⟨(R u117 Z2786 117),(R Z7038 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z3923 u32 32) u96 96),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1331,(R (R Z5427 u91 91) u120 120),Z1331,Z1331⟩,⟨(R u121 Z2123 121),(R Z6314 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),(R Z7186 u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z882,(R (R Z4447 u32 32) u96 96),Z882,Z882⟩,⟨(R u14 Z1519 14),(R (R Z5599 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2382,(R Z6614 u46 46),Z2382,Z2382⟩,⟨Z3319,(R (R Z7379 u46 46) u77 77),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z175,Z3589,Z7586,Z175⟩,⟨Z1090,Z5001,Z1090,Z1090⟩,⟨(R u4 Z1825 4),(R Z5803 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2700,(R Z6879 u46 46),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z427 65),Z3792,(R Z7764 u46 46),(R u65 Z427 65)⟩,⟨Z1186,(R (R Z5245 u32 32) u96 96),Z1186,Z1186⟩,⟨Z1974,Z6142,Z1974,Z1974⟩,⟨(R u117 Z2843 117),(R Z7073 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z4254 u91 91),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1359,(R (R Z5481 u91 91) u112 112),Z1359,Z1359⟩,⟨Z2196,(R Z6386 u46 46),Z2196,Z2196⟩,⟨(R Z3074 u64 64),Z7242,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z915,(R (R Z4468 u32 32) u96 96),Z915,Z915⟩,⟨Z1567,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1567,Z1567⟩,⟨Z2412,Z6682,Z2412,Z2412⟩,⟨Z3375,(R (R Z7419 u46 46) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3465,(R Z7447 u80 80),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),Z4702,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1674 1),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6755,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z280 u78 78),Z3665,Z7650,(R Z280 u78 78)⟩,⟨Z1119,Z5042,Z1119,Z1119⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u53 Z2736 53),(R (R Z6929 u77 77) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z526,Z3839,Z526,Z526⟩,⟨(R u57 Z1248 57),(R (R Z5341 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2027 u111 111),Z6226,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2922 57),Z7126,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨(R Z1444 u91 91),(R (R Z5547 u106 106) u120 120),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2247,(R Z6480 u46 46),Z2247,Z2247⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7298 u77 77) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3527,(R Z7477 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4955 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1750,(R (R Z5652 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2609,(R Z6787 u80 80),Z2609,Z2609⟩⟩,⟨⟨Z329,Z3718,(R Z7685 u111 111),Z329⟩,⟨Z1138,(R (R Z5119 u32 32) u96 96),Z1138,Z1138⟩,⟨Z1919,(R Z6018 u111 111),Z1919,Z1919⟩,⟨(R u53 Z2754 53),(R Z6978 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3876,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1311,(R Z5383 u112 112),Z1311,Z1311⟩,⟨(R Z2078 u112 112),(R Z6274 u77 77),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2948 57),(R Z7168 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4434 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1497 u77 77),(R (R Z5587 u32 32) u96 96),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2295,Z6551,Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R (R Z7350 u77 77) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3568,Z7529,(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R (R Z4983 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1799,(R Z5756 u106 106),Z1799,Z1799⟩,⟨Z2667,Z6839,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z366 68),Z3761,(R Z7744 u46 46),(R u68 Z366 68)⟩,⟨Z1172,(R Z5228 u112 112),Z1172,Z1172⟩,⟨Z1962,(R Z6086 u46 46),Z1962,Z1962⟩,⟨(R Z2805 u120 120),(R Z7056 u77 77),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4072 u32 32) u96 96),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1337,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1337,Z1337⟩,⟨(R Z2131 u106 106),(R Z6330 u80 80),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3001 57),(R Z7192 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z890,(R (R (R Z4453 u32 32) u96 96) u120 120),Z890,Z890⟩,⟨Z1533,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1533,Z1533⟩,⟨(R (R Z2398 u78 78) u112 112),Z6634,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3327,(R (R Z7389 u77 77) u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3595,Z7595,(R u65 Z202 65)⟩,⟨Z1099,Z5011,Z1099,Z1099⟩,⟨(R u4 Z1833 4),(R Z5817 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2714 u120 120),Z6891,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u14 Z459 14),Z3801,(R Z7784 u111 111),(R u14 Z459 14)⟩,⟨Z1198,(R Z5261 u112 112),Z1198,Z1198⟩,⟨Z1982,(R Z6154 u46 46),Z1982,Z1982⟩,⟨(R u117 Z2847 117),(R (R Z7079 u80 80) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z708,Z4309,Z708,Z708⟩,⟨Z1394,(R (R Z5509 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2204,Z6406,Z2204,Z2204⟩,⟨(R u128 Z3089 128),Z7248,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z928,(R (R Z4574 u106 106) u120 120),Z928,Z928⟩,⟨Z1571,(R (R Z5620 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2416,(R Z6702 u111 111),Z2416,Z2416⟩,⟨Z3385,(R Z7424 u80 80),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33869 ok33869)
