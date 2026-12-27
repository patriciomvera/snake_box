import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28929 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 113258623828046) (lf 155659) (lf 155659)) (node (lf 12819243175) (lf 9371981911925203976236) (lf 12819243175) (lf 12819243175)) (node (lf 1728595) (lf 124809066578008) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 972891881338503248) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835723) (lf 927840484519739420) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228177943) (lf 102262635135034) (lf 4228177943) (lf 4228177943)) (node (lf 53332555767885) (lf 140753059471464) (lf 53332555767885) (lf 53332555767885)) (lf 3162371)) (node (node (lf 5973155865) (lf 1135039055815114780) (lf 5973155865) (lf 5973155865)) (node (lf 175926021652528) (lf 1135019264605880396) (lf 175926021652528) (lf 175926021652528)) (node (lf 66527500754985) (lf 1153035863748902932) (lf 66527500754985) (lf 66527500754985)) (lf 3391821)) (node (node (lf 8412526037914533249156) (lf 117655797940254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 1144031961552978006) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 936853186835775550) (lf 17114734831) (lf 17114734831)) (lf 3383707))) (node (node (node (lf 565253) (lf 1035945571099918422) (lf 565253) (lf 565253)) (node (lf 1450033) (lf 7896134304032744914996) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 124807187578918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13872496543863466164312) (lf 1153042464039993412) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957261) (lf 1035930175722176540) (lf 5435957261) (lf 5435957261)) (node (lf 12416614552) (lf 1026922977675739194) (lf 12416614552) (lf 12416614552)) (node (lf 53332689936415) (lf 140748226920460) (lf 53332689936415) (lf 53332689936415)) (lf 3178773)) (node (node (lf 12550627475) (lf 837768490630152222) (lf 12550627475) (lf 12550627475)) (node (lf 8412634141899923931268) (lf 1135020364117311566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 990895282181603350) (lf 893003) (lf 893003)) (lf 3375457)) (node (node (lf 11879653543) (lf 1144040757645852702) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 1135032458745413732) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507191877809) (lf 120957017243740) (lf 132507191877809) (lf 132507191877809)) (lf 117653515780101))) (node (node (node (lf 1384583) (lf 1135039056419192944) (lf 1384583) (lf 1384583)) (node (lf 12148170915) (lf 1144013269855109172) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 140749837197368) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304224719037)) (node (node (lf 10403094675) (lf 1026933971449659420) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 927853681478058060) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 720657313769357326) (lf 843875) (lf 843875)) (lf 3162407)) (node (node (lf 34636696838159) (lf 1080966172666970142) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466157489704943750) (lf 126450683084884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 103365100175396) (lf 1859755) (lf 1859755)) (lf 3506539)) (node (node (lf 11611234467) (lf 837764096744439852) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465358) (lf 1022425976460066828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958515) (lf 990895283926433840) (lf 958515) (lf 958515)) (lf 1080958477495304236))) (node (node (node (lf 9597722763) (lf 131948911771676) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 8855355991966666555450) (lf 134702859493557) (lf 134702859493557)) (node (lf 103972048137830297449857048) (lf 1022431477910601798) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 14093884496544365527102)) (node (node (lf 98966046916740) (lf 1135024762163740700) (lf 98966046916740) (lf 98966046916740)) (node (lf 516155) (lf 1035940071327137868) (lf 516155) (lf 516155)) (node (lf 9003074083391570215076) (lf 720660612706942996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473719)) (node (node (lf 11208532131) (lf 1080977167783411742) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 138546787582036) (lf 15638077641) (lf 15638077641)) (node (lf 16175177933) (lf 140749300826160) (lf 16175177933) (lf 16175177933)) (lf 3408249)) (node (node (lf 103915728511147) (lf 8412679162496524402732) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412361) (lf 1022425977131155478) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 8117450199120411656248) (lf 1728691) (lf 1728691)) (lf 963872583764852794)))) (node (node (node (node (lf 1335429) (lf 113258624122958) (lf 1335429) (lf 1335429)) (node (lf 16040468623) (lf 1144008871808794668) (lf 16040468623) (lf 16040468623)) (node (lf 14430134419) (lf 17181728928) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 1044953873423073368) (lf 991351) (lf 991351))) (node (node (lf 918828891648401540) (lf 1026919677798285340) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11437512784544570589206) (lf 8486466146488078221370) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 53332555702301) (lf 720658413146783756) (lf 53332555702301) (lf 53332555702301)) (lf 3547567)) (node (node (lf 14563877015) (lf 1144052852273938460) (lf 14563877015) (lf 14563877015)) (node (lf 13624713411) (lf 113256140800078) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 7969687076654419230742) (lf 132506789404901) (lf 132506789404901)) (lf 3408207)) (node (node (lf 10847144904496058220550) (lf 131948912312350) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344237589254090412032012) (lf 1144039658134208608) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911055) (lf 140750240350270) (lf 16040911055) (lf 16040911055)) (lf 3506559))) (node (node (node (lf 1613957) (lf 9060679776) (lf 1613957) (lf 1613957)) (node (lf 7583703057) (lf 9371873829932193398836) (lf 7583703057) (lf 7583703057)) (node (lf 52232775720983) (lf 1022418282294476848) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496542763149099064) (lf 972891875030270032) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11879456911) (lf 1144016568389681180) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 1035930176930496570) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 846777894411108364) (lf 69825364418591) (lf 69825364418591)) (lf 3211543)) (node (node (lf 51129237069845) (lf 98962489376798) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 1080977168320561230) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 1153040261929697302) (lf 909355) (lf 909355)) (lf 3490145)) (node (node (lf 12416524453) (lf 138546787581982) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 9298240003512342544486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 846777896021721124) (lf 132507057660081) (lf 132507057660081)) (lf 9060679710))) (node (node (node (lf 1384581) (lf 138547525812344) (lf 1384581) (lf 1384581)) (node (lf 837768498751226002) (lf 1080962874669400116) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108003719927611542) (lf 124807724630084) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664527069)) (node (node (lf 12013723795) (lf 1135020364117164060) (lf 12013723795) (lf 12013723795)) (node (lf 846779546229620890) (lf 112156629172300) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859747) (lf 103364831592462) (lf 1859747) (lf 1859747)) (lf 3440941)) (node (node (lf 10551816850382935736334) (lf 927853678659469342) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5436416069) (lf 139646433230932) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 855775199403425830) (lf 7584194661) (lf 7584194661)) (lf 3441009)) (node (node (lf 1532075) (lf 918828888426643500) (lf 1532075) (lf 1532075)) (node (lf 131405666967751) (lf 1022425976594284558) (lf 131405666967751) (lf 131405666967751)) (node (lf 811059) (lf 8117504237917893689392) (lf 811059) (lf 811059)) (lf 918833288956182580))) (node (node (node (lf 10403045515) (lf 810742494416699420) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460773) (lf 927843783457488954) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311374549144) (lf 124808529166416) (lf 119311374549144) (lf 119311374549144)) (lf 140754603131118)) (node (node (lf 84023517438318590189256710) (lf 8053850140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1040447) (lf 1144026463994642508) (lf 1040447) (lf 1040447)) (node (lf 108203214782563297027211302) (lf 990879888884596756) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473723)) (node (node (lf 1351717) (lf 117653516222494) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 1035945568885276758) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 972878685319921720) (lf 15906676909) (lf 15906676909)) (lf 3506553)) (node (node (lf 103915728511141) (lf 1026915279752134700) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 124805308432410) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131109) (lf 936849883871707192) (lf 8121131109) (lf 8121131109)) (lf 1080966174076698682)))) (node (node (node (node (lf 1597579) (lf 8926265428) (lf 1597579) (lf 1597579)) (node (lf 16040386703) (lf 837768494790950964) (lf 16040386703) (lf 16040386703)) (node (lf 48933972369429) (lf 124807187562532) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 7969930293024530235454) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731956875) (lf 1135006070465789980) (lf 9731956875) (lf 9731956875)) (node (lf 8120639541) (lf 1026922976333529146) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 828750301762093068) (lf 68725718556701) (lf 68725718556701)) (lf 3227913)) (node (node (lf 12416458905) (lf 94563637493790) (lf 12416458905) (lf 12416458905)) (node (lf 8338874188302428700867) (lf 8412679181188222074958) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110461608) (lf 855771900197453846) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391829)) (node (node (lf 1384489) (lf 1035953265466703902) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 131949449314400) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958095) (lf 140750777221190) (lf 1958095) (lf 1958095)) (lf 8926167068))) (node (node (node (lf 581639) (lf 139646433230855) (lf 581639) (lf 581639)) (node (lf 132503030833321) (lf 98964100251700) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 124807187726392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 1153049061915164752) (lf 2072701) (lf 2072701))) (node (node (lf 14026940557) (lf 112156629106716) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 9298239979323086733370) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690018385) (lf 855787292689154060) (lf 53332690018385) (lf 53332690018385)) (lf 3473693)) (node (node (lf 1279072873654468620) (lf 1144013269854748702) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 127008023060679) (lf 1144027563506466894) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 855771900465889306) (lf 1958125) (lf 1958125)) (lf 3424613)) (node (node (lf 15637881001) (lf 810742497369554988) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 9372081023002843512934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419117745) (lf 7969876235535350530084) (lf 141303419117745) (lf 141303419117745)) (lf 837764097616855084))) (node (node (node (lf 1646737) (lf 102258473943068) (lf 1646737) (lf 1646737)) (node (lf 11363716797751741530148) (lf 1144013269855305780) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 66526963769431) (lf 127558584074344) (lf 66526963769431) (lf 66526963769431)) (lf 1153060609204256956)) (node (node (lf 7748434236364146507923) (lf 125351037141020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021037) (lf 112158239785036) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 87970460450830) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873)) (node (node (lf 10805772432) (lf 1080976068271767582) (lf 10805772432) (lf 10805772432)) (node (lf 13490512069) (lf 1135032458745249876) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 828759099197292592) (lf 8389501029) (lf 8389501029)) (lf 3539313)) (node (node (lf 1417261) (lf 8412643133699505373228) (lf 1417261) (lf 1417261)) (node (lf 936862535504150670) (lf 1022418280415428628) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007267) (lf 882808893406216248) (lf 2007267) (lf 2007267)) (lf 98965106982964))) (node (node (node (lf 13624369291) (lf 963864884028997660) (lf 13624369291) (lf 13624369291)) (node (lf 9002857885867424759956) (lf 927843785873408058) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832722075) (lf 140751448006736) (lf 14832722075) (lf 14832722075)) (lf 140204243271870)) (node (node (lf 117657945956486) (lf 125352379449372) (lf 117657945956486) (lf 117657945956486)) (node (lf 69823216705567) (lf 9371972922318135263308) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407143297191) (lf 6789194534027151147028) (lf 131407143297191) (lf 131407143297191)) (lf 3408193)) (node (node (lf 88255274414891845003001860) (lf 131948912214046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893198019) (lf 1144031961552781398) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 140749837697080) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 130304812884133) (lf 1135001672419639340) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178595473) (lf 124806382223408) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566549) (lf 1153040264211398712) (lf 8389566549) (lf 8389566549)) (lf 1144016568860000314)))) (node (node (node (node (lf 7158066364012550996100) (lf 8926462036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071953479747289230) (lf 7896125296833490157620) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 48933972254741) (lf 1022438072698765348) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 140750239809598) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187857) (lf 102260219002908) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 1135009369001033786) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001999) (lf 936836692819181580) (lf 53332690001999) (lf 53332690001999)) (lf 3244301)) (node (node (lf 17044376608787) (lf 1080958476085461022) (lf 17044376608787) (lf 17044376608787)) (node (lf 55531042086981) (lf 9371909873022863589454) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080992018976014504) (lf 140748227002390) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359063)) (node (node (lf 3825606697) (lf 1144039658134208542) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 139646433427552) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992432) (lf 140751448309840) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8926461980))) (node (node (node (lf 1630343) (lf 1135032459483644004) (lf 1630343) (lf 1630343)) (node (lf 434227) (lf 1026919677798645812) (lf 434227) (lf 434227)) (node (lf 135804250415255) (lf 990893079735795768) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065690716) (lf 140751984640088) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1204243) (lf 1144026463994478620) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 9372080998813587701818) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401457348696) (lf 1153029266142167052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490079)) (node (node (lf 34636696870935) (lf 963872580610506782) (lf 34636696870935) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 117655797940308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958115) (lf 87971265757210) (lf 1958115) (lf 1958115)) (lf 3424615)) (node (node (lf 3959775267) (lf 7600896322462261133356) (lf 3959775267) (lf 3959775267)) (node (lf 44535523106831) (lf 1144052852273938552) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107209818288) (lf 8117423167627042734118) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 963864887183458348))) (node (node (node (lf 7379454317793767374980) (lf 117653515780124) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973740197) (lf 7896125300132025040954) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865737) (lf 1022435875822960708) (lf 66526426865737) (lf 66526426865737)) (lf 2089087)) (node (node (lf 83418980732527781374738436) (lf 138546787287068) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138551150198964) (lf 963882478497087564) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108474179749) (lf 1153035863346249742) (lf 128108474179749) (lf 128108474179749)) (lf 3473717)) (node (node (lf 10805772432) (lf 113255335444510) (lf 10805772432) (lf 10805772432)) (node (lf 14027399365) (lf 1144040757645852756) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 972874287273410608) (lf 8389500973) (lf 8389500973)) (lf 3506547)) (node (node (lf 26941055082509) (lf 1080958476085788716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 140752723279892) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023635) (lf 8117423177522647384120) (lf 2023635) (lf 2023635)) (lf 98965107179572))) (node (node (node (lf 42334217805837) (lf 1135001672419213340) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825623079) (lf 102261024522298) (lf 3825623079) (lf 3825623079)) (node (lf 14765605018) (lf 1044959922616074328) (lf 14765605018) (lf 14765605018)) (lf 17249059068)) (node (node (lf 3825410071) (lf 126451891093532) (lf 3825410071) (lf 3825410071)) (node (lf 4228325425) (lf 9371981929517390020684) (lf 4228325425) (lf 4228325425)) (node (lf 1908841) (lf 8117396136133673811988) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 99517413531813) (lf 117654187327518) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663115) (lf 1080981566367072342) (lf 1663115) (lf 1663115)) (node (lf 8523735143) (lf 120958896832604) (lf 8523735143) (lf 8523735143)) (lf 3473789)) (node (node (lf 8707709974640019669132) (lf 1026915281094344748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 124807321747518) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852433461) (lf 972881985733853246) (lf 7852433461) (lf 7852433461)) (lf 112158239719429))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113256140750853) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637135) (lf 1080958476622889004) (lf 11879637135) (lf 11879637135)) (node (lf 5839167571) (lf 124809335013468) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 990906279848018000) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 98961684070428) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544570687526) (lf 1135009369000935482) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 68725987057749) (lf 720654015100207116) (lf 68725987057749) (lf 68725987057749)) (lf 3416479)) (node (node (lf 10268893333) (lf 1144046255204073500) (lf 10268893333) (lf 10268893333)) (node (lf 21475295280) (lf 1144026463994839116) (lf 21475295280) (lf 21475295280)) (node (lf 66528037642341) (lf 8560262109091584475156) (lf 66528037642341) (lf 66528037642341)) (lf 3440973)) (node (node (lf 8412526040113556504708) (lf 1135024762163740702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132727140365) (lf 9372081014206750490710) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194319) (lf 972881983854805054) (lf 16175194319) (lf 16175194319)) (lf 3408255))) (node (node (node (lf 1155205) (lf 117656670634070) (lf 1155205) (lf 1155205)) (node (lf 3288702993) (lf 927840485727911988) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1022424878693253158) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 1153035867104346182) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5436219409) (lf 1080966172666970140) (lf 5436219409) (lf 5436219409)) (node (lf 101716906541208) (lf 9298185936127558189114) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701855) (lf 6789140486433576091660) (lf 69825498701855) (lf 69825498701855)) (lf 3227925)) (node (node (lf 12550627467) (lf 918833285130780702) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 1144027563506270286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892971) (lf 8117423158830949711894) (lf 892971) (lf 892971)) (lf 3408225)) (node (node (lf 12416524455) (lf 131949449314334) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 1144039658134372452) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347177) (lf 140752253616220) (lf 141303419347177) (lf 141303419347177)) (lf 131950321729566))) (node (node (node (lf 1646727) (lf 1144046255673950320) (lf 1646727) (lf 1646727)) (node (lf 12148170899) (lf 1026919679140855860) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 140752723574840) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304224653533)) (node (node (lf 12013707411) (lf 1035941170838618140) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221098) (lf 9298086866831360507980) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1876195) (lf 720658413281001486) (lf 1876195) (lf 1876195)) (lf 3309863)) (node (node (lf 52228882882575) (lf 102262634922014) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646665) (lf 131948912312404) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 972867690203643940) (lf 1663147) (lf 1663147)) (lf 3285391)) (node (node (lf 12550774955) (lf 9297996777246626889772) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644899552838074382) (lf 1044959917515800588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974947) (lf 7969876242132420296752) (lf 974947) (lf 974947)) (lf 94566926450732))) (node (node (node (lf 10403029131) (lf 8053309468) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025317) (lf 918836586618650682) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564376776) (lf 1022435875957178438) (lf 14564376776) (lf 14564376776)) (lf 115457101795695841518534718)) (node (node (lf 98966248267908) (lf 125351037239324) (lf 98966248267908) (lf 98966248267908)) (node (lf 4228341791) (lf 1080976068271931468) (lf 4228341791) (lf 4228341791)) (node (lf 57731273252903) (lf 828750302298963988) (lf 57731273252903) (lf 57731273252903)) (lf 3359035)) (node (node (lf 11476967587) (lf 113257751363614) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 139646433427540) (lf 15638143177) (lf 15638143177)) (node (lf 16175177901) (lf 103366442352696) (lf 16175177901) (lf 16175177901)) (lf 3424633)) (node (node (lf 103915460059301) (lf 8486466138791496826924) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192783) (lf 1022435872735952918) (lf 62128917192783) (lf 62128917192783)) (node (lf 1108019663920054450) (lf 1153029269094957112) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 102263507648570)))) (node (node (node (node (lf 1597575) (lf 113258758340686) (lf 1597575) (lf 1597575)) (node (lf 12819194023) (lf 9372080991117006307372) (lf 12819194023) (lf 12819194023)) (node (lf 1728707) (lf 1022408385884373028) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 140751985410136) (lf 8523800679) (lf 8523800679))) (node (node (lf 1171471) (lf 1035926877187244060) (lf 1171471) (lf 1171471)) (node (lf 11437512784544167936022) (lf 8855401027962940342330) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 68725987057693) (lf 7969669056758351577100) (lf 68725987057693) (lf 68725987057693)) (lf 3383707)) (node (node (lf 10805780629) (lf 837764092583575582) (lf 10805780629) (lf 10805780629)) (node (lf 14161584323) (lf 113257751412814) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 747685509140365334) (lf 132506789404873) (lf 132506789404873)) (lf 3457359)) (node (node (lf 15503532199) (lf 8053850142) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939109294114947084) (lf 1080990361923141728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958119) (lf 936856485370658884) (lf 1958119) (lf 1958119)) (lf 3539327))) (node (node (node (lf 122887) (lf 138547391594592) (lf 122887) (lf 122887)) (node (lf 11216124826914660876304) (lf 963869282075836468) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106488855) (lf 1044959919931719728) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 1153040265822011472) (lf 1024123) (lf 1024123))) (node (node (lf 14026940559) (lf 927853678659469340) (lf 14026940559) (lf 14026940559)) (node (lf 11585104751532957909034) (lf 9298194943326812946490) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364353055) (lf 7231952416195958210572) (lf 69825364353055) (lf 69825364353055)) (lf 3293463)) (node (node (lf 51129237069837) (lf 1080962874132037662) (lf 51129237069837) (lf 51129237069837)) (node (lf 56630687948871) (lf 9298239990318203011150) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 140747555454998) (lf 811051) (lf 811051)) (lf 3514795)) (node (node (lf 15637749925) (lf 139646433427486) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 9372026979807314968678) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419314385) (lf 7231952429390097743908) (lf 141303419314385) (lf 141303419314385)) (lf 138547525812254))) (node (node (node (lf 1646725) (lf 139646903238776) (lf 1646725) (lf 1646725)) (node (lf 1482805) (lf 9298239976024551850036) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 124808529936464) (lf 1777753) (lf 1777753)) (lf 139104664395965)) (node (node (lf 14161207443) (lf 1144027563506122780) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 1026932871938080844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 855771899660582926) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 10551960982613777399830) (lf 112155823800350) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7047028805) (lf 1035953265466703956) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 972868789715271718) (lf 8389533805) (lf 8389533805)) (lf 3457393)) (node (node (lf 1400971) (lf 8412634126500250615852) (lf 1400971) (lf 1400971)) (node (lf 114912858267791) (lf 1044959917650018318) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 936845485825196080) (lf 679987) (lf 679987)) (lf 927840488210939956))) (node (node (node (lf 11476787339) (lf 837764092583575580) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 927843784262795322) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564262040) (lf 1044959922079203408) (lf 14564262040) (lf 14564262040)) (lf 1153061708850118846)) (node (node (lf 118207768879251) (lf 138546787385372) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341855) (lf 8486529206778466173004) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777095) (lf 87970863104020) (lf 131407277777095) (lf 131407277777095)) (lf 3506491)) (node (node (lf 55528894341157) (lf 6443139102) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 1080981565830070358) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 990893083829436472) (lf 16980484301) (lf 16980484301)) (lf 3539321)) (node (node (lf 103915728511117) (lf 1035922479141093420) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901350691461164236816) (lf 1022418280818081818) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131093) (lf 1153035866164822072) (lf 8121131093) (lf 8121131093)) (lf 102263507845178)))) (node (node (node (node (lf 1335443) (lf 9060483156) (lf 1335443) (lf 1335443)) (node (lf 16040583311) (lf 9371783757939645825076) (lf 16040583311) (lf 16040583311)) (node (lf 46734814781461) (lf 1022424878559035428) (lf 46734814781461) (lf 46734814781461)) (node (lf 974951) (lf 8117540274411494113342) (lf 974951) (lf 974951))) (node (node (lf 13892722831) (lf 1144013269854748700) (lf 13892722831) (lf 13892722831)) (node (lf 466985) (lf 1035930175722487866) (lf 466985) (lf 466985)) (node (lf 68725718491165) (lf 103364831576076) (lf 68725718491165) (lf 68725718491165)) (lf 3260681)) (node (node (lf 14563942553) (lf 963864884028997662) (lf 14563942553) (lf 14563942553)) (node (lf 1613893) (lf 8486466157483194499150) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 972865490509299734) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424597)) (node (node (lf 2751782949) (lf 1080989262411497502) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301387) (lf 1135039055815114848) (lf 121510062301387) (lf 121510062301387)) (node (lf 1974385) (lf 972891879459455056) (lf 1974385) (lf 1974385)) (lf 8926265372))) (node (node (node (lf 1171591) (lf 1080989263820882020) (lf 1171591) (lf 1171591)) (node (lf 132503030833297) (lf 1144013269855010868) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 1022421581366280248) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347548) (lf 990910671586295896) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11879587985) (lf 1080976068271767580) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559987) (lf 9372026955618059157562) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332555800657) (lf 972880883000999948) (lf 53332555800657) (lf 53332555800657)) (lf 3490077)) (node (node (lf 10478164980977407000588) (lf 918836583665713182) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 118211393151171) (lf 9372081009808703979598) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941731) (lf 936836693758705690) (lf 1941731) (lf 1941731)) (lf 3457381)) (node (node (lf 1400875) (lf 8412526040109193527340) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1135039055815180400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464107210014928) (lf 1153040262869221412) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 918828890909671468))) (node (node (node (lf 1384601) (lf 112155286552604) (lf 1384601) (lf 1384601)) (node (lf 11363716797751741530132) (lf 9372080995515052818484) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287332425) (lf 17181728956) (lf 53332287332425) (lf 53332287332425)) (lf 1153060609204125884)) (node (node (lf 1220629) (lf 126450682986524) (lf 1220629) (lf 1220629)) (node (lf 139100905971885) (lf 1135019264605585484) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076771388835266596) (lf 140748226936846) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375413)) (node (node (lf 10805772432) (lf 112158239719454) (lf 10805772432) (lf 10805772432)) (node (lf 14027399367) (lf 1144039658134208596) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 103365905481776) (lf 7315693645) (lf 7315693645)) (lf 3359091)) (node (node (lf 26941055131685) (lf 963864884029325356) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781587041621250719886) (lf 1022424877485293588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 972880885953790008) (lf 2007251) (lf 2007251)) (lf 1026919680013271092))) (node (node (node (lf 7453250302387237781643) (lf 94564442800156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 9298086856935755857978) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14161633435) (lf 1022438076188426328) (lf 14161633435) (lf 14161633435)) (lf 141304359002353)) (node (node (lf 117657878806662) (lf 1135032458745249820) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523341855) (lf 8855473095452583051340) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394310) (lf 846777894947979284) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440961)) (node (node (lf 99517413499043) (lf 8053751838) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695947) (lf 1026938370838528086) (lf 1695947) (lf 1695947)) (node (lf 7584211047) (lf 104466222415934) (lf 7584211047) (lf 7584211047)) (lf 3391869)) (node (node (lf 8707709976289488486564) (lf 1144008871808598060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178579145) (lf 101165807984696) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566517) (lf 1153042463234687032) (lf 8389566517) (lf 8389566517)) (lf 1144016568994218042)))) (node (node (node (node (lf 106501) (lf 9060679764) (lf 106501) (lf 106501)) (node (lf 1071961176731369614) (lf 918833286473154612) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 51132995510293) (lf 1044959919126413348) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 1153035866970128452) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 963872580610506780) (lf 1140973581) (lf 1140973581)) (node (lf 8120639529) (lf 1144016568389992506) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 972865489838211084) (lf 69825498701911) (lf 69825498701911)) (lf 3260685)) (node (node (lf 17044376608779) (lf 94566053412894) (lf 17044376608779) (lf 17044376608779)) (node (lf 125907840311491) (lf 1026933971449806926) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 8117315072439892623382) (lf 909421) (lf 909421)) (lf 3424599)) (node (node (lf 7046832169) (lf 1080990361923141662) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 1144052852273938528) (lf 121510062301381) (lf 121510062301381)) (node (lf 111225344864161882050265136) (lf 990910676015480920) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 9060679708))) (node (node (node (lf 79791760605869320014184452) (lf 1144039658134208519) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959857203) (lf 1080962874132398132) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 1022438074040942648) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 1153049062452035672) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1543675923) (lf 113255335444508) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 927853679062138956) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401457348688) (lf 1153035863212032012) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195173)) (node (node (lf 52228882915351) (lf 102261024309278) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486430125394151096454) (lf 1135024762163740756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 140748227035162) (lf 1958091) (lf 1958091)) (lf 3457383)) (node (node (lf 3959775243) (lf 7896044227642150830124) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784527) (lf 124805308317708) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818464106941382832) (lf 855775194974240806) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 963864884028997639))) (node (node (node (lf 1006739467) (lf 6442696732) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995749) (lf 918836585008037946) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426865689) (lf 1022438074846249028) (lf 66526426865689) (lf 66526426865689)) (lf 14093884496544902529118)) (node (node (lf 99516071190675) (lf 139646433132572) (lf 99516071190675) (lf 99516071190675)) (node (lf 138551150198956) (lf 9298122895628379537484) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003074085041039229124) (lf 140747018584078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522869)) (node (node (lf 10805772432) (lf 963883575726948382) (lf 10805772432) (lf 10805772432)) (node (lf 14564270277) (lf 131949449314388) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 990888685782925360) (lf 7315497005) (lf 7315497005)) (lf 3539315)) (node (node (lf 11068532859376786292772) (lf 94566053740588) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 124805308399638) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 855785090578890808) (lf 2023603) (lf 2023603)) (lf 1135006071070359604))) (node (node (node (lf 80999653353768227677749252) (lf 1144008871808172060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228325415) (lf 1026922976333430842) (lf 4228325415) (lf 4228325415)) (node (lf 120960373571738) (lf 140752723837016) (lf 120960373571738) (lf 120960373571738)) (lf 141304291885296)) (node (node (lf 5972893719) (lf 1135033558256893980) (lf 5972893719) (lf 5972893719)) (node (lf 175926021652528) (lf 1080976068808933452) (lf 175926021652528) (lf 175926021652528)) (node (lf 62129454243941) (lf 8560117993903508357140) (lf 62129454243941) (lf 62129454243941)) (lf 3162439)) (node (node (lf 125906229502117) (lf 1026938369496236062) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 9298239994716249522262) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 12617777246) (lf 7449927759) (lf 7449927759)) (lf 3506557)) (node (node (lf 11879669927) (lf 9298185928430976794668) (lf 11879669927) (lf 11879669927)) (node (lf 1080978823360118928) (lf 124807724400708) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980549861) (lf 990896384243367998) (lf 16980549861) (lf 16980549861)) (lf 112159112495180))))) (node (node (node (node (node (lf 1138821) (lf 113256140750855) (lf 1138821) (lf 1138821)) (node (lf 12819243151) (lf 9372026947921477763116) (lf 12819243151) (lf 12819243151)) (node (lf 1761491) (lf 15235022942) (lf 1761491) (lf 1761491)) (node (lf 8121147495) (lf 140751448539216) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 963869282075574300) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437512784544570687510) (lf 1144016568389894202) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 53332555767837) (lf 720657313635139596) (lf 53332555767837) (lf 53332555767837)) (lf 3449251)) (node (node (lf 10805780631) (lf 138546787581980) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 9372081008709192351820) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738601) (lf 1153042460818767892) (lf 66527500738601) (lf 66527500738601)) (lf 3457357)) (node (node (lf 8412526040113757855876) (lf 1144031961552699422) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 51132458639373) (lf 125352379449440) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974511) (lf 990896382364319806) (lf 1974511) (lf 1974511)) (lf 3441023))) (node (node (node (lf 1220741) (lf 117656804851798) (lf 1220741) (lf 1220741)) (node (lf 7583703085) (lf 8855364995867386429492) (lf 7583703085) (lf 7583703085)) (node (lf 48934106587159) (lf 1044959919260631078) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466033208) (lf 140750776680518) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9731956877) (lf 102262634922012) (lf 9731956877) (lf 9731956877)) (node (lf 12416516248) (lf 9371972912422530613306) (lf 12416516248) (lf 12416516248)) (node (lf 69825364418639) (lf 846773496364531724) (lf 69825364418639) (lf 69825364418639)) (lf 3277077)) (node (node (lf 102264984453258) (lf 927840484519739422) (lf 102264984453258) (lf 102264984453258)) (node (lf 1026932878448541828) (lf 9298185947122674466894) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909411) (lf 855766398881218582) (lf 909411) (lf 909411)) (lf 3440993)) (node (node (lf 15637749927) (lf 1135039055815114782) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 9372081021903331885156) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856721) (lf 17181179998) (lf 132507057856721) (lf 132507057856721)) (lf 131950455947294))) (node (node (node (lf 1187973) (lf 1144046255808168048) (lf 1187973) (lf 1187973)) (node (lf 12550824099) (lf 8855473082258443518004) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 140749837393976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224653501)) (node (node (lf 14161191059) (lf 1080977167783411740) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 9371873843126332932172) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892579) (lf 720660612304289806) (lf 1892579) (lf 1892579)) (lf 3244331)) (node (node (lf 52231030431767) (lf 1135009369000722462) (lf 52231030431767) (lf 52231030431767)) (node (lf 4899528773) (lf 8053850196) (lf 4899528773) (lf 4899528773)) (node (lf 1071986468854513834) (lf 140748495519780) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3375473)) (node (node (lf 11611234443) (lf 9371783753541599313964) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300615) (lf 124805308334094) (lf 114912858300615) (lf 114912858300615)) (node (lf 974931) (lf 1153030368069730352) (lf 974931) (lf 974931)) (lf 1135001673023848492))) (node (node (node (lf 11476770955) (lf 138546786844700) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 9298077849736501100602) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376728) (lf 124807858077766) (lf 14564376728) (lf 14564376728)) (lf 141304358953151)) (node (node (lf 1237015) (lf 126450683084828) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 112158239883340) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798918) (lf 103364831641620) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803)) (node (node (lf 11476983971) (lf 1135020364117164062) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1144052852273938516) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 855785095008075832) (lf 16980484325) (lf 16980484325)) (lf 3449251)) (node (node (lf 95119232770189) (lf 963864886311043116) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412305) (lf 124804636852246) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 7969930289725995352120) (lf 2007157) (lf 2007157)) (lf 102263641866298)))) (node (node (node (node (lf 1204363) (lf 117656670355540) (lf 1204363) (lf 1204363)) (node (lf 12819193999) (lf 7527109350565335220276) (lf 12819193999) (lf 12819193999)) (node (lf 1728659) (lf 1022413883442593828) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 140752253845596) (lf 8523800663) (lf 8523800663))) (node (node (lf 9961376916589078724614) (lf 1080962874132037660) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1515577) (lf 963872582892437562) (lf 1515577) (lf 1515577)) (node (lf 68725718556749) (lf 720660612170072076) (lf 68725718556749) (lf 68725718556749)) (lf 3178761)) (node (node (lf 12416393365) (lf 918828887084204062) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 1144027563506171982) (lf 13624729795) (lf 13624729795)) (node (lf 132506789388489) (lf 828750302433181718) (lf 132506789388489) (lf 132506789388489)) (lf 3244369)) (node (node (lf 15503515811) (lf 138546787385374) (lf 15503515811) (lf 15503515811)) (node (lf 100344827939107644646129676) (lf 126451891093600) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718415) (lf 990899680899203140) (lf 17114718415) (lf 17114718415)) (lf 102263507337244))) (node (node (node (lf 188423) (lf 138547525812320) (lf 188423) (lf 188423)) (node (lf 11879686289) (lf 98962489638964) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 140752723509296) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 1153042464845299792) (lf 1040507) (lf 1040507))) (node (node (lf 10805715085) (lf 112155823800348) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 9371981919621785370682) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051161) (lf 8117396131735627300876) (lf 53332690051161) (lf 53332690051161)) (lf 3375389)) (node (node (lf 51129237020685) (lf 98964099989534) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 9372026966613175435342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 828750302701617178) (lf 614443) (lf 614443)) (lf 3375461)) (node (node (lf 12416589993) (lf 1144052852273938462) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 1135033558257041510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419314353) (lf 8117396144929766834212) (lf 141303419314353) (lf 141303419314353)) (lf 139646903238686))) (node (node (node (lf 1253521) (lf 94560953024540) (lf 1253521) (lf 1253521)) (node (lf 29140480991253) (lf 9372026952319524274228) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 118759873077336) (lf 53332287348821) (lf 53332287348821)) (lf 139104127525053)) (node (node (lf 12013756563) (lf 117653516222492) (lf 12013756563) (lf 12013756563)) (node (lf 103916399665325) (lf 1035940071327039564) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139018789) (lf 972865489972428814) (lf 57731139018789) (lf 57731139018789)) (lf 3211569)) (node (node (lf 10551960982613777399822) (lf 963882476215304222) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047094345) (lf 1080989262411497556) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 990883188224786470) (lf 7584194637) (lf 7584194637)) (lf 3482023)) (node (node (lf 12550758563) (lf 918828890037256236) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967695) (lf 124805308383252) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 1153040263674527792) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 98964972666932))) (node (node (node (lf 13624270987) (lf 927836086473162780) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 8486430117691059191866) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832787659) (lf 140751447810128) (lf 14832787659) (lf 14832787659)) (lf 140754603131070)) (node (node (lf 83573018345606) (lf 139646433230876) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228341791) (lf 8855464088253328293964) (lf 4228341791) (lf 4228341791)) (node (lf 135805324288167) (lf 140748226986004) (lf 135805324288167) (lf 135805324288167)) (lf 3522875)) (node (node (lf 88253503491431971867082756) (lf 125351037141022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679563) (lf 117655798022230) (lf 1679563) (lf 1679563)) (node (lf 16980484269) (lf 101165807943736) (lf 16980484269) (lf 16980484269)) (lf 3187075)) (node (node (lf 130304812916909) (lf 1080958476085887020) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178595533) (lf 124805576917028) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131061) (lf 8117540271112959230008) (lf 8121131061) (lf 8121131061)) (lf 102263642062906)))) (node (node (node (node (lf 1597587) (lf 125353251864660) (lf 1597587) (lf 1597587)) (node (lf 855780697633505422) (lf 7600977391653600460852) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 51133264076869) (lf 1022425978070679588) (lf 51133264076869) (lf 51133264076869)) (node (lf 974935) (lf 972881979425620030) (lf 974935) (lf 974935))) (node (node (lf 13892706443) (lf 918836583665713180) (lf 13892706443) (lf 13892706443)) (node (lf 466969) (lf 1080966172667281466) (lf 466969) (lf 466969)) (node (lf 16980353229) (lf 855771899526365196) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 14564139161) (lf 94564442800158) (lf 14564139161) (lf 14564139161)) (node (lf 46734412128323) (lf 8855401038958056620110) (lf 46734412128323) (lf 46734412128323)) (node (lf 1049465172316979368) (lf 990879889018814486) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473749)) (node (node (lf 7046766631) (lf 125352379449374) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 1144046255204073568) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 990906277968969808) (lf 62129454063665) (lf 62129454063665)) (lf 9060483100))) (node (node (node (lf 1237127) (lf 125353252028516) (lf 1237127) (lf 1237127)) (node (lf 1080961228892078224) (lf 963869282746941492) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441748119) (lf 972878681226281016) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 8560280160873489334360) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14027071633) (lf 112158239719452) (lf 14027071633) (lf 14027071633)) (node (lf 105016045559979) (lf 1135009369001230394) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944728738600517712) (lf 7969876222341210996748) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007)) (node (node (lf 1279072873654419468) (lf 927843783054671902) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 127008023044291) (lf 117654187327572) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 972865490777735194) (lf 1941707) (lf 1941707)) (lf 3506533)) (node (node (lf 3020251171) (lf 810742498980167724) (lf 3020251171) (lf 3020251171)) (node (lf 1695823) (lf 1144046255204139120) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014896) (lf 1153042461892509732) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 927836090164428844))) (node (node (node (lf 1646745) (lf 113254932398108) (lf 1646745) (lf 1646745)) (node (lf 11363716796102272647188) (lf 7600977394952135344186) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 1044959920871243838) (lf 66526963769429) (lf 66526963769429)) (lf 1153060608667254972)) (node (node (lf 46732801187861) (lf 131948912214044) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916332548268) (lf 1144026463994544204) (lf 103916332548268) (lf 103916332548268)) (node (lf 134705812644037) (lf 1153018271159943182) (lf 134705812644037) (lf 134705812644037)) (lf 3391797)) (node (node (lf 1319064) (lf 1135019264605519902) (lf 1319064) (lf 1319064)) (node (lf 14564270279) (lf 1080990361923141716) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 855780696961564720) (lf 7315693613) (lf 7315693613)) (lf 3391859)) (node (node (lf 26941055131661) (lf 94564443127852) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074416656526) (lf 1022435872601735188) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007219) (lf 990895284463304760) (lf 2007219) (lf 2007219)) (lf 1080962875541815348))) (node (node (node (lf 1155085) (lf 1026915279751708700) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 9371873833230728282170) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14765670602) (lf 118753900347480) (lf 14765670602) (lf 14765670602)) (lf 141304291885296)) (node (node (lf 1253401) (lf 1144039658134208540) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 1035940072535146572) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 7231952420594004721684) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473729)) (node (node (lf 125905692565667) (lf 138546787287070) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893197963) (lf 9298185951520720978006) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 114361827065936) (lf 8523751535) (lf 8523751535)) (lf 3416479)) (node (node (lf 8707655931444491223180) (lf 8486529189186280128556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178579089) (lf 124806919094328) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852564565) (lf 140749837156408) (lf 7852564565) (lf 7852564565)) (lf 1026932874152804428)))) (node (node (node (node (lf 172037) (lf 138547391594580) (lf 172037) (lf 172037)) (node (lf 1071961176731336846) (lf 8855355988668131672116) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762974726248130400632900) (lf 140752723410980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440295481) (lf 8560262135479863541828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3288473615) (lf 102261024309276) (lf 3288473615) (lf 3288473615)) (node (lf 101716906541208) (lf 8486529196882861523002) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690001951) (lf 990879888347725836) (lf 53332690001951) (lf 53332690001951)) (lf 3211535)) (node (node (lf 32437673631771) (lf 1135001672419213342) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907840344261) (lf 1080977167783559246) (lf 125907840344261) (lf 125907840344261)) (node (lf 893027) (lf 8117396137233185439766) (lf 893027) (lf 893027)) (lf 3277145)) (node (node (lf 7046897705) (lf 126451891093534) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 9371981942711529554020) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510795824) (lf 118757993988184) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 102263507337246))) (node (node (node (lf 1187975) (lf 131950321795184) (lf 1187975) (lf 1187975)) (node (lf 483379) (lf 98964100350004) (lf 483379) (lf 483379)) (node (lf 135804116066455) (lf 990893081346408504) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585663037532) (lf 140753058463838) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1812111379) (lf 963883575726948380) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 927853679867445324) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585320401323098192) (lf 8117540246923703418892) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227941)) (node (node (lf 52228882915343) (lf 1026922976333217822) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466154191170060422) (lf 1144031961552699476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 936833391197290522) (lf 1958059) (lf 1958059)) (lf 3309929)) (node (node (lf 10994520700901422022666) (lf 837764095133827116) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 52232104501263) (lf 1022418279878557708) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818463007429755056) (lf 846777896827027504) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1026915281966759980))) (node (node (node (lf 1812045835) (lf 125351036698652) (lf 1812045835) (lf 1812045835)) (node (lf 103916265447589) (lf 8412634134196832010298) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769417) (lf 1044959921273897028) (lf 66526963769417) (lf 66526963769417)) (lf 14093884496544902529086)) (node (node (lf 810731505810817156) (lf 117654187327516) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138551150149804) (lf 9371909871923351961676) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074085041039229092) (lf 720658413683654676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408183)) (node (node (lf 2617548835) (lf 113256140750878) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 1135039055815114836) (lf 15638012101) (lf 15638012101)) (node (lf 16175177957) (lf 96767761432624) (lf 16175177957) (lf 16175177957)) (lf 3252619)) (node (node (lf 11068532859376786292748) (lf 1144008871808499756) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750412365) (lf 1022418280549646358) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 1153025970560024632) (lf 1859795) (lf 1859795)) (lf 1144013270325116980))) (node (node (node (lf 81000833945388945089052676) (lf 837768490630152220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228325399) (lf 1035930175722389562) (lf 4228325399) (lf 4228325399)) (node (lf 14094516378) (lf 127558583386206) (lf 14094516378) (lf 14094516378)) (lf 17249059056)) (node (node (lf 3825410069) (lf 1144040757645852700) (lf 3825410069) (lf 3825410069)) (node (lf 21475344440) (lf 9298239989218691383372) (lf 21475344440) (lf 21475344440)) (node (lf 66527500755045) (lf 1153022669609173012) (lf 66527500755045) (lf 66527500755045)) (lf 3227975)) (node (node (lf 6641602578041397330052) (lf 1035945568885194782) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132458688525) (lf 9372026971011221946454) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735119) (lf 127555966599272) (lf 8523735119) (lf 8523735119)) (lf 3539325)) (node (node (lf 12819243179) (lf 9371972904725949218860) (lf 12819243179) (lf 12819243179)) (node (lf 1080978823360086160) (lf 124807858618438) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16980549813) (lf 990899682778251332) (lf 16980549813) (lf 16980549813)) (lf 112158239719431))))) (node (node (node (node (node (lf 1204357) (lf 1080977169192976462) (lf 1204357) (lf 1204357)) (node (lf 16040583345) (lf 1135001672419835948) (lf 16040583345) (lf 16040583345)) (node (lf 14430134467) (lf 127558583844968) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 118759873036376) (lf 8121147479) (lf 8121147479))) (node (node (lf 918828891447050372) (lf 98962489376796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512781245633052694) (lf 963872581281824826) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 68725987057741) (lf 6789068428839538032652) (lf 68725987057741) (lf 68725987057741)) (lf 3514795)) (node (node (lf 12416393367) (lf 139646433427484) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 963883575726997582) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205353373736) (lf 720660612841160726) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490125)) (node (node (lf 1368103) (lf 125351037239326) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 1135032458745249888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 104464342827070) (lf 17114718439) (lf 17114718439)) (lf 3473791))) (node (node (node (lf 1351813) (lf 8926462048) (lf 1351813) (lf 1351813)) (node (lf 7583703081) (lf 927840487338524724) (lf 7583703081) (lf 7583703081)) (node (lf 52232775721031) (lf 140752723427366) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 8117540284307098763344) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805715087) (lf 1135009369000722460) (lf 10805715087) (lf 10805715087)) (node (lf 101716906541208) (lf 8855473085556978401338) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641437727) (lf 7231916387398939181068) (lf 52232641437727) (lf 52232641437727)) (lf 3162391)) (node (node (lf 15944730714125) (lf 963869282075574302) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878649892996) (lf 9371981930616901648462) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909387) (lf 972859989193064470) (lf 909387) (lf 909387)) (lf 3473761)) (node (node (lf 11879653541) (lf 1144046255204073502) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 1080990362460094566) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419347153) (lf 140753058922600) (lf 141303419347153) (lf 141303419347153)) (lf 8926461982))) (node (node (node (lf 1253509) (lf 138547391594616) (lf 1253509) (lf 1253509)) (node (lf 12550824083) (lf 1035926878395613236) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 124807321976894) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304224522429)) (node (node (lf 10403111059) (lf 113257751363612) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844155546) (lf 963882476215369804) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859779) (lf 828750301896310798) (lf 1859779) (lf 1859779)) (lf 3375405)) (node (node (lf 52231030431759) (lf 1144016568389681182) (lf 52231030431759) (lf 52231030431759)) (node (lf 5436416071) (lf 138546787385428) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 828753601639153702) (lf 1941613) (lf 1941613)) (lf 3408241)) (node (node (lf 1400995) (lf 918828887621337132) (lf 1400995) (lf 1400995)) (node (lf 114912858300559) (lf 1022418280012775438) (lf 114912858300559) (lf 114912858300559)) (node (lf 974899) (lf 7969930285327948841008) (lf 974899) (lf 974899)) (lf 837768495663366196))) (node (node (node (lf 13624254603) (lf 139646432690204) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 9371864826031473524794) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311374549144) (lf 1044959921408114758) (lf 119311374549144) (lf 119311374549144)) (lf 141304358887615)) (node (node (lf 5838725143) (lf 131948912312348) (lf 5838725143) (lf 5838725143)) (node (lf 516127) (lf 1135019264605683788) (lf 516127) (lf 516127)) (node (lf 108203214755541699262988326) (lf 855771900063236116) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440955)) (node (node (lf 8338730055520019054755) (lf 1144027563506122782) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 1026938369496318038) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 936849888300892216) (lf 15906676941) (lf 15906676941)) (lf 3473785)) (node (node (lf 103915460059277) (lf 9371909854331165917228) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192781) (lf 140752723296278) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389599349) (lf 8117504242315940200504) (lf 8389599349) (lf 8389599349)) (lf 1026922978548154426)))) (node (node (node (node (lf 1335435) (lf 117656804573268) (lf 1335435) (lf 1335435)) (node (lf 12819161231) (lf 837768493180338228) (lf 12819161231) (lf 12819161231)) (node (lf 48933972369477) (lf 1022418281489170468) (lf 48933972369477) (lf 48933972369477)) (node (lf 1040503) (lf 891817186132803646) (lf 1040503) (lf 1040503))) (node (node (lf 81605370651179753903570950) (lf 98964099989532) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 466997) (lf 9298122885732774887482) (lf 466997) (lf 466997)) (node (lf 51132995575837) (lf 792721504743063564) (lf 51132995575837) (lf 51132995575837)) (lf 3211529)) (node (node (lf 14563877013) (lf 927836086473162782) (lf 14563877013) (lf 14563877013)) (node (lf 14161633475) (lf 963883576398102606) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110461640) (lf 103364831658006) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375445)) (node (node (lf 1035920284480454790) (lf 139646433230878) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114897932) (lf 1144040757645852768) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2089199) (lf 140750643003460) (lf 2089199) (lf 2089199)) (lf 102263641554972))) (node (node (node (lf 319495) (lf 139646433230853) (lf 319495) (lf 319495)) (node (lf 16174686381) (lf 1080962874132299828) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151174) (lf 103366441852984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007675) (lf 140751447769168) (lf 1007675) (lf 1007675))) (node (node (lf 11879456909) (lf 963882476215304220) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957843482) (lf 1080966173204283450) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690051153) (lf 1153022669072302092) (lf 53332690051153) (lf 53332690051153)) (lf 3391773)) (node (node (lf 1279072873654468628) (lf 1135006070465789982) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 118211393167559) (lf 1135020364117508174) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 103364831690778) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391845)) (node (node (lf 15637815465) (lf 6862999537914772619308) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 1144040757646000230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789224625) (lf 1153022670682914852) (lf 132506789224625) (lf 132506789224625)) (lf 810742499852582956))) (node (node (node (lf 1384593) (lf 98959536406556) (lf 1384593) (lf 1384593)) (node (lf 31339638464533) (lf 1135006070466347060) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882133) (lf 124809066807384) (lf 66526426882133) (lf 66526426882133)) (lf 1153060609204256988)) (node (node (lf 14161240211) (lf 6443139100) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021045) (lf 1080976068271833164) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 990879888481943566) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244337)) (node (node (lf 10551960982613777367054) (lf 112156629106718) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7047159881) (lf 125352379449428) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 140748629737510) (lf 7584194605) (lf 7584194605)) (lf 3506545)) (node (node (lf 12550758539) (lf 927836087681400876) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416656582) (lf 1022407285298987028) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023669) (lf 855787295641944120) (lf 2023669) (lf 2023669)) (lf 98964972765236))) (node (node (node (lf 11476885643) (lf 94563637493788) (lf 11476885643) (lf 11476885643)) (node (lf 9002857885867424759972) (lf 8855364999165921312826) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832787611) (lf 140752723771472) (lf 14832787611) (lf 14832787611)) (lf 140754603065534)) (node (node (lf 963853893275631750) (lf 1035953265466703900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 1026932873280389196) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 6789140490831622602772) (lf 128108608413863) (lf 128108608413863)) (lf 3375425)) (node (node (lf 88255274378863047984037892) (lf 126450682986526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 1135024762163822678) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 1044936279357980728) (lf 15906480301) (lf 15906480301)) (lf 3219847)) (node (node (lf 103915460010125) (lf 94566053838892) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595529) (lf 124805711134758) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566565) (lf 972878680890736696) (lf 8389566565) (lf 8389566565)) (lf 1135009369605242938)))) (node (node (node (node (lf 1597603) (lf 131950321729620) (lf 1597603) (lf 1597603)) (node (lf 1071961176731369638) (lf 918833285667848244) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 51133264076821) (lf 1022435873675477028) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114783975) (lf 1153040264614051902) (lf 17114783975) (lf 17114783975))) (node (node (lf 927820697673220230) (lf 927843783054671900) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 991289) (lf 102262635233338) (lf 991289) (lf 991289)) (node (lf 16913244364) (lf 882793497290637324) (lf 16913244364) (lf 16913244364)) (lf 3195149)) (node (node (lf 1269787) (lf 1026915279751708702) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 963883578008715342) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110232232) (lf 87970997321750) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490133)) (node (node (lf 7046766629) (lf 1135032458745249822) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 138546787582048) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992464) (lf 114359947477072) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 125353251864604))) (node (node (node (lf 1368199) (lf 1135032459349426276) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 963869284357554228) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 972878682836893752) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756252) (lf 1153042465382170712) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14027202705) (lf 1135019264605519900) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 1144016568390189114) (lf 105016045559963) (lf 105016045559963)) (node (lf 12986944728738600517712) (lf 8117450174931155845132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408159)) (node (node (lf 17044242358287) (lf 102260219002910) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 1080981565829988436) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941675) (lf 990879889287249946) (lf 1941675) (lf 1941675)) (lf 3359079)) (node (node (lf 3959791659) (lf 7527109346167288709164) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 9372081028500401651824) (lf 52232238784583) (lf 52232238784583)) (node (lf 8892402629997261095088) (lf 8117396146029278461990) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 94566926155820))) (node (node (node (lf 1646761) (lf 5637390364) (lf 1646761) (lf 1646761)) (node (lf 103916265447603) (lf 918836584202731578) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287332377) (lf 1022425980218163268) (lf 53332287332377) (lf 53332287332377)) (lf 1139544861982818492)) (node (node (lf 83417800140907063963435012) (lf 8053751836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1135011022429913260) (lf 963882476886474828) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705812644005) (lf 1153030365788028942) (lf 134705812644005) (lf 134705812644005)) (lf 3424565)) (node (node (lf 1319056) (lf 1144026463994478622) (lf 1319056) (lf 1319056)) (node (lf 15638012103) (lf 1135033558256894036) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 936845490254381104) (lf 8389501005) (lf 8389501005)) (lf 3424627)) (node (node (lf 24741897609229) (lf 1026915279752036396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416623758) (lf 1044959918052671508) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023651) (lf 140750106329144) (lf 2023651) (lf 2023651)) (lf 98964972961844))) (node (node (node (lf 42333143965709) (lf 94566053412892) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424645268) (lf 963872580610719802) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14765670554) (lf 124809066037336) (lf 14765670554) (lf 14765670554)) (lf 141304291885296)) (node (node (lf 1677910037) (lf 1080990361923141660) (lf 1677910037) (lf 1677910037)) (node (lf 17047216314) (lf 9298194953222417596492) (lf 17047216314) (lf 17047216314)) (node (lf 9076870067985174806694) (lf 7969822183543728963604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881)) (node (node (lf 125906229436579) (lf 139646433132574) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663171) (lf 9371981935014948159574) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 118759873577048) (lf 7584211023) (lf 7584211023)) (lf 3441021)) (node (node (lf 8707709976289488486540) (lf 8855464070661142249516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080978823360118984) (lf 15235252384) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852564533) (lf 1153049060304551992) (lf 7852564533) (lf 7852564533)) (lf 1080976069681348684)))) (node (node (node (node (lf 303109) (lf 139646903238740) (lf 303109) (lf 303109)) (node (lf 1071961176328683662) (lf 918833288083767348) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974726248130400632852) (lf 1022418281623388198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66527500640313) (lf 1153040265016705092) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288473613) (lf 1026922976333217820) (lf 3288473613) (lf 3288473613)) (node (lf 12416614568) (lf 8855464078357723643962) (lf 12416614568) (lf 12416614568)) (node (lf 69825498701903) (lf 87970326233100) (lf 69825498701903) (lf 69825498701903)) (lf 3244303)) (node (node (lf 32437539397651) (lf 1144008871808172062) (lf 32437539397651) (lf 32437539397651)) (node (lf 918844288368394372) (lf 113257751511118) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007725) (lf 828744801116946454) (lf 1007725) (lf 1007725)) (lf 3318163)) (node (node (lf 11342766245) (lf 1135033558256893982) (lf 11342766245) (lf 11342766245)) (node (lf 130306960662733) (lf 9372026978707803340900) (lf 130306960662733) (lf 130306960662733)) (node (lf 141303419363537) (lf 140751985180760) (lf 141303419363537) (lf 141303419363537)) (lf 8926167070))) (node (node (node (lf 1253511) (lf 131950456012912) (lf 1253511) (lf 1253511)) (node (lf 12550840499) (lf 1135006070466150452) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068102) (lf 1044959920468590648) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 141304224719069)) (node (node (lf 10134659219) (lf 113256140750876) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 8412643151291691417676) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 1153042460281896972) (lf 827491) (lf 827491)) (lf 3309861)) (node (node (lf 52231030431771) (lf 1035930175722176542) (lf 52231030431771) (lf 52231030431771)) (node (lf 8486466157489772093574) (lf 125351037239380) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 972862188216320026) (lf 1859787) (lf 1859787)) (lf 3457387)) (node (node (lf 1417387) (lf 8412553061706957799468) (lf 1417387) (lf 1417387)) (node (lf 100949364644900102929465414) (lf 124807187365900) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974965) (lf 7231952435987167510576) (lf 974965) (lf 974965)) (lf 1035922481221517356))) (node (node (node (lf 2885787659) (lf 126450682544156) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447573) (lf 8486421110491804434490) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769369) (lf 140752723673156) (lf 66526963769369) (lf 66526963769369)) (lf 14093884496544902398014)) (node (node (lf 83572884127876) (lf 117655797940252) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 1026932871938179148) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 7969669061156398088212) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424567)) (node (node (lf 2885984291) (lf 1035941170838618142) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 1144046255204073556) (lf 14564335817) (lf 14564335817)) (node (lf 16980517101) (lf 1044931881311469616) (lf 16980517101) (lf 16980517101)) (lf 3375481)) (node (node (lf 11068532857727317475340) (lf 963864884700430380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62127843434573) (lf 124807187447830) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 7969876246530466807864) (lf 1859763) (lf 1859763)) (lf 102263507550266))) (node (node (node (lf 81000834017446539126980612) (lf 918833285130780700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825524759) (lf 1080966172667183162) (lf 3825524759) (lf 3825524759)) (node (lf 1810525) (lf 17181728862) (lf 1810525) (lf 1810525)) (lf 17249042672)) (node (node (lf 5972893717) (lf 131949449314332) (lf 5972893717) (lf 5972893717)) (node (lf 21475344432) (lf 9372026965513663807564) (lf 21475344432) (lf 21475344432)) (node (lf 66528037642343) (lf 936852086518841364) (lf 66528037642343) (lf 66528037642343)) (lf 3375437)) (node (node (lf 8412490009117514285188) (lf 1080981565829988382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132727140421) (lf 1135024762164019286) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194343) (lf 17181409440) (lf 16175194343) (lf 16175194343)) (lf 3359103)) (node (node (lf 11879669903) (lf 8855473077860397006892) (lf 11879669903) (lf 11879669903)) (node (lf 1080978823225868432) (lf 124808529707088) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16443547829) (lf 140750643232836) (lf 16443547829) (lf 16443547829)) (lf 1135019265209892940))))))
set_option maxRecDepth 524288 in
private def p28929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fc29a84749c073e1c527856b1c0628f450f848114613e1e3948a11080324b431785470a6a08f41768f870802101451b8a310c2a17c431a8e9b0ee211fc3c084790dc6045c1564f878c5e14d423a847d08fe045c7be82ad1f0b0fec3b84f8388fa17643384f818c5e0b847224f7f8ac219fa7bec62f0a8e18e2701c6730ad615b43218645147a292450f89b507ce08947018dc11ef702dc1ff8f7980ae08d27bbcef70a893dd62a78ee09ee71dd439144e9898213a27b8c2f31ed93dbe30585790cb53db63168e4a9ed702a404b4f698a7e177423d4f6784420bfa7b2c0e705153d8e19584e49ec305546bf4f5f8912156c03c8e889ebb14440d682a69eb701e418c838c9eb30f6c27c85b29eaf157c33e46938d2600ea720c543039a073c7204f5585ea19ba345c68b0d8d3d4e2b085b29ea315d432d4f4f8e7e14ba7a6c5810cd13c562b183731e293d2e2e984749e93039c6954f478c3219a27a2c62b0c1a197a7a1c2cb1e83178412282471e073c0c23e46838d061dca79fc3df0b393cf60e485449e77072417a858f0ce2176c1654f1383920bd42c782c31cd7176c33847299e5a1ca47898e6b02aa3ce66d08f378c8e369279ac155193d198631686609e67073c09182c89e63014402a81529e5f15f43304f2d947a223c2428a308e531ca47898f2b82aa3692794c5810cdd1ca649682e70e520bd433c4f2785fe3c963b987750de13c8e2c18eba8e533c4c0aa8d868d0f1a1c3944f218b1e19c2735cf131cd53c7e06380f29e3b11c432b4f1b8aea3bc2232c44d0861118e231805508c93c663bf868b0e4212e2789cf13146e24b424e8a3c9e273c4c528892d1e32163451384a114793c667898a510c323c5e17a8670888f18ac31c4441888e17642204f158b0615121b8c37506e20062789c92d094628f2319c62d0c663c4676a8f0f8c5a182c2bc865c9e1b13142c483370c3613da785c3691dcd3c262f88a308c7b17c431e4f0785ea19aa781c3791e053c1603881211e070ddc00c436f86de0dac00c4f0188e20b2277fc5e31dfb01c418780cf00313bee168856d03e53be611285988e731ce43c24ef7898e132400c4ef58c1a129432d4ef38e9a1c12778c60f0cb53bbe2a783df06ce01e41c54eed8b323bae3b987750e8d3ba672787449dcf15bc75d4ee58aea3b8e316865c9dc308942ce4edf911e12445184edd898617ec2b284dc9db718b4174865c9db3072410d4ed7898615a475d4ed59d9e1dfa39cc7650e7113a619584e89da7152c768c62b0c69196e316865a9d9f1e043b84ecd8b16063a765c58b1d491a4e3a186929d930c1c19d4277804e067c0b0818084db09b42ea82769d8f02cc0ad4083804607ac04140c5880a11da061c0c50186178a762c23f05853b0e0338ec1839615126afc5db0bc210fa6a8cec11aa206746af4ec18332066c6b74ebf804a043402c44f1898a13c42a24ebd82c205fa75dc1c30a89037606080dc9d73163c17b4eb79d52021475ac1bf0ade3ace1b685449d6316ac1ff4eaf9b4e16546cc4ead898a185c2f14eab83de3aa601180828d771dbc35d4009806e0022752c19f1d493a9e08881589d4b00dc0b0818e8013063c00480588df700ec196868d0eda1bea372c6e50eea1ada751c1c303f207cc1648063015e0212750c5650bf6194274fc62d0c1e0bcc3314e9d86c2016274dc51d0c763a663b8868b0dc61d4c155852b0b99147628e85230b9a0aac381c7570eca1b9a364c0bf01c11a1624783190bea01e425f84d30e621a14364870303be3a5e296838c8e831c1c29786870e813a56201844d085d3a4e22684b89d2316441ec4e8f852e35c2746c4051cb611f4745c37706750fee3c086e287ef0fdc02883fa9d130f741b3838a9d0f07340e7815782ae11f2356c6ad13353a1619980189d070f7425d4e8183920b2a0efc55b03bd39fe14782fc9cfb08fc13a4e7b889a12d226dc4c309b539e60b4822103b539de1b6847a9ceb15ac1b686571ce7174c23d4e718c5a0bc408e8e6f836e0aba37bc78b05fe1a2634486f68d5b1ab45d34e6d9c9e1c82735c1551af539a6073814a9ccb1014731c37308e939861b9847c9cbf17cc2ac86349c97183c32f4b55855a170473048f7894618b408e848b11ee1a2c3b886370b7e170432f82ad15e71e0c522c7750dc923de31686e30efe0ab42e3865e83bf01e40ef46ad8d5a17ac5aa46ad97560bcc47b8aa71cd2397c5d48bab0c06128c316865f0efe1a2c3568e63148a08fc2fe8e650a6e15ac2b682c915e6392c4ff4e658efe1a2c3908e691cbe2ea45d584a30cae11fc7324e639756128c301862d0cbe1dfc345875f1cc6394a734ce5f17520b3c33e8155148a0a6414f8d7091ef2eac25186030c5a0bc432f87830d061b9447b823d055923de08e88f69ccf0f7425a4e658972398e22a8b549cbf397c24588f69cc30abc29186349cbf2eac30184a30c5a397c3b8868b0efe0bcc32f4e5f8bce2eac31686369cbb11543124e5b86e60a86202847c853f0a84029829e9cb3179c2ab86349caf11443038e558bda394e14c86249ca31bbc727c7810efd393603c8c929c97045c47b84891c9301e40984e47880a11d2722c23d0555390e08b8e4188f6055e205840d003105560aa804d02ad0c3618683409c7f12641b3832b077d144602680530469143e28780570a21) (q (ReplayFast.packedGroup 6 0x18ea7e6c56b092a193a3a9c3dd0ea53f2e7c282ae9f8716347a34fbb816a054a7c8c687096939ee2418e7a9f17069c0c24f63835e144a7a7c4431d6f031c0764e9b8bd611543104e8d8632133a737c4510c4138fe0d7851687a314ec1e84b55860e0cf23c0c58d0cd1000e001868c8eeb113c310476d8c563a6a116c22d1f851d962618fba8a3f008c75b451d8a3e14723b1c62b16a91d763088f628eb7122c6bc475980723a32342c55b0d091d4e2bd8e3e8e8700b47c5473789823e420dcc01f03711cbe3178e6e8c7318ac31c429d820e0a72273c4c109cd0abe31782ae899f12fc26740d7803a035a272c4c109c905be00f816e82e3007c0b8416d803e05b203fc01b00fd01ee00d807a80fb006c03e40e9805a03a2046c02b0119023e015808e831300bc0c440d9803a0362196c0310659197e316865e8d5f1dd435747018eea1c02388c7750e211cae3ba872e8d2b1e0434a47198f021cda37ec7810e311ad63c086b48d371d0c34d46a38eba1a8a37cc75d0df91b6e37c86da8e2f1cac38b47078e561c1a35cc72b0d711ace39586b28e9b1d347a7474b8e9a1d2a39ec7650ec51b5e3b286d68e271d9438947318eca1cc238fc71f0e791b4638f86d08d871c7c36146bf8e3e1afa001c76d00051b063b686c08b9b1d6c2e646c58eb2173234ac7530b9906f636281bc80771a5401d468f8d1e00ea346c68d00753f1618c85530bea0e3403a81f902d2134a797c62d1e5d0aae31782aa855b18bc156463b8c5618ea72cc62b1cb1198e316866289a312fc26844d3897e134a745c0391d150f1601c83c49f8300cc7e0476f806a1dba7b5c0331ed53e6e2628f9a9f6b0fb47da47738ac21dca783c1bf1e0d3d562c78f549d9b00dc7664083815e020a764c0391d913bee0e18efa9e3f00d478f4ef58afa3bd275ec19f1d79037601280dc9d57018c755418f806e063a19ec03906790d0601c8340867700e419d433980720ce219fc039067d0c3601c830c82ff009c0bf4e75892a39d2043c023010d0216011808482cf13240b34311898e0c42070c02501c1037e01280de89ef131427b46c9804a1b22077c03501dd03ce01a80f281e300d407840978066025a044c023011103b601a80ec81c7009407144dd8986137227ac4c509e913ce26284f282fb009c0be4185804e06120c0c0270301060e0138182864300a4190431f80520c7a192c02906490c8e0148322864f00a41934e5f8c56397a26fc4c309bd138626184e09f4300cc7e246818ac63e82001c681000501b603685449f8f178c0688fc69f93101c20480189f8f150429f80731ded3f1605583c71f813f0e0df80ab0162086475281f4878b0f147454fc180da025a7dfc36d08fa0b042a24fbd807211027ddc4c90a8206040fa43c186ce0f741e04fb98226056a7dbc11505393ed62c18fb386d20f52673cc9519ce04b46c24f739a6e345409b8cce8ee7160c1f685b88dc73dcc3b946358c5618d2345c68b0dc53ec62f78551097e18ac39686d30ee2134c12a841b0c753ebe2f785511da11b2e3a686ca9f5b394417e46378c5618da767c1e10a891dfe6768ca1024e34ea31ac6351d9e1dfa385c74d0e153eae64981271a5d3c463158f110c693ea621985e29f4b05ac7d24fa7847609427d2c555097e17dc11c828f09a21cce12887330e9a1b627d1c1b71f013e860118027045e06fc0fa4f9f84720a3c14147038e061732612c19318493e367c6803a9f3b07fc10282ca9f3715fc27a4f9987f61bba7cbc4811cf53e5624b8e649f271d343994f918af21392348c75d0d2200ea7c7c7310eca1dda353c76d0d4d1d563ba87550b993e3634b868e9f1702ec074476f821203b236fc7650dbd1d5e3b287570b991b563ba86d48d2f1dbc34b4f89822602cc02c46a98d2e1dbc3544f87948a1b7235ec75d0d793df672882fa9ecb045402c4f07845e3b7e2c2821a9c9716341b98e458ce2380e2ec84749bfb02d40ac805507f918e62ac8638948f163c783466b8c2e161c3354a438c5e0bbc725471b8c2a3d920dcc1b7037205b2200c7650e350ac6158872914210ac65218a310802293c5238a370562193451e8463089a382a521c401149e1594521856b143e14d4518831905621f5c23a840b064a3884247888e948f1004527856b143e157c524856514860ac429a87d7080a11d4518864d063228f41f38e051bfe0d6419346ed8df21bb239dc74d0e7526d6231873f889a38e2382c62f05de3912297c62f047a0bb4155437d8c5e3912158c2b10aca15ac322864306fa290c50f8a31063214d43eb8dfd064a102c23a42b186fa380c52887291422151c2998531149e3df43bc874d0e661c1439f89b50ad2158c2b78a431492287c25f85ef0aea14bc51b8a3106320ac4267852d09f213ec1c38a4707be186c513833709e51cfe3948a1106fa3df43b887810e7d1dfe3bf86e30cbb18b432e85c705551cfe3718e0314a21ca4508888f1ce224b2158c7710f021b8c7018a510e52284431685350a5e28dc39f85c70562045c150473f8efe380c76d8a508a5f1dc43c0877f1c0629443948a110c5a1834177865c86fb380c5288f87080a28dc306837d1dbe293a1bece0314a21ca4508862d0a8e15942af856b0ada290c5248a1f136a12fc2ba81b705ca089432e877f0f0e1e043a686c70e7e07741be852e9f0f) (ReplayFast.packedGroup 6 0xa944be829709fe37ac1b08df699ab023c1da8fd9203e164c19f914d07fa02dc0558dc5077a33528a6c08f07c605546cc408f811e0f9c0aa8fd922a6015402b82a501e236641af83611ac245346cf8cd31b4e35c48abcd190c3e050c8aac4291301454e04783e706f605542c98d611b321a7605b83fe811f05547ec85930d3a023a6a7c3a107fd1a766b0869d1b3212c46a78d9ea2a3014c2344d4fa03e163c8a6866f19a608046a7915108d204540848d7104fe34628a8c05506c60d540788da71b2234642718143085a25f234ec0af1812407c8a68cd30b1e19bc10081fd1a9e0e541ff805506c20d4c1af80f11b4e36446cf8d1909c6109c0a1897c811f05540478d611942026c8a68cd2811f05547ec859320c245346508cd322a635c48a8805b011e1a7434b807f03a214442c780f10cde3464100827f1a9d454e02d81ad22a2023c34e869700fe074428882a4a2a304f40a18d3b1e3e34628a6c58f040a19ba830c1551ac13ece2c68fb293b7044c830914c93a7276c22a845113a5276e4ed844d13c9453e2b79098a29b044c234514b87f6452637782fca28f04541525145880a10fa8a1c057009e0ff28a0c0c70edd44fe05f80de9ddb152c776513d9cfe3c9489dc54b227317cc76851378a6a150c0f951358ada17f432b4395872a0e8c2a251339b0e050c68840d9819a178a05dc0bb01b1135e26b8180a253030406f4d49a2523522898c39b063d44be33e8d88a25b0cec28483fca257018c042512984fe3592893c6970d39449613f8d48a247018405280968cbb393c1fd865ca2431bc43778a451c9e197288fc62f0b861d3437487870cb9170e2e185c9223b3b8c88dcaf30555446603280b101093bb6776863aa1a30dc48685117835205fa88ac239051e0942889c5f12223120c31b510f883a1c443b0510d9f0a3e8a885c6090c45442639e8622a20f146c77151058d2a1d7a881c23d0ed944067c784cea1ff171c15550fd821a097c153471f821a09d2283c03b0e3e141a87dc05500ae0a9287ccb9909fa2e22875c04f21d543de2028442a1eb041c15250f38ab217c476850f1a1e229442fc8b62a1e317ac2f68a32a1df3f2422150ed8c163c3c39c8736a1d7013415250e980aa0a925aac35116a9439e39e87849c2f05740b64dcd9c2e37c417c8dcca1cb1984871ce6d0975438611f90df83920b2286ec10f01c5436e76a8446a1b3091c16450d7889a0354201841ea1ab02b404450d3820a03c2868c5890a89433e2fc90cd851e08e4865c0d504a542b617390aca1931a1c25c50c79e4a39fa857cf1f1a21119622690af08c943162f38636a18717c435346a58aa6134a34dc69b0d49430611d82aca17f180c32f50ad81ce185485650bd851e359285dd0b9166e11545bc50b988a211345ad50b7853e359285ac56d05a21942859c557088d42c606380eea15f12e437e8720a15b0a3c11c8284a1571e243bd86610cbe146c2df863aa15329bc1ee8a60a14f05a42684a25847e2892852c5890c360cdc27950a382d617dc26850a18bfa194284fc5230c7542760df81f6a13706fc10d5099837e151278bc58f1e2d134e18c84d29d4705ec13a4a2582f63a8a50eca1d07ba289284bc2970c4942566c482b71a75424e1b885449fcb17fc7f250918c763b5432f508f898a423630d85e2a04b1624812508b8ace42262ff84daa10f17cc3534ba78c2618245d350858be618ea841c0e7089e10c2840c17b09b941fe30d84f4a0fb13043098756a0f717cc31b50798e7a189283bc5e70be22d6a83ac6950ee11c6e11e871aa0e7015c029846a88cb100c23250718bce3f42837c54303ed41b611e82aca0d704240785069815a0eb2833c04f00a6054a7bbc12302420b047bb506580a20c8277fc6670cca3bfc75d5063822611ac830c05102b1417e0aa8da10c8e35ea82ec46320b705546ce505982220a9282bc6870ed1415602683fea0a704741565051847e09c2827c6190ce140862559020a09b0fec39741f183e21512825c10501d9412629f9034a08f05ec2b484e0a08b01342355043859e195a820c5910a8940fe39e86e6a07b100c20e503b8c1a113478ccf190cbd40e615b82f691ef0bc447b503783860b0a81ac23f0bc540ce2f8844d206318dc817c6e3097140b63c186830c7540ae2a885ef0c7540a60e18ec4a037180c80d502782e607ca812c337079d408e80b84b8a0430bac797430b86160c7a80fc6170b0e19a280ec5591da1406e175865ea033114425c46f98df21c3280bc7230e421a0c72790158c76404e28d865aa02305546c447158632154c2fa8403083a1c543878f930dfa133c217900f89f20ca4279500d89f2402e2258620a0133b5476850078e2e1dea802c30706713e462438fd107ba3e443bd50039da240067c282ac9fff161c30b84f709e6069428c40918396024410d4ffd8aca17ec3274ffb87ba0c6470d4ff98e321d7a18ec567063a136a7f1c5651fc53fde34187609feb06a41524ff3818e041c0764ff1822a11aa7f7c5e909fa188a7f6c1b10a2d3fae0e482c29fd3369c6cf861f1ae13f9e27e8e8d8aa63a327f2c17b04dd1a9e2ac863a8d1b1a9c3464fe38bf6136a7f0c56b0c9d3dae0348f6a9fbf01a404b4fdd8a6a193a7edc0c702493f662c78f469faf163c3374fd5899e3f4e20e87170e693f462438fcf8aae))) (q (q (ReplayFast.packedGroup 6 0x171420e526f844a4074936ceeb0b3949ae1a9833a843b163c33485d70a89085610e853d042949a61b6856b08ea174c32b51d38aca474a933ca4520d9459e2549166a4cb103423a51679ee2459c35c8788a4c7004400a840b024a11ea930c0631d513e367c688cf091a22c27c6c49309222b22196ce4f1de902ee07b80ba81b3157426e40cf819e0362182c30506590e561ca808480fb049c02e80a11f1a01f292fc11308d549761b1846aa4b7092c14f524f824e493a92cc35d0645495e1d28084a4ab02b40425253815a3aa2928c30706a20c7a03ec0a1070201f2927c05d00f90d1e30c923e865b0d1c196524d814e0562925cd9101dd492603080a50109491e2c6866ea46b030491a42638186037a12cc26304b2178a1f4c347076e0fa2758c3611d6108ce2b18232a48b02947545243878e0f342a2524186be0ffa91fc58d0ce148f62f38ed08cbb0b940db865ca26b183c174828f1efa3b8a104c2d3226907fe0ff82090a8902f605e824f01ad48ee0ec807ea473013402a83fd0ac20fe291bc6470cf148d608780de82e3064c0ae81709d3b02dc74e513186b244c2132c26523cd06062fe85fb030148ce0f981f9015e021214ec1ad053948c60348ef6a45f0b8454d522d8b2a2ffa5a5c4ff169548ae1af846aa43f13ec57a4c25a43e309460d52298b5a143a913c027004607e2912c10f08d5488606f8270a27f040c89f411182224882911c0b30216056a910c15517ed43a626284c3036243a428a471f853e1c7c152521f832e06546054c138042007c609521d821a44a290dd0e71e1d48661d28324a42f043490ac1ad0549484e6008c0509622ffa1aac11506aa11aa908c04f009a0a9a907c05500ae0a9a6e2c5491b8905460828150a41b042c0714bd197a2482e06080e0a41313fc28188eea40f0d648fa51eb898613248f5520587f61b4a901c00d010948062668bfaa3ff191c60451fd8bae177422151fb990231ec30f8c429fab154c18c8fd4a3f3317c20c8c7a846708cc2dc51f58986131c19151dd82b630228edc39b06b20c82088d1dd0c8e0b4c26284c90ada302408891f523b6310c0ad8053020a2f9c0c7827f184d08c611881b10b6947de13f8bdaa3c300948f051f5808a011c0ad51f391e223fc27d88f8a3cf04340714111a3ce0444022815a9a9f02c46a751f181620fe28f7c4a512b947b62558b0ea3d706a40c051e98bee13341284c7797ea2fb41278bcc97cb319463b842b17c9479e8ed8ea6a3cb08bc2da51e38a7e177423e51e18182018c77b51df8986131402a80530a25477629f85dd08e9476e02780b3015a1d928ecc11708f5475e3398f4ca3ab02dc1fe51d38bf6195a8e8c2e11f463e6417f51cf8aea180c7714deb8bfe37aa8e6c307064510f61b983d4887710ec21e85e2a397068c0c751c9848a073416151c789c206ac26d51c58ade07e28e1c10f01b9456e2f4915aa0d302d48344ee988aa180c77484b88b4316a42d08544a383118c6ce4e878a863a1a8dfc0b31f7141e61748f6d052e41e43c25177863245da8dec36907da40928ddc67322f546e6084846a8b7b157c16790a08b7716f429885ba8ebb13043ae51b78cfe3f0a8dac683227546ce31d8ff70c4146c68bf8596a35f355c6c082f91acd46b60738d16a3570ca41ed83ce9beb34ac6fa91a9820e03c28d3cff70c494696320867ea3471de43a58596a343061c7cf519f82aa365a8cec63b0ef61a1c25d519b8896110a8ccc6190b1a396c15f8670a32f0ba48cad0091dc5464e19b861b087d4646804865aa31f140c310518d8ad6462e24a8656a3131bb43c58ee2a30f0db4150518586e60f3a8c1c6730ca11b3634b86cc9ff318847fc84e4a3033b8c29482aa88231b5c39e875704a61044312517f8e7a1d220edc22503b53e9e14c8fa6a2fb186c2794ef98a9e3be28bdc5811e8d45e68738ee2a2ef133c1c387070e6945d61ae8326a2e708e434a517186563bd425287870e160efa8b7c29705c23e8c7cc82fa8e9f1c1c3a7516d844a0bea8b5c1b7055545a627c82210b3137162ba86030a063714771516785e639a28a6d14d0f0d1bde17586f71dc5458e11f9162a2cb1ae40a551639cfa09bc08680dea2c3152c223515f82f615a40f9472b8e561d1a884d1090f09457628184d122b2188a8adc503099d45663958760a14f3e4c853515782263eea8a9ce4f1dc545462458446a29b1d2c2cc50818c1e3b8a774ce6d0cb537de20285e29bd715a48404dc59dd2165a31ec4830c792e2e3568b8a81d7004c00680eb21dd364606580c90bc5335603080a51d52021489186fb86d216448a743b38a6214ec1d643ab876614d41d546d1874e0e642a243d789c606221e8c5ff09c10d0e1e883d68453161c338422780761b44115408f82aa36940aa8fd9203e164c04782270452366475784b11b3e454428b42299fb2023c0aa8c09044e089480f85930b1e118c6cf8343009e013405582290a2e03c466991571b4d0d0e1fe83ff06d2453c4e94229809e01341528d70844f023c0aa82271b323abc25883631b3d089e1a1805700aa023c114822702aa0d7c1a9835919aa0a946b88d9f1b22363c6e2810100620c1401086fa9b8b367c2138d9099ab023c1128fd90b260ed424c84a107ee163c33489130bae3ad2047cfd9203e023c24c83e30942335402a80571302) (ReplayFast.packedGroup 6 0x50c66653239992343c0a18d7aa60b33e420b841b1bbd33de2fc9304999f333c68a81431b4133d667a841519ed468630491a0a64334b46b6813b1a1932266e984171ba9320e64f8c830286322298fc1c3047e0b341645029859a40a279fc5771e7d4c76753804f20b14c5e74393169f070b2c29e85431f054c6e2ec847ca6330bd474053179e820b2298ac24701c20a7c679515d8a924572989cec3010907e6919806303f10c261848544815f02bc044531186120c92987c16922c54c3606a8cf282ef05dc00c530b86120c7a984c607089e1892983c4f902d21372982c0d504a60bf436a86f0a6070a5c1478a50a60300e419a8018a5ff015c23352fd8162498297dc1af04694af695e8474973b13fc5ce4cf99bda33e420c8de0a5f307dc9248214a13707dc924909aa5ef494426d835725e14bd605b8234a5e7357c3b78448a5e3471c28b84daa5df1cf494f52ed8a9e0772975d17f253d4b962b984ff25ca4a7a974d17f0c414b9e1528272a5cb45fc77c4f439d0e3d0a7a2c2eb09523d12971c5610b060da47da83cf248a47341d6508185d24202910c3690ac23ed492283aea22f018c04350a78a0617a42a4914d239e08843c390a703e539f611f9221018239f488b8270a44308fc8b1817f00a606a491052e18ac616e2813c1c1204d4b7e08380eea5bb072476252db817e03ba96cc60f1c9e0fec77185291f014b5e1b685611eed4b567d7877107f6393c2f7855120060abc2e385291dc516ee11085baa5a715442f784d0a5a3140c94f52cf86da11e2781c5e104863c0a966c3731eed4b2e30185e70de21bbc3418e4f220e3b42964c37900314b1e205837708e94a7e304929ea58b0db477352c3804e01240128047054a09b2960c71f04dd4afe0b98166a57b17742a252bb8a92140c7c9874b22b60dfc2cb452f9da23e1429752b98ac64ade0e181f2a56b140c88491cea40b06c428c514d8aea15248e7850322993e9e0b592ab240a3e9a959c575044a44d2958ced10ee20fec172860f1f0214a48ca52af837e158c2a252ad9da23b547b84f238ac60dcc79150a38aaa17dc281910b22b2428a829c23b20a54aae11d916a9697140c5a5510b8522442a868c4c521a140b62a5902ca013152c80450798c0641e2896c353225940ce2419032a077126c81d50838c2a420a382c60f0e0940f62f8903ca4df152c93740eb808e03aa8b8c57d22e1170e29285c28ecb14cc3b252a3847a4a8a840c575210149a624a9268817b03f405e523b813e48ea931c37724c508c62b1823087af06541eb52a989463dc27f7c6051fdd4a46084929086770d5c19d44d78356135a70bc6191e2d064e0c98e16a2b715248ad475d8af61d72861c49121851d0e07b8742a54f182c39b524580c24912952c10b225147361a891cca3130d6c8fa42298c2e08a2823c5ff208d40161a89004878b0d4c1e24ec986a23b2275ec0271d791c1617791890e094a8e0db82ef055549fe284867ca05b40b4840509d848649fa804d0092101204e4098b430a962d1c2a68ac9092a427294fc2970c453e9e2f68fa6a13b204c5a18549167e153c4ea854b168e474c1688a7905c2204c5a1854b168e153c4ea8209145a152459f909d16922d142f6829923a60b4453c823b0bf6130c2a68ac90a8e148c15586e707f61b5c3778fa705f605a411084e10b1e06fc1cbd14f072e07d284ec8131686152c5a3854f13aa08245168549167e474c1688a790476153456482e5223a183494c8b34944b19cc750450d845e427218ec50d0639204e4098a251692160494f92a5168d4a7e94f8a2516924a862e791d6a53f28945a4867325422cfc2a9929ea5434a9c51692a114f2148c9548169168a17b47d392a30da54aa62a38a25169219cc327881302221604270822f037e16e40fa85450162019c92b52a7944a2d244098547254e2d1c33990a185a64282953c813144a2d242c092a58aa2155c59f8ac909863ad2951c3fb1f014a864098a25169216049508b470aa2155c59f8ac906da3b5a950c813144a2d242a382d10ce62d1432885fd253b0a7c0aa82971ac528965128a79047a0b9494e4e43a4a213ca512c8130a36151c4088e431592155c2a98b47167e0b441748b450c063b8c3c2878b0dae1a249508a251459390e4098e43168e154459f836d0b0a3b5a721c8130a360b445a282e90c063b8c3c2878b0dae1a247218a2d2543070c2a385ed05320bec11081f302d24452721c4950411204e2c289d50ab22d1c950867316922d143018555167e130c2ad8ac90a36151c291881310220db424a85450392071c0e58a7905ca3b8c3c18a451c860aba950c9d50aaa2cfc2ac8b470bf6156c94fcfcd15914a76307911d8a36148c88e529b874216e294cc36d1c8d4a5e14b82fc9ecb06b47b25295834e05f2949c1af0a314a4621c80ee84cb0434132528f81620222132c26504c5422601680fb0d2113be0be908902fd08460e5821100d90cee277833aa51b06942768514a517158c2db5289815e4982943c0b1074244aa942c20d0a894a0e298853d03e53a760d78e9c80e301c40378544a50302d41ff527f8482006293ec58306d215842a2527b82ae3e1e0908018851708f41458f87055549e614c8faf1fee3fba93bc24104860dc293ac56106d207fc7da503d891a40f2939c367070d49c622a84830c4a)) (q (ReplayFast.packedGroup 6 0x18c42f584911c164efc15e82b505723e0a76bcf4712f11e4e2c086cd1e8e17ac76b87930cd14f262c086cd1e8e118c9bc844f1a530a5c0738df1235234a29bcc5eb11ba4dde248933b852e26361738637105b3c9417e41bb8bd612440dd8636905717ac5438795889e4efa366c6730d9a26340aa86730d9a16042f5879508c62dbc2278c0127764f5454c47958ce61b34416882b0b0218643ca8a9906da101433892d708f91e56475875585c6047499d41bb823a0b8c3b8877b0efa0fec359868903751b362c085eb06da1b343aa93d326f21e5424886370eee1cf49bb53798bd63b5c24886370eee1b5c39e934d26f228d276bd3a111b91d56366836d0ce615842c085eb02aa4f4c3aa8795092218dc3bb873d27920a7c14b8d6317ea3aec16e4795910e237444e829926121d843418e5f1f5e21cc76b88e28eab118c0aa85eb05520b643aa84910c6e35dc3bb844f0dae4f3a3aac5eb110e237414c84030c0e4c243aa87608d9b17ac9e986cd10b6124431b87770e7a4f1a3c9c5eb092218dc3b883fb06da17649cf847c8d9b4f4c33985810b260dec2f581550d9a124431b87770ee21dec3be87130e7a0fec35986890f261e549eb93d985be4a5a9ebc5810ce2175c9eac1c91d65350e2278d768f2b118c2f58a870806113c3ba8c011aee107475982db0626411c0f18a91099a350a3c9c2e3023a06ee14982fd05fe0a6c0dd46cda7a616042f587930f2a2374366889d27aa1ddc80e887320524b5c98f53d5889e17ac39e90968d9b4f4c46e84030bd606d20ddc09f055e1cbc0dd822b0d9a01fa9e9c36d0b02186433882df1c8e11fc2f5937d0c6d4f1e2f593c712f14f4615e8544a4430fb491053cfa69a28d23aaca450c5e08ec17185c98b921d529e6cc3522e54f2e28485b6a6ef24a49bb8978a7932a1c9bb8a0ea78f113c84b42af85c60aba9e2c40b081a4d869b08544a66315841f69330a7870c4c887c5eb221e425a9e0c3ed06d20eb29dfca990c6e4ef67fb9096a5db0b440e19315053e33cc90582c88b9706dc11282ff0dea1bcc37886cb0e262914976872f0556049c2e5841ea7770a5c170909727731dac34482fc8d1b1a3407453b7859e4b729dac6d103ed4eae9d584bca767415c25e503fa12e40fc7d15173a2e6425a399c2990e654d1e92e8363268d45ce8b9875ea7630bd47f551738c1245ca882c62f047a18248829096a75f161c27950998ada044484c4e019c02191c71353ad86b60c9a3a0c74124e54eae3a587269df315cc27f86051df14ea699f89149fa7120422a85eb22b6140c7e98f930b8a1d9c31053a7a53e4d9c9848a6b09f22a4c8528a8686bb00a401384e086030b9c180417782ee0d7296ec2f525b94e9630c843e9fa717ac18c8fd322b54906920835f2089425e3049096a7472a5499b8a909fe3483c7f853a1880606d29cfc11726a54e7626192589afb187c6be539b87f64d4a9ccc16103e94e5e246849111714e4e9c98776a72b182431253938e7a4c2220ac621082a133a9c8c2e126f939e673c84dca20713f457c4e9985c2440a28ec5d1098639f218bcec3010d0c5614b929f05f613e411085b68527047409841b58c560b8411e86150a3a3a6476841359e06046e29f85e2823308f42f88314800701e42ab85f1092218dc3be86890ef61acc3bc86cb1de60bf409882ff026a0a3414a82930236046411180d304e605a40ef852d036a0e3418b80029e070904781538fa13a178a9c6c11d26a5172629585c905550c562018314858f0b2c163823f05b94e2e17b8d84a713049c64e53878b220f529c2c3670e991db614790ca862b18543b64003862a000a9c1c1170e5d4e0601b803909ed4dfe2a181f4a6fb1df43449296a2071824881537b85ce0bf29bcc29726114dde14c9308a6eb182411c8410a6e717fc81a51458c3245128b6d01d1e4a45b29b8c56909bd4dbe2c7904ea6db08e4974536b85f236129b4c56709b5108600e802108414d9e27f86050c45480e02692028187030c070536586e611e29b1c40d26c3072c0e38018a6bf0f7c939535d819e04929adc26304e51c0e317823d1f461854381535986f20ddc84e801902e609ba18ec5ff06394d5e2aa84cea6ab3e8c81f929ea69b0a649a6535385c241b29a8c41d0d8b1c5c36252e98bd61b5c39e841104a6189420b8c388eeb17ac3ba4ef9a5d23be2984c5eb26114d3e2c883730a894d3611d90caa2b70c648ad534b801a037a9a4c591079d1dd63038774a68f014c28c47338a9e05ac281915d09a2171c39953458a92140c2cb52f987be165a395c5770a06152418c83df22b61cac2cb4ca99b7a02bc654523382f64ccc00892329d9706fc97c909b1d9607ca67cc29919f20b8417e52bf84824afa9a1c5870c2e13d29a0d20b19e54c1617e8cf98c1208ec14c862f0de61bc42088a450a563e02208c5eb082133d69828cf519f14afe0e092be872f06fc184856f037e130c823817b072d0c262618569208e0c24999533f844a45ba99ec22505fd4cee14b9339a29641b299bc5eb06324b448ac915a87a3061c27a435d87a20d7426e5335802200540925333a08e37ac1aec35d063d4cc61b483ae9d4717fc751532f8e921cf4314532d847233da759c5611d654cae30d8f9aa653484475341dd80f2156c0ee5327852e0bea992c1f902e63c147bb4ccd9a26) (ReplayFast.packedGroup 6 0xa7c14b8c892629375e9d881709967385c0b84cb1853e0a5c6eb4ae3852e4e4a4dec46315d223b45b88079089e32ca28ec4c90a8214741644223866e3a420b8c171044626f432c82e9052e06ec52d889d00f20bdc5714135826a0a82571cdcf196227b6875808890634a3c21e482f8bd606ec172852b105e156c0db8603089e237411e92d90e0a01e42e686ff0a4e103c1c6482f95ae1e56201870288b705546bb4459804e009413a43278afa0d9c88f4223a7fe05c20efc557256105c60dd85eb0f2a0c9c4188ae9105e2a6c4f9922f0ab606dc77d8609052e08f499f8fa326aa45bc5208b950dd21b9c27c819b0442088c2fe855f1de61b2c36f873d15220a0c84b858508fe116c22c85b711da00ec1ed807903be1afc1c7831902e10c9e0dd85eb13da0b7c1708a5b137a0a5c1938a9526de2a1c114844f1df22a4a4f6c1bb0bd627b452d89bd052e0c9c9d18a9523a6089423f82fb113a1bd43798ef30e7a3bbc9d343278ce60c9c92d8dd6944b272499f8ae293db163c5128fa513da0a5c439933927513e962c78a251f4944369eb8b6a9f4b4cfc63dc9890eaa239a512c5eb03763e943398a25064e3d1c125846327ba31ea7d2c9c9267e4d548b78ae309f208842af86730b693bee2f592ab0dce1b5c9a688ec864f160433983268f2b3bec7d282df0f2a48bc84dd04f1ed2382a3cac5eb05c22a64543848d0f293e9677d85eb21362a6c7d28b9aa13717ac84d8a99091a4df47e7509b8bd64434231909b13e22dbc201844f189a1c0a886c5eb0c32101484d89f1036e182414b823d1f021b9c36f873d050a425c072919aa13717ac7d2c48d27223f3a7b4c5810cfd3d5e08192da9df706ec2f58a5b15ce272473ad10d2039390e07284429bff0a7c14b8df28fcb15fc3f24d058ada3bec2d684dc9523194c7ab86569473142485243279d42157c19386511bfe17f418c8a388fcb142472184da864f45d419383590b651f8e1898319208e2a423e8cd051c6e106471047cf837e158c117909a83771f94301862d278a1f8c24a836d0ad64b2c14b829f037639d416882e90fa21e143c5868905f64db44d887cf044a28ea3e8c6031dc615c495e82bd08f11f3e3e787d10b0a3cf47b48f77186539d624a836d0ad619546188bd19e7a19f23f2d3c50fc612541b6856b25960a5c14f81bb148223b406a87e505a227cc5e88fcd1ffa17442e98b8908f63e9415e85030a8a16145ca4bd183764f143f192cb053e0a5c52088ed01aa17ac86686db0ed612541b6856b0cfa4c245b884051e7a2f4423d47e5a68239d23f1d3c5092a0db42b592cb052e0a7c9ef862d0c060ba4a0087e50fc6283c11c92e90f0a3b8c2b892bd08ea4b1c9b153c5a78a180c9f192cb053e0a5c0dd86791882310c62285eb1bae0ba416e92c50ae23b8c3c2878326ea1a0c44393ef147d4f160dd8b9b278a23b29f1d2cb053e0a5c0dd867927c54b2e965918b28060ba4a0251ef852e47baa02d403280a0a5c30194070aea47bc5c954079f5a3b8aa02c1bb0cf20db49658561052e3cf462190eb1d4e3022a01d2cb037623b49e28b9b231715ac2fe82cf23154f1614b85eb27de1df4344937b131d4b2e0dd85eb27be0db4a00889d2596125476b82090cfa391c543844f278a41e2965c2e90c0606ec2f5867915324fbc24892cb0ee229ac727857d1dc550069ff93de95e72bcc9a953ff852e0b949fed2d922914fee2c183ed0b6d173631685cca7ef447495852cb852e0ba4965863705f61dc41108e4f0ee6420454a53df837617ac54d8609052e08f417088ed27ee2dc420193dea7ef0db472382a1092a045c5cd93f726a54ce6170811d26714f7e9ef85c98c5e29142e453c5894a48845354f699ed24f1423d50f9a1f22e3a9fcc44f1c0d47be96582fca3db47b425491eea3db47b44bc53f78dda1df49f753f58aea152c8ca53f385320bf29f8d1530ee14fbe2488636a7db161475a493ba7ca0bac49d53eb85ca180c3168299047614ac20885c38dce170a2e6c52b0b9a1d5c37685c38f0a4602295c52b0b854f9617282e3131d3cf62c28f3ca6c315648ca407f80b6026c03f52af8b0a4aba204d2750ee5101e22184410bba1024203803926c10ae62be9194837706ec15c8463052e0a7c9f2844f02aa35a29f4c58f1e794f9e8b98a0ea7cb28d44bc823905ce33dc46e53dd852e0a7c2f58403089e30d488253cd8806113c61b93cc85730db415c93dca7c70b646eb53e180e24d729efc761261106ee15c93df037619fc10ec46302aa08749bc4d299a52216a9bcd37916dd06ee15c81bb27be118c24a856b0bfa195c1678a87089e0a5c366893aa7bf0db49eece47092a19fc7ec53d3950e08762278d9e837706ec9e98ed70439382e30c866c843b0db42c78f471c1615bc0df821c9c17118c15482db27ae113c7055379a6f225e29edc58f1d694f5e99f89dea7a70db415c867f092a15ac15493cf8b1e4f2623a92bd08f2103481fc1cb024906ee15c837b11ce40fc5c981bb131140fe15c836d0bd61254723820916d627b4227903ea77f10443bb4fa7889e277a366c0e702aa344c8d48d6885731b3415c8fcd0b9e3d3215cc5810d9a3d1c23182b916de113c7c1c1551b3d3b5e2fe8fcc98f728d45b38fa713bd1e4e08e8d3a85731b342c08f4708c64f243c98ed7089e31ec759885b08c6)))) (q (q (q (ReplayFast.packedGroup 6 0x31049df4309891a3f3a15cc171100a0a5c982800b052e4ff4520417180160a5c14f8fd902e223943238641223d05c60018fd90c32002c14b829f037619fc16c822f0ac606fc2c78c3103ee07cc9a7912304323a940b082770fca135c9d7928b06a647c2005c00302e217f42b6811104120b4c328800b20524c7c2378471206a19945e8400b82e2000c104847f0376002c15c8a5b150e100c22787e3221d0ae615c88050016118c0b8800305a60a5c18493fd16e10ae600581710bfa000c169856d0ca2082423f81bb0ce60ae452d8a872746100c22793c3208d0ae60b885fd00060b4c2b686510ce60ae2363c17b25060e5a184c5eb10050ae6005817100060b4c2b681bb18f620bc99b82b90d8d002e005800302e206ec2fe82d30ada194433e82f7061117269288440861308bc765400b82e217f400182d30ada19440dd86730016296c9d182b9837e48ca005c405000605c408885fd0c32178c169856d0ca219cc0dd882f052e05c42fe80030ada06ec63d93370016238c99c898680174ccc1ae800b266a3c0a0b8c003037605c46598497059a077c33c8e0c83bf0b3496e41718376125c65981710cf2077c231882b1c6e113c9ff8b7083bf05c40dd84970bd639940ef8a5b15322a6c53585570c120ba415c41df8376125c73281710cf232cc00185eb1c8e06fc963853b06120c942e48e2106322e1c0ef8b8882e306ec65985eb02e22a6441586370c320a5c3be845b0a3b1a2416f82fc82e305c40dd8cb3092e000c96393330a3a21cc5b7451d8806113c28e48738bd64e4431b41718376125c00192c726660c9441781710376125c06281170c32116c16f85eb0aae08f4801482fa2ea22c2402c2e5245d200e201844f189a4412363c15508c6350c5b345c995d22b7c5738a5b157a180c2a882e5057105c60aa849711d62b9c5c3848f06323632001c003052e1b1c0b888731362200c4f94171900a17240b8880580060a5c14f879382aa35c2130c6f305f905c620286c700060a5c14f817105ba06ec3238e650f26201403c848f04c232b2402cae91436200e174932c8f2723b444388bf10b61824316823920424ba43c246c782e2000c16a8e170b923d5226ec5fb09b91726001829f052e0c7c0b882dd0c8e05546eb848f1ad50c7e23185eb11ba4f34443426b94760f7c5114261810e445c033847a843b4a3c05785b8800705c42e482cf04d6196433c821d0b9209ac1748603037605c416784970bd6399400189c913e2273c2ab82b8800717240dd8171059e125c0aa85eb04d6180c7328f690cb219e411f82e9052e501c2be82611642257455e88051006000a130c2611ae109ae0dd81710b920b3c24b826b19520c7c14b84630376125c9bc8dd7089e01e424786c6863f17ac47588dd15c64072135c1bb02e21724167849704d60c7c33c8f3284d717240dd8171059e125c0aa82610bfe09ac3c989c9091e0a5c6b5431f880a18648248e4684d706ec0b885c9059e125c2e7826b04c217fc3c98297105e01e42478cad0112021c008831e905f3c5c57447938376125c4758ef91f1a0a5c72393111bc11b1e65e89ed1bd917260b882db0bfa172232ec2250cba1b1c0ee45cb8c32178a2e4c17105b617ac49d84631bae17243238cf51952172c172852b0cb20bdc3c9848f105e384a3c9c79511b917266eb81551df628943c982e10b911e4e23181bb0f26367c03c8fa68b9317ac9e389790c1208f43b084030b911e4e3c991171941289623188dd089e34a22e5c93b1bae05540b882db19ea3e94247916f1bae123c65485eb1d320b848868c7b089e172a49dc15502e20b6c512865912760bdc61a86471b1130d632c82f7127605540dd8e65186a45d42478d84986b227443988b1186e22fa512c15502e20b6c5128647233630d417b8d88a337382c75c8f46a2eb296c3aa894e944b05540b882db03763e94512848f223e45be61a938aa23f186472380c50a7e0de49ae4a2594b62ba474c8a249f4b227443988ed267e3a6463d4ca988c605540dd8ca89ed323ac439885b117e3e342ac82eb09564242799c155092e2e6c7c68da29df7118c0aa93d29df33be44584cf588c605540dd8cf49df30c644714ca9939221cc65489de9d33157c339864e99eb296c543889d1953113c2478d9a99133e143974c37836e156c1934c35a7ca24ec54d49bd8052009467a4915986e30d49f3431f80a2013418f846b19e905de1ae8176905706ec52d8a99091a20aa28ec5eb0a3a12fc882451d9d322e1a22dc66d1ed219c20b8d29d0a3a118c0b88915037608fc7998087137a277c227845a937b06ec4de846302aa375c726885b11ba12a49fc451d8a3a4a72570c29f11cb05546b1451d880a05c46448915037608fc28e8f330bae186c04388e513e632a44f548e58bfa2a4411f81bb21be2b840908471261e2392570c1551c9a2ba45708ca985d20a5c7d68f0e91cb06ec2f588b111da239417482970ab63c3c3c387851f261cf4269936711c6239c2b28f3c922b32a40b88e1708c6277c14b844f0d9a2452654c1711912385c23181bb1df20a7c14b8cb11ba619cc2278ad711ba2dac03c822519513be60b893b71911375e23181bb15ae253c14b844f0d99147611f85fd0a3a178a644c1bb092e322433c8e0d19673e34573848f11d532260dd8171092e32cc2318dd7047e) (ReplayFast.packedGroup 6 0x7ac944508786b600a401980a91ec941062f686d70e7a44549838ee89eb30b9c4984f538ac23a2633c85b49ba720b47d74a338daa28ca529cc91025a338a36dc2e71ac91b5636a82970006403c3b5868926f624c236aca531ba617ac14b80e904721b5427c8e8905a21b6c865911510f605a40b58edd11e93a2611c85eb052e22a486586db8db61dac84f46d58bd64a7c3b086d5052e08e4865876b0d120a5c9bd8866988b3fdc31b4a538bd631145298893092218dc3bb873d213d311633c85eb053e0a5c11c8003188a31049ba900f0eee1d8488986d5219624226e9c29f052e000c22a8dd320c6358a54dd08702d62a6c3bb4cb387da160c7a946f583924102142d2d31f1e40aa0cac451093212d47ac8620823f16140df822f196607da074c29705c24ffc11e90a10c12236c5a4933905fa1bd437986f11de61b5c36f873d148a1a0c14282831f464d4c7c089dd023e06cc291915116ca3a248788a3327764a7c128845f08a206540744e89822215b49a78b0d169217f435582d3041219f48c6847f045e2b5474481f69cf3157457385091cf14ba62289096a5c7179c84b876125b729143418f810a463b42965cff71f5d002e2ef800aa59317c49f744d38bea134a075c03f01d53e362ae8f8c894b183425252bd89864dca352c5f50d490c262f88308a53b15849e04e8d8bea3a32941c4f909fa13cc5d84e1389fa384c7f7527f89fa2e7a92ac55322f948be6d08ceb025a327a701c5310a6a380c33443978b0a08bc1cb51e586be0fe25c3c36d0ad62e1a8d8d24516aa4f028c7c3ed079d3f862fe8fe0a303039c693466d8cd23ae43365083893a420a886d10d20550d762b2835ca2ff140c8b7517d863245f28acc04d07f124a627e892922b23a6a886c4fd2219411602890448e830d9c3a0517d87ba49ca8bac5490a063b2c8bf916ea20b15cc27f9104a2df15dc1f18596a2d315cc2cb515f8abe16140888209045e06fc16993b4a21b3fdc74d4d5f8c32178c2248d5f02123644076510b8626441e27c8fe2a20b46c474d4f3f8a9a3cfa866c57707c64d12800d0010c6d428600184550bd64eea709d1591c25427e8078002a1270dcc61a508d830e32c283ac4f92655412659d80e712e940b62288b3aa01f17ac22a9096a01b158c2c291e49cbb18245a882970bd63972804c49f09462592801c58307a53f9e1ed85b68b3b0f8c2ce4fdd87ce15342ce4fcf8aea165a7e5c4c50b163ad20f9c56303e53e9e1f18afc9f4b127c7414f8d8afe4f2a3f1c7610ebe1a0c72787e29ed3160c8494f339bd645a48af4efba4920f5277cc55727093a2603a8e888ca717f43294ee98bda442a765c5e9231d2afe1f183e7157d22ce240848511653a661f38a149ccf127c7974e378afa127c7744e138bd2154c26846ab8ada42820b7c003168503a60b786ab01d105be0ae816e9bff0a5c14246bf837e161411782168313161410c416f8d861afc0c48fef02dd147e761851e9bdb425c6f0c4550005375e24f8e669a8715f43824d2988ee11e42e98fdc894b15f4252866299f308f417793f699eb06fc10c4cbd8a6a14ec2da4cb3a4920862658c61b0b1613d2656c33109e532a625f831926a131ee9f7811d1f9531362ff8176905720ac116c5b9045a16d261ec4eb089130e6069826c986b164484c4a35898a28d25e8c58b22f92e1e24a8b6f9e96193a5b3c57f0c3614242794b2186e64c6c3c040c9819203ca573c57f10552b8e29d8218957b15d480443d18b0e185c1e84a9b8dae094254cc57f02e129062a5863a947f08fc13a80c122c528ee25f907520550cce1998310946b10148464a25802604921dfc3670b2e403c1df4a2383964d723f2c55f0bf61f9250dc40513630cdc72d422d845a26c2507cd9101e527ce202847d139203124f8c491130d27b65228683213e0aaa4e4c36d092d20ae2ae882a93630d841fc49878aea40b24bcc1b721e63e14155493b86da125472349298bd63f9a19bc61b066e464c48ad141089123ae3018f5091c70fb497145bb80c649520eec079063215547c98ef30d963a341c781dd09f20f6c2dd48dd80e20492439c08b043d20be827853b1c8d20ae28485b4900b14f40fb44db8aba136a401c56303e91f8e883863a86370c6c18846cda58e4b2423a44d79c9e0fec8c0431fa14a40348c942b98ac607da0ddc47f253105c6303844f0806100439e842f201e1dd2005c5d109863af4137400382e2002c00182b903760b4426b800b057206ec0b8800305a204442b6831e89af19f4658431f9e46070c79e8585045e0de495c81f72246147c10c80b11d4a09dc2dc927f251506ee15c8679001606ec24b8cb31bfd09ae1358a1a8573000c0b8800b05720a7c14b87e308c60c7c26b8a35089e1b3449447e39c2e05c226bc0d525d90ae63f1800b052e0ae414f8463037617ac24b8cb3187237b461e9375089e1ddc26b8ad68fc705c400581bb0c32116c14f8297092e32cc06282b71ba905c63f18171150e113c201800b141e0a6423185eb053e24523f1c17108c6002c9ee8cf91469135e1848b6e8573002c0dd85eb143628fc51a9393061105c600184d7022215b415c817115360ba430481bf269e29ac2be8ee30f0a1b5c15c800b141e17ac866889c89af0ae40b88a9b0c5a002c50782390c120a7c14c81bb14b617ac54c86790612)) (q (ReplayFast.packedGroup 6 0xc140e983ed135220e42e886fb140e15541b485610d622ad42f285cf0dd21bac7c986b30dfe13e42678313253a0ea403a847f0526241237fc6ed0f161b9c36f82f10dfe3c3c5d6471b889a107237fd0a51f362dfc0c3871a83a717f458088390aa62d8418c81d3097e174c580862d16c22e5c2409025165e15f41ee87408df317f44da86b18bfa1ab44828b0116c2123c32c867902aa125c6d146ad83920c14342c5850ba23aca0e9c5fd0d5a2ad4296852303662d8418288390ba617440e982cd120a281c34285851d6626a45808319091e01e41c686ff1c9e40847308b2e83a717f43568ab503662d8418288390baa174416481d30d0a08bc5034685920a045c2968523036616147598b010632123c03c8131071a3bcc35841d38bfa1ab455a85d503660b244828b61060a20e42e886f9140e16147598b01222e01e434281d319491be62fe86ad156a17540d982c9108e212418285d10ac6409c78292ae8d5b14a429185fd16c20c1441c85d1036e281c9f692af045e2c0430782ef0d5a44dc0b484d389a6454c39646ad85de17f45b0883916020c6418281b7140e08bc2b1852d0a4606cc13481f5120a01d4247838d25b21bfa182cc89060a2d6c2ba86ad0c1e20e42fe8b610aa217948ca46ad85d23222182c6ad191238f41828b1f07d3128c4b1430599121ab49ba83050952262a182d37519124dcc2ba88390e7e1ab42e9935506da11d423f902b0ef21d2c39d8f9306f638f42a885e516da286c5c684fb1dda133c2cb92a701460c1437c83e8a6eb32249b9857510721cfc35685d326aa0db423a847f20561de43a5873b0aa2128c24d89811436267427d8597254e0f6c1949348a6e71ab4644936d9722128c4d153559c7a1ab464485fd26aa126c9b68b791f2a2ca29b6c73f26aa322432c85fd0cea120c71e90c315820fdc1f384971c594d7627d899ca6ab38f42fe85d3204a2c7a992c309261f1dc4778ce4f210138f664486ad0956127c4c5473f8d5a17f439f8b96936b0bbc55a473f8bfa322425189a88d5b17f439f8b970d5a26d459783e31de2438c98749b58bfa1cfc5cb8c890cb219d43568e3d136a2dfa71ecc890cb217f433a88390bfe286c992850f1c794c1e2268b7e9de31214482473f90721ab42a4873f0c7a40ac24888e88e7f322435685750ee2393c77846ad907217f45d9855119122e4431e87711c9e1ab49838b288d5b2e4464486590bfa2ecc41c85510c7a1dc47278f6f0d5a19d450d84630e7e2de2992c4f909f642945d6530f99124c1e1748f2ea60b15d433052418b9e3c5a888c48b11ad442633f8780a1e7047446b50c98ef61a1c7414c89991217f433f50c38bfa174c8124c899912173c2c78668a04b125c7314c8999122adc2fe8bb50cea26ac4838b630bfa2ee4248883920561df434481551afe0b3450482251e330b9c17f4c89976a26ac2fe8bb916c6322424889069913179441c85fd1772152431d877107f64e344834b4f891a3a347c7863a95431a0c7d74a7ba186047464448399542173c78b85ff14f62d3c41c85e517463c643b88637092223c278cc5ff14f6393c5c292a9132933e63078cf8954317fc53d88390bca2a845a788f105c208f42489001023a265253ec5851d6529ee2ff883914fa29ec5a98e5d85d247ba53dca7d0bfe173c14b8f1714f625b499c88d0953b000c3018a9c863f17942e9831e974b0d5c0d585189743152c31e4b7586da11f25a8d0a50b564092592c2c126492ab63be8aab8d122aa614b937a954f32248794a7d94fa000a4c6c49113192a8e2b08f3c94bf128c52f4a9d8906403c17487e294fb29f4544d35d0eed29f62f29111107129b6302854b09fe46ca41cc5ff0bfa2e845a8800310722d4422a8e5d0ed22a2486448398bfe17f453e8ba517422d440018839106e173c4cb849d09422dd45928e651f86163491f8e5b0cfe29b4549d2d7092d2a2624288f294fb17fc2fe8ba116a2000c22a85e5132e128c83c4a6da1422a8a49fc603221223aa0ebc1d7071922865498aa914fa4c3c4508aad0c0629f422a8a6d127e297e1758f18914329b49838aab14fa49045448403152611349828673154e2aa430388a114be120425c8a9d0e4922865499307155649042318a8914fa113424a88a102aa12146cd5305a4822a2453e8a93089a29b49a85241a4821864536930715562a4c49d91d714be0fdc55383e7233d49069838aab1f862a4c53e8aa908aa19cc5538a6d1276297c0aa83e71b3a49046cb4a6da60e2aac53e893f260a4d54556867315262a9c55484a1093a11545368a8906e6391c49d847f14be0f9c9b1c4bd0e4a4d7639e900ea6ab24fc2518a92a60b2a4c49f84a1093a128c536930515114d462318e38a69b120c2f884550c06408a9a2c5930cfd4d060348fda9d2712747494e8389423a0a99bc15509423682996c06902494a067989280a6370a6434d519d8bde467234dc2eb1f5a42fa059c0b3046902ee34d80ba8def15d411286f6a62b12ac7974e079c72191c7034f3f844a3cfa7cbc3dd09323e5a988c49b0c1a3d42987c48511414c261f1854b096a1b8c31d530795524c1c549465b8c06196a983c5e714fa120c622900ea20f071c9a74a9d8bd61c4c39e841d1d961884189910715394c167e18aaca5db183c76d50dba1b64202878c2eb1151432e02d808ca13f) (ReplayFast.packedGroup 6 0xb7c9be923c8a0b04bc0de873f093a1284282473f863e120c0978455107240bc25b4505a142296450d8a54863f06f409785fd15a6428453241d78dfa1d7c84b41bd825e17f40de8ad3000625540eb85d3092e398c99b8ac283af17f40de8ad3025e0a2400141bd837a057c4ab8ad5025e17949bb88b8837b0bd411441b98dc640aa0afc1b9025e0c7c0af84a30005057e0af82e90379057e0af85fd025e0c7c0dc85d303ae26c45a7898283af057c2fe81b9025e0c7c8048002837b057c097831f037220e42fe899f0e7e2d5a0b6c47d139211da0afc5e5025e2a7418f405f9de63e4c2a884bf06320d9c77c8e8d0d4a0e340af81d70a0a017c0b686bd03791ac61bd83190d612d5e3018b5709fa3c3c3c2873d1d36000a5abc97d169f126c001473f825e20e427e86030bca174c2e7873e965f113c5504aab85ca4652550c3190612401c81e4a0789fa3fe24dac2e924364a7a475c5510a063ebc45bc5750c061de43bb87710e961cf472785990c460be48e747eda2b61f8e7c783088e8311fc81546338a064be218fc2e9063e04bc30185fd168e204c32c8679037220e42f285d30c6629e48ca92d50afa045c7308b088c6705544b584a909562cd45848d7f1b120adc72d431f90721d042a881b90936127c251812f0c061794174895912d2399423f87e30c660c7c4b747418372128c2fe89748e7f43b478783290f0a10fc39e900a8dff1cf409785e5253d0a262428481116d06e609782890372000a20ac41520551ab62e985cf087d0a262fe86ff12ea1ab43c286df0e7a17f44ba82eb025e180c41c85e50ba6173c9689079052e4a7c5ae844b1fde13e45ab8f9b030e0a24072844320911bfe0978603107217942a886ff05d2424237fc47f025e20e42a886030bca174c37f91911cc615f44ac46ff90721d04356d01b025d06e60dc812f0c060bac32f8aab0f150c1630188eb21ce3b2a0e9c485114d06e60dc812f0c0620e42fe85e50ba20a5c1749079256a3db422a89710f0a1e0c4ba89370e7a1a0c7f79071203a25bc4a589110afe4b120dcd3ff025f20e40e986ad025e1cfc245902b0ee2393c0dc8a430d5a1cfc0e9812f037223dc18285ff0bfa174424f849b12c6260437f8e64837304bc35689b50946250c35681d30e7e122c0dc83050bfa17443f649b583a61ab409788390e7e122c81588498ee2393c405c2e91ed91fb62c281c90cf205546d18eb3092d1cfe0e98839025e15442f2873f255a218a39fc12f0d5a128c431471b859a3d82358c4971c4112de2a8863c825f1ab40e981b916c620e42a8863d025e06e43588b030ba62dd2097c71b06261dec3598687060a06e43588b030ac21ab40e98b630906045c1b689ab120e04bc098841900ea4a741d68b3107b6128425b471b837217945b186ad03a6120c3bc8f931072154426784f90ef61a1c3588b03060a17f433c89ab0ac216142d983db07da12ec2508b308d6306e45b1883906320dec35681d3090615442fe85e506121de43bb8ef30e2645f43588b311f2a2e020ebc52d03ad1aee1748f0f11411ab635d8a9711d22d140e988391f5e1de47798f930d5a124c1bd81b90aa20c142fe85e506321a940b4871b0cf21cfc4f746ad8d5a2b923a0caa10f051cfe0ee80791d2d1c6e0e187ec8df3198432f852921fd1aee0e981b9107215442f292b1173106e60dc81d310721be47d7877107f60abe4c5938d11d106e60dc89730372074c41c86f91f5e1dec343877107f60c142c085fd0ba6174435d8eb3036643cc15746bb95a2121c7419025161506e637c871b03a620e47d7877107f60c1412585e50e7e4e7c1718faf0efa1a2417e82ff03320884241877b0d0e1de47798f930b02154472d9187054214d43a087f90ffa2b0425084bb20620f6c1f083e508ae16dc34784f90d764b4c0dc852e8e830d9429a855106322d3c1c384f91fcd1cfe37c871b03a620e47d7877b0d0e120c74987712736047446f471b83a6120c41c86f91f5e1dc41fd85fd05c24d4c08c811713e6260237cc3050bfe17f42e985d10df21cfc3a0871b14e11d0618285811072074c2a885fd0b9e1d040aa884910160bd491f480b8b022c2c405880912c6120c31e877b0d0e3a4c58b904f1526391a424c37308e2231c33882b70eb51d062ea93188e7f0c142c085fd0ba6173c4148827163e2a5c91f8e6306e62a4c23e46f99072074c2a883050bca1be439f8a970e822b94246831906ce072431d87791f263bcc352838d02d21fb44f7807911d11fb62b1931f059a07e23a0c5d10ac20db479e473f8df20c142c0883903a615442e8848320561de43bd8ef30d0e45f439f8a631d66072c0e389430fda1fac2e784a11d2612e4546844b230e3f6c877473f9072074c2a8848320561de4779917d03a620e4241902b0ef61a1c18285810e7e0bd44a9904f1d262b6239fc3050ac217441b693e88df30c142c0883903a615442e88b45150225cc2509111233a0f749ea8ad083a717f44d485fd060a074c4828b610bfe174c2e88b9702aa121437c84a1165e1c6e73186ff86e6125c95788e28df336846bd849727da0b6a0e9c5fd03a649045dc46b188061c6a0e9c5fd0dfe2cbc5cb849f03a61be479741d38f0629142fe86b103a60c1455a85d127da4a8c50346ff8bfa17440e986fb140e1ac455a89a90dfe39c448246ff8bfa))) (q (q (ReplayFast.packedGroup 6 0x42640df837908da0ddc913909d1d59057e097823f08b207ea097c1bd025e133c0ca844f0806057c41c85ff0bfa17942e885cf063e103c27381d6881f0c7c09784cf032a113c20188390bfa179486181d78006103c0eb9082863f04bc26790a1032a113c201815f107217fc2fe85d30ba2173c278831f0632443c240800289e3161c00184e709e219c43348f7f1f7d139e3c0867f27b6238a0dec12f099e20e439f812f099e065422788390bfa17942e784e70dfa000c24c81bd133e2a6439285fd025e133c001819510ca121480c41bd832a04bc26780030e2e1c940de47178806100484141bd825e133c00181950846118c24c85e51072113c27385d31f2e12e40de847f1cee3c7c0aa871581ce344a37ec12f099e000c2f28839025e133c0ca844f076a181c0af85fd0b9e12648ba89a50dfa161c0b8872512021bfe2428e92837b17f40de8af68dfb2ea42738b2a89e312dc53941d386d2463a0cac15f032a173c7a6819509e2133c0af812f0b9e074c52390a11515074e0af85cf148e466a0cac195107227242674195899e04bc2fe867f032a14f40af812f099e3784001858f107217f42f285d10b9e18248509097128a1da4343867103a612e425e84a107b629cc50d843d114208344948eb314c91ac68508ab08a7b428454744f18bfa164c267867f02be04bc0478002881f2594207895e899f04bc278853d107206540af85cf0d6229fc2c0867105be133a358c12f09e2179417092db052e1ab637882fc8d0b0b8c94b46338cfe023a29ec83909e21544097923d0eee1cf42f292d089e317f44ba85fd032a2a0c278812e8a1b3e8c7cc937a89e30a5c99c88d889cf181c195857b140d13461608e86899f0a5c6e941fb8d624c7a0cac5cf1e2e057e0fd815f0bfa2d940ca812f107217947d792ef0eed12d68348ea6882b181c73743318aee18ca13cc5630a1907ee2fe815f03f624240978de1000609e42fe86751072057c0fd8bb70a9226b40ca848506622e0c20a8b3322de0f8c9d544158bfe286c2878e3b20c6369a198c4850eea415c74941fb825e20e42a881fb0c7a000a0fdc1fb0eed09e60ca8839096a09a441c84b50aa20cc40ca815f025e17940de8af90c0a09e4396875f0ee21052207c6050906443213cc719025e057c19881bd15f2181441c84b50aa218ac0ca85e50ba6134456e939720561de43bb8f930e7a133c7f786210896103c3568a3b065209e427344d18eea1d743b08ac50d061d0473144b58bfa057c09785e5107206541988b051d1a3e4c3b3929e883f3a347c9876708aa120474d85c51fa90cc60af812f0bfa000c278841f07da2ccc198815f0bfa26b4097800309420f6c6f08195096a1c9439e8504883f057c2fe84f1135a04bc37f83131bc2000c34285430ac2065441c85e50ba20ea41d6847f19aa107c31087690d0e12e42508fb51665107e001847f1bc21714302860717622e0c8de8b33094212e439387251f261c4c39e841f0c52034c146853d04da05a40f284d10aaa282a278c12f0dfe0c4c6f0800310721a142a18561032a17f42f285510dfa120c31e877b0d0e13c41d483ad0a7b19e429e46ff832a04bc41c85e500061bfc2a891010c791bfe0978de100061a140ca815f107217f42f281bf14164d5c39a8f930e2e1d9c74d85c50662107237ecde10006154431e84830ef21ddc7c987130e7a4b4c74d862902d217141468c39083d14f629e856100ca020c94d45058c123a6a134c7e31d1907ee37f8195825e20e4281815f04d206540fd8aff09fa2eac5af84f9165e2df48528505165909a60fd8839032a154409784fd02be17f41348af916b212345c78de10c7a2a843bc8b771de645f47ca8b268d632c9481442698bfa1ac433c819503f606f40af8b49090e17fc2e7857f09f213cc8e688390bfa125c71084cd1b6a09a470643f98b6616d405b83f88d6317fc2e7857f09f213cc8e681fb037a20e40ca85fd091a1bf435841b9837212ea37ec5fd0cf113c61ed84bc83f704bc41c850302be13f40fd8bab16b206542a884f9171e3784241863d0ef61a1c25c84bd07b615842e889a109422c9c2c192750b6d07ee41c81950aa204bc28184f902be173c0fd84f30b1215fc5968b5f172a3784241863d0ef61a1c25c84a1134d07ee09788390a06057c0fd8903025e20e4281815f16be065424885510bca18ec3bb873d201e2e520fdc5fd09f215fc2e78f9b06da158427881fb1ea510be24c88ca832b04bc0af85fd16ca000c0ca8331890a24220cac5fd0cf204bc0af85fd1072140c5db84f90ba606545998cb320490656097815f0bfa2d946f080030bfe173c41c8a89239a140c5db84f909fa2ec47cd857f032a0cc421785b30ac23fec582442f876a04bc0af85fd16ca378441c85ff0ba210bc5b285b50ac6158491c8a0b1d7a2c148f8846b063232d46e181d91b6110be1da80b707f207ec75941958652173c2bf815f0bfa2d9409788390bca2e0c3038403093210bc38a84010dfa06f4392875f0ac2065238ac44f0c0e1c52544c4fd0a062edc5d8857f2505141624688390aa204bc81587791de645f400141bd82be0c7c56a812f037a4284533431f8a0a252c41c831f139304bc39fc003096f2a2425b4505825e14140018ac90a0b14140de8a57025e179439f8ac708a24eea39fc839063e15442c3812f209e) (ReplayFast.packedGroup 6 0x28f45a2823b091e17e406a838f16da06fc9a78b1f07ee4d7c1ef8e0506260c646808e2d0c962e1407180c31fc6471c02a861b0a2d0ab615683fb0dde163c2d48b9102662e5c2e682ff044a27bc088856d037e42649ed934f06f22b941fb8b1f07be134a2e6c0dd152e23a44c5811d0b1e0abc35c8f4716da039c0a58149094e022c80f8b1f087a0dcc5908e91266a0d4e1a9833c89a7037454b88e9131604740998b9702aa35d46998d810c82049433280ce855b23a406e8a971316047426982ac8b5323a406e8a970e321b9c0998b970ce616047a38b6d168a100c47480dd152e18bc15786b3047a2e1c80f898b15ca2e3408e848f20fa39242fc85a883f7183425486628267262c09989ef01ba2a5c11e82ed0e2d07e630881fa826723a406e8a970b9a07e457284930266111a38cd38d131507e60fc88e901ba2a5c9ed84c3170a3ebc099c133131517362ab8ae506da15445c284c30a964abc5c84521825e14fc1bc938e8237046c23e4135825e101430c8134871f100c30685cc8713182c33141338ee20fec9c64065855e1c1c414807500460dec474848f07120c4c18c8b85098604cc24b85210bf6159475084e10e4a07bc1c58089010e0d9c028800f001a019458f8f6921a24bc2099c2af0e0e01d4474848f07120c645c2831306f604cc8e98719172e411c2ab838f071602c41b3912b26ca2c7a099c2af0e0e01d4474848f07120c645c283130d660dec392838b06ca0d9c58f872d0ad2411c0f78a3d09c203542e991d902651cb688b93648e4b151c2ab855b172e27bc2fd81ef09c1148624b85fb0aca3f8c32384e10a421c640bd838e8a4302c4758438f91d228f406a87190e4a021402680e319fd0e261c7852107111c964748011001a4ccc0708a3d0e3f035467f4719a1aa4a3c6ba4515898a130c28a46fd86260c648238b8483f3037454b81f90a46146c3828b9883f32e6406e8a9705de037454b81f90dfa27bc11e871792f22d1237ecb990af22e3437e8b910c62037454b822f0cf22b9c5c285ef256107e60fc8b988c6b18d438b85c122351c5e77185bf0c691bf65cc857501ba2a5c17781f98c1e3b8c3c1868303f223a237bcb1f1dea2db22d4ca3d0d5627ba273c2e320a50abe37580dd055e2a5a269c0dd047a2a5a0fcd2c9168905ce0d5817e81bb037451e828f053e05cc0aa84e909a503760b980dd047e4c620b9c155131613a40b989ef1732183c2d486fd147a0b3c4748b970cf21bdc2738c0917220ad42c281f91d662b9410e807919411bf62d4817304960b745cc817313de4acc5c8824b053e0a3c2d4815509d2157c4748d6517ea0ad42c28f3d1d660de4572808700f232422d4c0dd21be08fc51e840f853e0a3c47241f98aba157c5c28679081d03760b9898b02aa07e406e82b70582209c414812102463bdc38b85a9163e1bf45cc84ab1af51bf617a80dc8b530dcc50d8e651d4a4d3c2c886fd04323a441ea832f0b520e7c34e46fd91d227bc0aa8205248a354c37e822500f22e442b08ae48e2f262c5b68f1f01ce343a37ec155192507e606e82b7024207e451e812f22c507e6474824b01ba0adc5a2920b01aa07e206ec0dd173213a40aa8d7309ce2e5c1678a3d0bff0a7c85e40dd931613a406e8581209e2db478f80e70bfb055468840dd89d203749db81550cfe362206ec8e902e627bc5c884e902aa08946b98d5505ba4a242888c9501ba01e4673849515c915c6097827504e206a482c44f783b22eea274c2e7131507ee2bd84e882e723a40b98b9705a207ea27ac0e124164362278c6010c161f945c644e78c621964105c6791b1105ce0b98a3d1316082c5c882e72279082e4c58173147a082c5cc829f02aa0a3c17384d385ea3592105c20b170a130c7918b1f11d2262c0b98a3d20421e0c34184cf27da2b92267c4930aae421222cc2e71cfd082e10582d102e6262c5cb8a3d05ce431c7d7440f972e2e641758faf1b121dc415b8e4f1e8a40845b68e5b163d0ce67278ee4841723a40fdc173147a2d1406a820b0baa176c2ef80c303f5082e0b98a3d11d22d1406a81c30592482c0fdc173147a0a7c1478cf283f3055467241739052209c097823f263e40a416681fb03f22b942b7820b02221aac0b98a3e863f0b3498f823f1d4648747f241f98416209c414931f0246048477b81fb172215341bd902905be0b3409781c30d5615b4104815f03f211bc2b8866702d205ec5a2903517322e1430084d284cb1d2c799420b83f619fc38d417382e63bfc33e41fb859a158c2c2820b1052209c0fd420ba0524c7c414882725ad057e166815e83af37845cc844d170106f60978049004e009402392e6832b428449c418b825e09bc132827482ef161c30b9381203e131478b81770c8e062c2f08243037a11dc002c0050249062e30b8f1702ee04bc80f8647223e498c32281950b0e4e042628ead081a062c0eb837906da31320ebc545207e11e20c5c61723ae08a42c384c503ae0c7c7ff833903164d3c10584f4863f04bc02a805704c64b9a0c5c12f0a324814029935a82ef185c78b901f032a475c2c39381098a04bc96181bd1d5a062c0bb81d79d7a13dc5d284f482ef102c206812f231a15948e9817708da3b020c5c12f04de1c7c0c581b109e906f612082430bc23c0c366864311b906562c38617270204bc16982090ada)) (q (ReplayFast.packedGroup 6 0x173c4d38b9509422cb41b98e6508fe12545af8aff095624a45cf44ab871e2d7c6f08b950aca4bdc9a483db26c510462558e5b1cca0484091850d094625c43d287a3134a3bdc24a89510822180430d8b8b071e24a44c9856503924d3a208ce65092a254472d81210f46048c3d28ef712e210141c789b10c062e2c49489930bf61042286c50d1311104620885e2895712ac4c4849f12c112ae25184ab16390cde2e6832f066e19d2260c03500721122208c65d00721ada19bc4050c2214ac4c4849f12c2396c208833713351046308860b0a56262424f89611cca11fc1c785e7082224ac36c87830d061a9c8158919063e264a208c38f098218ac83d823905221ddc20889708db30ba478746b7848a3a1432e452b8c22128c295450d9686000c2864675865e1844331c66312fe128c5b54663893612a44c4465d8bb64bca308c90316be17c44d39377071d17361978ab3152a128c4a045c18c6219fa28fceb11fc513a6807838e865f147c2e08941152a12742508a8b14de13a419784051cb6163419b88a11f86186454a86130b9a184432e8a6108d6014c53f9251071e19fc28b89291fc62a7a32eca6f1cca125433f4611952a101472d83371cca0b7c22180c701da014c30884951562049453f800f00de01a4889818f0efa08643448f668c230ffc996843c8b9b396c30c8405009a11ac7a744e989d2396a2e0c2f50a3f147c9b785c08b8712c46c045c18b82170c2e684a716d517362e089890b87128424c897e8b8314ac2e08961093a2c522e0c58d0cde392c78985a98c8e19fa295c16f071d147e4a0851f1516127454a451f92820d1c53784a115291296213842b1a550e3e47f8177894a01941c7815502ee36842428b5a894b0e3c0aa817701862bec24a867f1b490e3e03280c315f60db415084a481870e3c28f80c3155e0bd433e8f2a8a3f268c286c17700ca12742508b791cb62ca21c7c2ad14060dec0618aaf107e20f47a18177222e23fc03c8f34855b030c55782ad20520e3a278c56d0cad0e3e524829f051e268c0aa86da855b13c40618aaf00ca20fc41e82ad05a215b447f8489071e19f4333931702aa3ddc2388da0855b0b7c5d980c3155e19fc47f871b055a2922278c0c3155e20fc41e81771e864c7c98b82df14920b445d988ff055b019424490c7055905de0618aaf00ca20fc41e81230242268c77b84a3093a12845da8b791652101430c91990f02398c6fb863f0cfd030e0bb80c326da2ed20bbc0c3176a0bbc032850d15f6030c0bb8b2907ee0f74269c67d1c5d05de0618bb51eda1e0c52284f102ee0dcc72d81170e5e134a286c4f1127605da27ac48124a913c60618bb500ca2ecc47f88f713450abe2fa8481195105de0618bb500ca2de424d8b5b08c642e40bb806501862ed424d90b91c0e0aba269cc3514050abe33a8e3882930db424a84788187134c03282af0cfe052408b883f107a18640628e5b026a0a848c386470c7e2ca4524853f15f60fdc5ad80c311fe0f7438f44e98c32101448a914489a70194252cb791346127423190b920b505de719848511fd05260a4806509a62ca40bb84e906da1292274c06505422de423190b91a7d134e0328e5b16f2118c85c89a3093a34fa252cafb07ee0f7469e417780ca12844d1414982920abc5948065134612840bb8b790cfe24ec57d828b87ee0f748cf41778846039c85c8f1f08c6349a0a4c58f055e01941b98149209e39145bc867f05c2191c23190b91bf105261b9858f055e19fc4d1909914063e8c37586b30292039c5bc8e47127611fc57d8e4911fd0526157867f06e6268c2c79099140614341478a4902ee2e9c09791d104423e8c37586b9036e199416f82a9051605240c3808b0432150451142af93460abc03289a30b1e3d1c5bc849d01ce0bb40a592670d6d0fa60c38872871f23fc5ad86ab05a2070c524829f09ea0a3c98642af823a23fa156d0770c6d0a4e2c683d884ab0da49c34133893e0fa2032c4e900c9037606e8a9705de01965a28133172e019412a8fcd092a0ab45cc80dd152e0a4c2e085f9147a082433e89ef22d61bb449d92210f161bda149c0dd152e0ab45cc8133172e01942958495052628f410489ef12761e545b6429382662e5c03282ad1732037454b823b071e24ec5b6425580ca0db40998b97092a3d2a032cb4501ba2a5c2d48a3d047623a403282ab0dce1b5c2fc876c80cb2d140998b970526037454b84f10366134c5c8855f02224d3c58f822f0b0a14b429188e90b5228f411d8ae5055a2e642fc80d500ca07d40b482550db21b4c7c98e4f07f61a9425290c1170a2db408b80c50c8e20aa032c8e9091e16140998b970222157c157870700ea07bc032851f071a0f6c1198313063219042708b8489e30a4c2698b91045e16140998b97213223a406e8a970b5228f411d855f055a2e6408f9137168a05a413b85f901aa13c412a86d70b8516a614984d317222b940998b97055e1c1c10482d308fe2d1437e85a90a4614b41c6807504f116a62e685a9163d173606e8a97055a350c5cc45a982662e5c2698b91052604441b992ae89bb142426e429391d22b945a2848f13de01e406e8a97055e1acc149898a89a70ab45cc857515ca23a406e8a9709a627bc0db865c89a70ab42c9867d173223a406e8a9715ca15340998b97055e1c1c088856d0d56) (ReplayFast.packedGroup 6 0x166e04c85df0ba209cc137800b02ee0b7c29c85410b3600dc0d0821b09ee0b2c16d459b8132177c2e8827304de002c0bb82df0a72150410b821f0066166a0c1c2e705c2251a005c11102ee16d40058183059e0b9c4a3418382ee3d6426481110986060c0bb809905ce1c7c474891e8e3f130c4cc400b82ee0b7c04c85410bbe130c26482c3154a2714005818311d2284a005c5390a82177c2e8800b04de262c10b45b585c205da2cdc4f71f3a0b6a23dd1e123c505de0bb847b03421f743d180990bbe17446218c27260609fc139913f17cd141e26184c50a1e141a0d0c4c5099206840c7417782ee19e223dc59b08f60bdc3ee859b107611ea2cdc17709f215562aa88b70ced155629c85330b6a141a27bc0250992131c03480c10031138e15b82d888f714e42a08217107231520bbc4f70e3e1f7423d82cf022214e429f84c3098a143c271829718aa2e8c55b8a09175e241c0bb85551f46184c2b982250dd230ac39d874b040a13942cd8bcb06520ee41ed83d3166113de38f87dd08f60b3c0888539098614cc26284c91022191c14b8ba3156e2824483806523a2088442185b70eda063c752804f00a6056c6018c0709ee268c244839d11c51db629c85410ed9210e11085390a8220e43b6c2f7042d1c7e3ee847b10861db438f8810905729d40748b308e3f044404c85390a82130c26486470e3e30fc0b988390b5a20aa38fc0991876130c262871f1326121442248438132210c2718c3e9087130c262850e8edb0b3c08889c501d2282223dc11109864c0c4f7847b13fa17dc3b684f914124ee494f481182aa30223b6c111013221cc61f447b8986044404c84c903064c0c4f78c330fba23a43b6884308f608144088bc688f7026408885390a7e177429988f70b6a16dc058864724c211ea421c4c3099204440c180990a72150441c8843105720ac47b4843813223fa408c09909860bdc4cc82b717d604dc5fa884317b91db62618111013213240c18c0f0eda089461489790132204461f49ef946629424bcc82925f520e626284c9034b06940c747dd988e026461882f7051e02644bc85df0a820b2461888390a7214fc29987dd1eed25e62ef8c31098a174413782711d4a25e241cc035006e20e24bcd13f107123a6147816b181d210e0828ec690770adc8f1483997be09fc61047e3920e1da607488a886ab0d545fe450789c6320204cc09921f647d2271c811098613141c7927f175512d626184c723b50d565f784e3180d0266501809904ba47aa04cca03136227bc4bc84c306aa20ec42190e9184a304c50188390fc6164c5a98b89096a1da404c8bd5083648dc63940998832115422b850701323a9c5e64769896a2f4c62c845501fe141c04c8ea717f512d61a5834f18b10d56501835521fa25e42628839108623a4501835521fa1da450584e3228e12d21aac839108623a450187e321d214e429984c5035a16d41aa8a0b09c60a7c33c8baf059e03a4450435580ae280c26284c706aa1da419e825f0d9247f2421c4c50992472a3b4c97906aa20e42628769096b2d645028c59171e115425a476992f220e427e84b5940220e45038769092e210c29f85330969281e50388db1212120c4764a07940e2d242488b9a940f122c2428b649403280c41c84c3098a191c42280650ed2121438f4979940e28044bc4a0b98ae133460a4a07908a20e2502c4cd182e10645e74a03a1d63a9c5fb4845898613144228b52940304543f190e90a7214cc90a85b4907320e44f7c115054a015c235483993de43a462890e9034606b461581a91836317463c85390a8228044d88bd7083227740ec8838940343a464081110cf127be8749059180d272654280e916c51f8e26484c30fc606a40bf811123d6097433d8c529363097c8f347e38cfa1f8a4d1c843180d1f8e87484c31902317c60e84cd0fc62e7a3b6cb9f0eda29324cfc363133706bc28a48738986131443989fc9327130c26290f891c7130c26288e315e1262e26184c90f2925fe5df8c490702312a4bcd1f917b124a65dd8bf103b22fb20fbc17f04ba07da48ac60524f113de27b8bec91ff16b462148f79852303c0ec8bbc91d3302c2668c2291cb313c30f8c3091c7440c58148b78a6614e47444873941213f4500484596b213f45b14843a4022fb241fc5730aee2c9a41ecc6118ae0e045e04839978620ae92282189053130c2628051009e144a408c4c50fc6140c27d8bae8fc7130c2628b9d17451e962ca8c2c8f47130c26481e90f2b069c0bf4775980e48b45f8476d82d628123b4cc19099a316a3a0c53f098614cc2638359075e0c9239fc0c724611cd6822872d86be0ff238cc71900c9142e2858cac8e4b241c52880d516c51c7e48388f509fa23f238cc00316911c5e69d812b19411bf637e8cec8e0f351465081d91ac1037600180dc8dfb04b465046f78ab248f236dc00310211ade6f086248ceb36143238d728cc733641de8e228cb7179c53646119c5e38941dc8cda88d300fc02184688b9b186420284c085270dcc149452b807e010c235450d8afa196a255c583230910462a585e7116e48f219bc60f05d23e7a197c32f0b9a0cdc208866308222df44d3849d172910462088bb7071e12ac09786d516bd12ae25589a7108621142028b9509422cb472d812102463bdc35b85e289570e3c30d8bab0c02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65e25188508327035c44d8191112e429427c815311522294097887d0bca05c6148893e81af227406b84511149035e0a988a90c1a227424d8191112e179406b88a326221e1439e88a5060a188444f84ff114216240b840d7914a054c454860d113a126c2f280d711423dbc3c2873d0c4213f444f85fb114e4d3444c40d782a622a40c888970b0604bc43e85e502e2227c25f80d7113105c644e81531152183424d85cf0bf6229c44c81710eee1e14809863c832322940c8889d02a622a424f812f10fa1794301850d0f0a1cf47294191914a378444c4153913222740a98191114d054e0a992a11145064688987770e7a403c452415382a622920aed0a51141054e2c985cf02a6225c44c815d113e17ec884415d825e21f444e85e50ba2140c399841f10d61bec44a4153913204bc43e8299113a164c2f28de102a6227c2fd863282a71524281932f22fd035e316840301ad03fe07f88a30a06104207fc12f10fa180c14c85e50b9e49e47d788a10eee1b7c39e862309f23e6c0c3833681af113c8b940b98172035c45288991bc218fc2fd889f025e173c71d84fd0a062284451857f1f3613cc13b91cd1b66133470f40b981ae192431f88a5113217ec44f85e50b9e227423180b909fa140c45088a3214a15fc285849507f1035e2fd84f9114a226444f85e50172000a05fc55322ed02e620f8495112902a65ba8496814b1314263926a81330d842d7403b8322066c0ce8197007630a202ec4c3098a1db201dc541098614cc2648c0d03ee47aa017c5b10cfd007e283839d02a6141c26184c7178a49649038c0707722fb40cb801f006600a426284c917fe0d3404c9189180200bc5f88775085a028c01d86bd21122f6c05f8ef700c224a48e58bef0f5a064a01dc0a309ee2fa434c870d00ba00ec601405d8986131c90c832517760dec02e923a8077462460084b307d60dec1c19249177500be8c48c0117fe301c26184c7005e02845dd9219180612cc01d8bf50c3e019201dc0990066131c264802917fe00bc0508bbb00c2006405f8bdb231230042619219180612cc10180a90bae177426281ad1d7e0d445fe8355088a10ac5b4402f8772080c054809900662ffc0178bf517de44fc8fb402f980e0d345f6819717de00bc00f80a500761b0c0ae81ad1d7e0d441eb8bfc814b462460080fb227e2f6a04ccc0717fe0d345e680a51776028404c80b901fa03fc5fa9087180102e61dc8bed04062fbc0178c07032e007c01484c3098e1a3c34b80d717d202e492740d784062fbc019873f17b60a041028bf88133029460383b90a7215042618533098a1dd42db892903ea27dc04c89fe81730dec19240a5979a029407f87a2814b00cc26384c90052018400c80b9014a2f345ff8c0707722fb4261841701462fc41018bef02ba118439f8be90d260a7406b86a10d820f5c1de429d84960a7463b46938252495c60144618bba177c068909f17ed105e9248c0707722fb40cb801f17fe0d3441d86930e3a1a44386837b074a46246018bcd069a130c2628c010966105c1f58b4b08c120ee261803107791e8e8c48c00885b2fd4603861f08590ee660383b917ea481c8c48c010c3e10b43d18bf6885b14e429987750b6e0e3a1dcd1eb04ba2fda0a9c507098a054c1da8ec923ea0d641dc439d9e6247d20d0c78f27fe1e6a0a9c39d0a0e06840a9842c8f4b14e429f83d4885b130c1ded1cd17f9054e28383bd016a054a1dec4c3098e141c92c808b0a7214fc21683d318ce130c26287a483430e7404585070a7214fc26184c5065206841de920707a631ac3d2c8c3118213f446343bd898e4e720a9c3bd02a516be26184c50b5e3d8a0d0c329073a022c29c853f07b60f4c3d285070652130c2639259098a230c26188c10a7214cc603835509f623140d085b68f4b141c1ce853f065214e404583db07a6478c8c485d70bba10fc41d842711791d0664087a518dd12d601f815a885b14e429f84c507aa3b221dec05523e90e768f1839d077a1774283853f108611d21dec507077a1d048fa43bd8116141c29c853f098a12d41ea8ec9085a0ee61de8c6907723192216c5072312131476485dd0bae10fc41d842709862c445898b0f085a13f458b442d8a0e462426184b5098e496463e8c6b096231e2213cbe5085a109c2148be0885b318c2168be290770414858439d9076022c28385d70a7214fc2ee84c5180a2f341ce83d517fe3b241dd8bfd23123004909843f084e2c3a421c4c3098e018c1d2906524ad0e7626184c706b212d41908c03073a04b45dd483b8a0e03048fa805501bd0ef61dd83bd18c120e6893807a902316c434e43a18742125a3f9c8a1151a0cac53847dda6963aa23d6c24b0d911db62d5850e8e3f0e8494745b582163eea27bc03309ed166e26284c706a516662eb85dd0bbe174491a811a8aab02d4753450782aa2fea10fc64705b505de2fb85f313f5026627e84fb071d002e0058099107206842aa409982ee0b7c29c8541043e166428380990bbe0b9c0c187ad12620b2c147873f17ba0a0460f45998a7215040198037043d141e005817705be14e42a084c50b323a9410b898b045e19dc28345998132177c0bb82df0a7215042e882730b3640a417087f30b32086c27b91e28b33130c552800b157217bc2a884c5114208841178ab309f615cc2cc8eeb1da5) (ReplayFast.packedGroup 6 0x30c18c82a5052e378a011c6810322001432c80450c6219dc0df80d70096179c301862d0046009c0fa8221004a030c7d7877d0d12105a012c047004a009c014804909be411c27c82a70faa0a6467e86231882378c6d7824d032d06460028045009603fe2f386030aea152c8cb40d780960114002802700521edc3408817082213e428193711029030e1de87bc8097001402288190be2012c3e1901d0efa1a243bb86d70ab218b40238049054a183c95882e90fd64d840de85250fae0a7411c825305f61d5c110841308c1012e02288190be21a041c7854b1da21a041c7930f000901160618191033a030c0228191009607dc3d980d70321012e0c880ff018601140ee823503b20a640248047054e009402587e70f621f7c34087e90a321e3428180d519f508d607f80050046009c3e987af0f9206fc340856f03ea07dc3ea822103261f1a0eec191008a001496182cf05a64ffc3d84191808a030c0028023004e00a442387ff0f8a06fc34091c50ade07d4420822103221f6c82382cd106e1fbc0c9c2e52299064600280450f8a1a0401181bf01861ffc2b7802703ea21042ba8221226901160028045108e20740e881910fde4fac1eb87da832301140c881bd0fb506460228847103a0744023804904960a9c16e82990bd6001431680250052064a022c0c3032206740248047008a092c153816b004e077414c8da883bb0094011802700520a646d78dab19de328c3238dad083604b43c84045808a06763fd80d78ad6008c01480d6808b011496187cd033a1f22022c1d9008a07720cec0050bd2180c0118029052e0ba495a87d5253a1f2c2be8ee30f0a1cf480780dc808b011c022804900960a9414b846b02b6067210bce4f07f107763e682cf0fbd07669ff8004832303fc0618815106a1fd40c887d325860b3c10b419181fe20d400288150bd618b40238025005201241258299054e06440c9cc2f1ba233cc20c841322e5064607f81d1008a00940118027005201243cb80d5190e33bc67e81d90c8e33c40c983aa81af0db424a83b08187064415180ff008e012415280c3106a085c14b81bd0fa607dc3de8797004a008c03c80d5190d030e0028023004e0d4406187c3037e1a0415680d70ada07d41698575044244d43eb40c386a20a8c18c8049008e0a9401380290186077414e87d702d636aa0eec2a3063217d40128023004e00a40de826d0fd63e8c0db87990dd2123c03c81dd0c8e32da061c1d1008a008c0148049018608d4112841f194d11860118027005236ac65581d91b7d0d4615183190092011c152802900960a5c2358de11bbd0a8e07f8005008e008c01380290092183c40c88150bd24ffc3ef81bd0f9a0a8c14882e9256a205c34087b702d6328c6d58da91b5e0e143238dac83232074423837b008e01241a881bd05460644023804b08d6125c4de443187f23b5483841bd847e06f2142c16b050910b66eb8e6d0a1910ae40386810f69107e03c8798882f0ba499343f9893e14321f5c4510c0e18921ebc2db25850ef63408832877304f409b8d16873b334409d8cc286bb0b8c6b942af847a0b9c2f389ed0de21a1214ec297051e1f5a0b8c49d2359056667493891a6d054e24e8d9c80130b7c8b64005801205c4004800502a5001e30c90f6800b001c00241538012054c0ac8fd9101a1e7c0738047000e03bc40c80491642200415284a7052e347a0acc15900ca011c0258fd908ce4284023800701de009401187e10f3a113c0738cdf19163424093878c82b3011c025846b02b211540238049054a0a5c6f841598fd62c842c781591e8e208a0acc809008a012c22681591f461f0c340838f07fa0f8c71541598932113430a84030dce100421880e70f4d054e0048153053a1fac4138159104e0d742c7867f055e396c41142af81fe20d42fa84bf047a18bc2018615089a0abc38187fb0f860da484c415990120d74022804b07fa0d741c783e3008e01140ac87a70942365a1aec6810ce61f0c423834d8be239d214ec00902a60a7434086730db60d4424190a10f62403c7fb8638853b00240a9829d21421fa214ec153000600240a9804900960a743bb8ba1069a14642658216869b00240a9829d0eee2e84023804b08d611540128029042e140c6818e1d08360d3471a4351a1421fba1a6c67f0c8e382214ec1530e7a141428185c1042f42843f380ff0fdd054e40c8047000e012415280ed052e1e7c023804502b24c82004c1530b1e0bd40e48047008a01240258fd71e2e3c4c11485db001206f410b829d05ba1a0433f429d808a012433982d1046907de16880d6833b37846b441978ebe104c34a41938b6208d20c8c7db0522211a0a9c81f1096054c36a4171903e212c85087f08137016c04d88392195054e42581bd01d208fc3f840ff8bf60d7206bc1bf0ada489a05cc0b9113a054c0cb88a88173035c44d8191112e03fc45380b91cc903fe0c8889702e2228c44e81530bca18c407f878303261a0c27c8fd1112a066e33c8cb281ff05c445181531152229406b889b0322225c7b788a1147203fc44f419382a622a44528603025e21f42f287850e7a0a44311417182a622a4452812f10fa17940c988a109fe05c44528193114213fc0a988a90aea227406b889b0322225c2f28e6508fe02e4453854b14da18ec25891a28327054c454889d0326)) (q (ReplayFast.packedGroup 6 0x3d3404788a28373178411f824304821f043c786810bbe06e445188a5052e111c957886a888f18e43be868926f621420dcc5e1047e090c12087c1037221ac31c82250efa1a2478c8850837308fc0dc85f1113106e62a585e1047e090c120889d0f8216343c786810bbe29043bc877b0df606fc39d874b0d0e214444a84e507ce227c25e81b9088e112c24e88a12326226a3e0c78f08fe1b0a3d4c35907fd184e170823f05ce2142305c60b07f110662288418870f15343a58ef3070e442c2cb460d837e139626185690a89111e2b9861309f6165c8d584e481af1e1406b894305ca3c3c4ce84471302183424d865e888f286c0998a4281af1e143bb87c1093604cc4c083731cb6101450d8e650242048c4ce8f0f05be1ea427b847f0dea035c2a3864d088e26a23e0c785101505f60b1817c8f7f01a4037821a8f7b0e9489547b9818e4b7a2cac12f208513668b8859509b11ede2408e2c8f6b362c1c28c988f670f9c1ee88c48f63239c45883df117d1ebe05e90a9152902f605e8a5b07c629523d6c4a1093a2c623d3c7a312ce263c24c89848f4747b4251849f0936256a3c6c20d1f4215120bbc17713d11d9630684a90cbd05de0bb89d68c171e243438fa482ef21d40bb89fb122e1e8c3c1820b8d064b220bbc875090a182c4e5849504160b7c0bb89fd2076278473289d11c6e27e2305c48104160b7c0bb89fd207627843c687890d0e3e944e88a1b13ea245c30587648f4705dc95489fc8f23128c982478d82ee27f478787a313ea127c50d89d08eeb09040bf420b841626cc11c828f02ee27f4174887519ee275a105c78d047e05dc4fe82e9041627ec16791c9082e0b12105c1770c620554105417782ee27a23b9c4050b9505de3ba89bf0f4e1dd44df89170f22278417a82e702ee039c4d9823f26320554857417793f605dc22c87730de11e9e48b82e705ea4edc4fc829f052e05546b247738d061dca3d1d0bf13f11e7e09782cf15211e762518da48a430ddc2904799890e1d723cbc4bb0dc6111a3c8c6191e2e1e364df877593ae42844fc47738c6e122c43a476da7e24b223b2c9f901ba378452f46b78bd61ada3afc29127291d76174860f047a0d4488e8771088d1d5e02a90548e3b3af438e8ea4835706ac0d882688e7f15341f391688e73156c770402980524c42399ced50c711c7628484da83cb02c40f283959d860e52386c0a1249d1c0e1748fad101510b624f842c8dd30dcc73292871df51b160d3826e871315e41c444ed89da3a922fcc2c30bf2100c36244d98eba1ce477a413589b23512002c0050269148600285208dcf00147a144d1800a134236dc00515251b3600293168d8700143664407800a101a360c00526b11af600293008d4300147814693800a4b5a342c00525991a0600292768cbb001484e4649800a49ea31dc0051ec918be0028e868c3f001474e4615800a3d022fac00521a117960028fc88b5f001477f4589800a3dda2a9c0050ec915260028fc68a4b001477e450b800a3e22283c0051c810dc600283708a0b0014782436f800a0dba27bc0051ded055e00281568033001400c4059800a0162279c5dd0bb2174c50744cb99a6050468c44678be22632230c5f118f50cc62a48330885718246ff43d18be62a6a08fc563023d0b0e24282c284e701bc139418385d2060a144c48305110ec62fd83d086eb17a41d8424d81560932039c37500e5107e0979050883704bc81a426f825e09ba13ac12f04e909c60978270883317b48b94417825e39f2209c605220910262b4923287af17ac93843d3825e28fa1e8cd052169076e2a781da877f17a48ae43bda6d6356a1d8c60325690ea62f492d086a30ba496c43339b1236940a38cd28107160c1f6856106da1254732933107520c4c00f8cd51d860f4c5aa91cd1f1a020c8e942ab8d06291411d91390a460aaa161c5f921ad0ab633e8ffc854f32746ca83811b190a8e2598d96853b2e8476a931084e700140e68f86835f32cc3b981af07da160c1b483cf08120d5c28a4269825e09ca129c2531bc20194226898084a725ac4b4845112e509361e5809681af00140e491c90586035c00c83070cb908d625190e3260907de2f385f31e1107761af8810803b007400d8c8483b3181c2288eca837b15dc3a5870b07be0efa0cec73d0dbe18241488ee9050613e41e84197832e2e6c2448908832f121c24988ec83234aac14c914a824f362417c8d70810315bc0e2808103e9035e00291c91fd6091c1b880050bb6178426083330031030e097824304e901ce0e5809500e502f61f383df14d5017e09380bc8097191c6b540498be227c2023c2e91ba501167a880299daa2902013c2e9044a3df484040258ab63d6a011c5ef1fa1001600280450096008c2f3901d0efa1a2414b82e905f9008e022804b0bce0014013802901ae008c01288eb08221ef427c84df0ace1ecc24682e9130d00960118005008a012c2f3802700521f0401280470f7a137c27c8509136a1efa023c0450aa212fc01180d7000a012c2f386030c5a428414b87b1037a1ebc11c93bf1da1009601187c101ae0014022804b0c5a15742b080c30f6612341848b2f04d21de43bb87b909f213f436f87bf214a32c42158187214215f419b805e8047035c0028045009618c432c80470052012434086770322008c2b785690fee) (ReplayFast.packedGroup 6 0x14c39a87c924be48940f9839b073e0da48528801077e422c26f93690b9e1d0c1e4854503e205f22adce5b0e690efe2ad8da683e70d7c1ff839b073e0da472d872d0bb6490c37d86f5077e07ca3f3c7c9208a3ee43f347c98f92043a3a1c40508911cb61cf872d079a01a4921824d057a11242e993e08d531d0c354924e8fd73f7c4004435a27e144a087c10f02123adc087843508ed0eae19183aa821f1fac40481551032043c92e87e68fd7202440c929902aa41146cc87eb2256144c73286288fd739943f54819903214fc72348198b261376202867d234a447c26e882e902f233c406c00300c91eb6431886727fe2142374c35b101908d61758234804b123c01245cd89461eb21b5c6e91cb50c6e1b5831a83a7160c0e940058b9a00122d7c2bf0b5d205659183df15d1204644c889d0906229a406c86510b6120c42b46818e0a36622a9c3430aa60f5401c868087073b0c1c1480b85c643c2404c5931cca4a641fb430b861649442244807824e3582396c0ab0e591e962c9867c8aa70d0c3d28fa884f709f413d8d1a8707154c754435b87062554247897486473ff41ad832327591ea63cd8d6c8cc71ea4331437fa2464924922836918690a9e1bf82a68f6b301466a880686ff0dfc3da48079b4234e40958c9e8253368469c812919d5035e13680d704e113de15f82f687470e8c27b415982b2201c646812d19c1201e0958129190920163ba81848fff34ec68c813b1b491c5e38b8da28cc7487c577461186c638fa12dc25b0ffd018e03192650249096e12d86630c21200668c8da50286334a3ffc96512c6196c4af47818f02176473147fb8ff6045413847fb84e23fd413a4383892612444a5437f87060dfc64b46fd9b461bf43148d988fef218c42b90a110a10c8e1d5856b1ffa0ebc1b583228aa715bc0f3854489ef3b0c75440618aa60b72019c03319aa018427b47f58ade07040fa47f183d602ba3f7c58f21311fae38286290a26448c05d45138dfa368a0d5c59305ba0b6c95e841b047e13143a081ab0a251fa616382da8fcf3abc6b047e19f0a45423efc5730aee230a17cc2f91aa51dd6138877504d91f6e15b82da8faf0be46e044f78bbe177427b47d58cba09c2382c3b90e0a0f7c4ae47d386b64c2a3e6c11525fe451a3e5c1ed1d9d1f262c985a88f8f178c0f880810cb9154e16c85531dcd1f1668a8d85027234da3e1c26703e91f0655f8b1b157e0f7c56f47b38a6a41ba3d8c53110091ea628184ff15d5189e2c986268c53164c3d887b307c622aa313d20923e507c60f181f086430d6c19045bf8c4e16fc314479b9aba0be46c3478f8aea20fa3b5c3e7143d1cde29a937e83ab0c9c032409b83aa026a127c24f19c91cc62a591a3227501ee03d8cdd01f2338a382c3b9129d09ae2c9826b07c63a62360d14325e9028605080a3013e3262345c29700c9156e2ad899509fe2642140c27d050236da309c27d0502351a2adc50326b913de06884f689cb09ec68544dd8cca0ace15985e2899701a412640fd805a03f2127cd63049e3502222c4cb1b110efe29b81c7037e13ba07ec02b198503de27780c280f703f407b8d0c80b7334c650805b00f50eee75c92848143323c0508d5687730f9c1f18948826f34ec66981371a31069e0d381ad04d101ee6508ced00f63462036c1cb00da08621dbc61b1d490e7626485330bbe13bc134434981561ea2183c307003101f61a4807c870b14cc29f83ac8703218c03c891a864f0e3c1f383e315810bee7d58ce4817702ec1dc839c8177331468381431a7101ee05d807a85070a0c17d8cbf06fe32e217dc38107063882141ce1b19760e14716425b8c220eec1db8cd683e709a416a41dba7fe240a0d0d0a11175035e0dc80d70342076c9ff838e83b706e40d093ff03e605a40ed887683e7068406b86ab0cb219f20d0c1a1120e06e40b480d7071e076c43b879b0bb6177c2f0825904b6090c2ea858f0d8242620edc1b71f461a2c0ed41a181ae06e4850860902d2235499f829710de0efc0bd88d081af096c0dc85d50abe194433980d701d2241a06bc25b0baa157c32b849504b617542af86510ce606e4074806501ae1cc40b488b5034221dc0bd88f10d4a235a0d0c23f034206e430981b70ab63e8c38283270dda15e4463878b11f21a04521849b16a2237a06bc7852552035a0dcc23f0372229c17d88a30bb607cc14188a90ce613920f9c23f114a06e445382fb1146157c44e85d504b6194433988a903e617043c24283847e22940dc88a705f6228c14b889d0c12184c2f085db046e07cc3c387850e761b7c39e842b050603940c3876b0896114444d84450652137444f85e91fde4a7c83a88a089bb157c26e8edd114213e439b476b852e182484b86270bd213e476e889e85f708fc44e88a50372229c17d8895052e22648078fd30ed6227c43582d3037e10223b5c2250ed61a24180885085f708fc4528297113a06e44538613092a0824435822505f61bcc2e0c73d201e2262013c297004d1396272889c888f407c45041b9847e22742f0823f048206e445481f30f061a0c3c2873d04861f0431c902b10d6227c6f584f9114a179c94f41f3a55221420dcc23f0bc2090c120889d0372225c3c787c10bbe176c4288155094217044528297088e35b4435825704b208bc0df81f28f1f08fc44e85db09cb))) (q (q (ReplayFast.packedGroup 6 0x122c1b444b5807a12d211dc603053208ec17284d722911d3e222807913a51d0e244860a8e77127c05e47358afa4392396ce011c551c362448485158d1bf61ee8fa68a1b122c28646d18bda1d7a212c42514b11ac633e8b868d5312142448ad4825735ac0958d2c8d47294c6b5412b825632421f4c583248a3ed411143c38bce17cc51b41f986561c2c39d83c307d207e234ec639218a42cc4e6453d96fe14f459d46999d4a33d2310c5e70c4114362868ed5218910ae1c786b116b906d62f3823d036a4b8a212d3ff15b106d617081b525b6109436e842a8d0308bc78386bf255e492475287368c7719cc80f419d84720672308cf3f0e9e3bba306c7510d124cf226cc52d09b106f62a681bc83a715847da91b103a516a634186f68b170e4c0f545738b0a08bc970456782b2191c17d455b801a021438b44f185a213c22a9cddb0aa634921a8c351051e45222a9c27f1b75024676680908a2f34bc09d8d0e827304e46c3413f827e34c40a28d0689d7356c2568d5c870b007c189838484b313ac22a9306830b201412c818489d740b45b044dd85c2242a1d3c4450902121c59d8451074d111622284dc87fb015402683fc89c32a042288a7689bb2b1c22a8ad887730ee422a844d146d0ee65158451146100b61dc802c896712cc6cf435986b24c2a26ac5350a7616da259cda50962366209fc13b027e3442222c451089a2b4217ccd7305f2358a219c7a316e2263c2538b22885b324c0958d2e879b115422688de82030f3446b40fb81f604021efc455079b114446643a381620e8c94743c990ee11444384101820234321dfcd691a2609fc6a541399a7204e468b43bd86da0dcc1fb43b38b2218321d5c0b1225506564b48195130103e607c8d12874f2c042408b6083e7229c0f98904873314dc10c434385460d0a1c1c48108aa10b219ac3351af1075e0eb8b3d08a211345b1436989122b6a1a2c3451b450c8e1918da28687366c6d084b11b290a8e1a182a286c70fd41f98058869701548ac41c18382006219ac3351af50d166cf84b31b310a8e1518d9c86470c8c6d24343895a12bc6c94335895a35da191c4ad1b3d0c2e53983dd14c9050666881411a2d0ace05591e483d7167c0f5428392ce3d7c48f425b9356251c12ad0a112ed088e922883083b7076c1c74207852e1c0a0edc1db114507fe13b8b671d4907ce9ff890883e30ef46b5419185c606420f5c5a70a8907a61b1835f0b6d078600f834b068a319a0eac2e305561bc422c41ab85d6361a0c9c8ad0d0605f6245907a826f12842ab848707ba1e5a093c2eb0946049a09ac0d519d5049e24184b90d0e42aa08ac56127f502f61478702816f003c512402d92a20f744b0401d8b26007401691bf016e02f4088807c817b14e42c9867f1e8d02de2c9867d181100b60168e65005a02dc00e85930c9a01f40f0934e80670da40ff8254805b02dc019801d0b2646fc016807d03d60b4c86e80bd09ba3f6205ec5930cfa0eac1918134805b02dc3238fd9016e164c00e807d03d20b44323864d0c9646fc0198221022a049c76e8d990b26075401680bd03261f02093c36324ba184494981090c360c2c2704115816e191c3258fcc816f02dc08a83470b2619ec00e91bf0066396c84f92350b2204dc3e58126826f0da43e98497026b0a0c03085131161045605b8033003a164c09a82050cf618648d28137068610cc08a4135816e04d472d4137825e19ec3338552826b0adc75c8f4705ed045615982d8816f164c33f89f3246a007484f91bf006602dc24b86fc816f00744f98f6b024e46fc1b680b70f960ccc08a4127803a164c03e4115a53211fc4f9801d1ed6427c019844b0766162c764825a816f1f6c1038eb480fb14448228f7908d500b6016881507c62b12030cda31b3212bc6d240338b2600741af91d50d3a0da40198061245501ee0fe82070a89018661a85108067164c00e835f23aa01f4030869d06d200cc1e6846b0b261f2c28840338b260d7c8ea83470cf6455c222869d06d2088c01980b707b60884732847f00f61eac808863b021f35c413e8d1880fb164c00e835f23aa396c2c9801d06be1a748ea86fb0fb501ee2a5926d22c101861af91b880bf081474840338aea15cc4d0401d8b26043c2d4801d00661d048ab8c08806700742c991df10524772016c3e71029007600e811324ba05f200ec10f0b2616a4087859302fa00740168363208a49749a3912b0f7a3aac93080530212159c27081e70a2e173c2e98c3d0da100b6087801d02fa0d8c2c9925d00a6042428b861b0066125c325864d080a00b422484eb00e100ce087859302fa0d8c92e80530a2e042401f9347208a489424a85670c361d0c202836d143613ac19a912d075a01840d584d50f8d007608785930b52164c0be8363021e00746a7922524ba0424019813700fa164c0be836324ba014c28b810f003a41141d383990b160e0a00ec17d06c648942c9925d268e014c08a81090a2e01ec02f8d991ac200741f383df00ca000c5848127041e3c32050c06500062b2202fc423026e017c03ece5b0d01017e09b80a106f6017a03dc5930ab5017e6768ca11a761aa468c402d819e049415d8df6803b01ec00e8d991ac233b46b88ca11a7634643868199005a1a6403e86a31b1e017c09a417d821e1f9c2c9835f208a0ffc2358109022a) (ReplayFast.packedGroup 6 0x35606a8ce4815f324c0578d528343068444b469791be2334850889a8d1f25144d490a112e903d616c80f505b51a0697585968cc74cd40b9462587f60172311cf570175084e109854086330c644bb41398c1e04e230ac74b03dd04fe6b9813f1af50e560558fde8007000c1ca4233800608ca2c5c0030b15178e00193d08bbf000c3e545dd8006207a2ebc003103917460018680830b000c0c245cb8006441a2d7c00314f90e8e00183a283d7000c0f545a180063c522cdc00311b900ce001803280f7000c03d45998006492a2a4c0032625151600193e0862f000c18b43bb80060eea036c00300d91506001878c8a7f000c3b941e58006079229cc0030de914ce0018aa28a2b000c2e5450f800637da0c5c003031514060018d5e899b000c78544c980063cf2263c00327d901c60018070898b000c9f444c380063ad2260c00327b512d600186fa88f7000c9a7446980063aca21fc003255d10ee0018f22884f000c96242118006084220dc00324f90fd6001841a8743000c76140cf8006033a131c00304c50e7600185a08723000c21d4385800636421acc00319a90d5e001914e86ab000c2d7433980063aea14dc0030a89085600185e283df152c7e741eda18a45841c741e1863e27620d5c5e70be22d8a0d3c5750af22ea20b9c011002e0ddc0ab413f828a343a021c0431ae504e63b882eb0671046e14b8624810f445c04341118eba1aea044c605053614043114087a492021c04480bb001a013407740f58ac606fc11787c304f103ae2f3933a814b0b9c73440a1a27e038c070920b009a00342068e61012e02ea04ccccd1b39013e36a88da8087010c6bd400f811202bc027800e81230dcc9c3407f827e04e202fc00303da01ea02ed38d156d010e0a38cc8801f49240438089042a003c048403b85de250a018c6150d420b62017d249017603c490180f280430a3c3e7401f894606aa005c39106b1000e29f85dd08ea002c25a80028017000c0218039006e00d42eb85dd098a1304234842706aa2082001c01f0006488c010801f0006175c29c853f0bbe00ec01781111316002c1ce85b104de03ac2cd867d0d82017c338402f8076007c017800b8042002c018801f0006484c032921711ca314201dcc530043007c0019223003e00848ff807e8043007c0018741001600c42eb8539242601948fd86470cf219c401087db23c5008600f80030e82002c018921300ca47ec323822f0cfd002e018801f0a7214fc26184c5245202644cd8357079e175c2ee843f0a7219a40f7800a803f000c01085b5003e0444001802100ba198c299803b0a7216dc26184c920ce05fc266405d80060084018801f0c8e16d4287906721f900ee28a802080631664001402197ee47fc00fc15517ee000c29c8c090bae17742ef85d10cf219c400f82670a91007e2eb85390ce2007c29985dd0a82177c2e881f50061007e23d800382aa2fdc010805d007647fc00181a7098e0b6a001c01f0626175c29c853f0bba13144cf80991336484c1c2835700ca000c5a080a1087e0f3c41e8b3506562c2202ec0210222017403fc02f18110176088884300772fdc422802197ee302432385d70bba177c2e8867908b60084018c7db023500863ee8c0900ba05cc0e8817923c6191c29985390cfe16dc1d0849706f604541fa83631fbe029407a81e1006220fc00f8021180e00ec3478697177601fc5e241739812191c299853900ba19fc2db83a10a8207d42eb85dd0bbe174433c82db08b60adc08d405d97ee3024323805d10861fa426184c902e51fa62ef90e904d21f762eb8c090c8e19e422d85dd0bbe17442a4c4e302350e7629985d10222210432841a7803e0c4c2a085df05ba1fa40d385490739198e08580ad0fb9145679890670a2915260d685d70bba177c2e890f5040a1522266c385003e0c4c26184c512fe1334628866315d9211684f91e28e8306b487e450f8a72130c29984c50b72143c3a091fb071d133600f8c11099a3142421c385092d21060d685b125e920fe5f8809f177500c6018802b179107be3d18c7e82e707bc0b943a18742044438f44c78a7e132426381230c9120de41b89629077157c8c147059bc21382021c04300821452016c02d0e0920e61708ab6906f24d49ff896689cb20dc13e84e4906f44946884835851e0a5c49648338c12183c4d542338ac6160498980b1046520c6739864e82df094c6cf40fb871e42ec0b740f981f603e46b447058e0a2622417c01d08c50e061c089528c4b180c8bc86249053358c40c8d7a904f0adc16a47598d92482c86e80e300aa1d62411c1c91dbd04b66f98cfd025a32ba0b2c1652731207e2af881e850312bc6b3427b850209ec68e481f8b3e0e560588394903b167c1d14819a606127c1834759880a1104221861b0eb11f9e6bb87e71af52056147829714611fd66ec8d2304fe36e2216c42d1af11f2e21b8fa8860f0a3c3e540818e6e15bc04087f5060e0eb2404c4e51a1920161748b488f6704443d940a5814a0e12075c0e301c2437407547e7896235d23e9c4631b3d1ece0e1856d0f621ecc2a247cf852e28da135c26b14391f2e14b8a268f9335b402584ad1ad11f1e14f8d628f8337a42568de485471ef415187aa8f7b0f6c1a186471af612c46bb47ab9b2a191c6ba404b8096358a3cbc67f1c591d7e2c287ce86d3)) (q (ReplayFast.packedGroup 6 0x218c4268245267e2142122c245276e213a122c2250a9e198c43185ed214621742fd856525ca410442f87491d5a12bc122824710aa07241df46638bb23c5c3fb465d88c60d0a0a4c56b0b360522324c7f70d16023c2c98f1305ea0f843238e4a830f061c30482910dd2252c8628ff70d6d00d601a8720838300d40e0462f806a198a018c035006105ce01a8172810300d40404363806a0d8a30fc0350fa909ce01a82728a4300d42904613806a1b9a0afc03502bd134601a84d08beb00d436d45e5806a1b32295c0350d85149601a86a08a1700d43494507806a1a12282c0350cb9105e01a864887e700d431743d9806a187a1dfc0350be90ebe01a85e486ab00d41aa4393806a14921b8c0350a150dbe01a8506862b00d41b842d7806a1412143c03506dd055e01a8156803300d400c4059806a01620c3c68b04960a7c11c8609052217b424390710eee1df436b873d0d121b4477486b7089613e4129825102d2101424b8df31baa19fc33c85850c320a1c0c3932b1c2e25bc49b82d71fde0b842b1843f12da0c5400584de850f17b411c86090c6e1ddc36f8e43050d010602085810ce20c7601a84d108d10c6e18d86131a910c6e4048d10839f35b413e8d168083160423480350082186434584630726199481486170bb219cc2b081cd039e074c05482bd04e6105c18e833f0635073e0e78543075e0d0c81492528727010430b86190bb20fb41f9833f077e00d41cd83930b160c440e781cd0c910efe2ec84610a8611d2020d2dd06da010215ac29711bd056e11f80dd825e14fa020c5810ac20a6c15a8f28807f122c6d1403d81ba0f4a01ac03f007a056c01a403788a212646ce40358a560f64020803f054a1a2c01b80350f520efa3e7c5810535129671c84a51c491f2e1f18e308f531ea440d8451101d1ea66f0844d1049167684b906d128512be2bb859c83e307c43d484af235d1db614b828f041512b66e484ad1b9513ae2758d58895b12b46e3476b8c8a0cd21a4cb5506911ca69649113102d1c8e2f893a08e4304bc32e82148e0744ec0ce87768dff179c9744039807205cc1a045899b3a4a0471444618b0211a2105c88f125a1184527820b0e52284403281550f3a2944047838f237628dc24e80a488c318c4394820b08870b647b042b19b0637f4708420b8886293c03282b104161c8479684b9089612ec0aa87bc8887110c318867888870ac41058771111e28c422192c9149d110e032888f125a28c4158820b0e421bfc51b8f2d097619cc49d876b071d0ac60328a31111e24b415887d90946128424e8a51144e28dc1b98e650b1a396c1a3861900e20a6c2c482df036628440928461019e18fc527420b8d6a3cb43818a510416417c527420b9e5a28c444786310886082c3914443911e24b40328a310dfe12e451b844b080a18644f98443022e03940a582df26dd1c0e7278f7112591be624e8f488dcb164c4d3891f044a24c44d5829902aa19f46b08f5d1ae1081e2518206807700ec41c423587ce08d21d0c3a100e5029608e938d0dca0292357c2971be9188e3da862289af0b3c870413d817644fc09e4439a096434c1c2c61907090f96357843920d50f8633f8f548713221c2518892820b041492642ef8abe132214ac8b5052a2b643b68ad0852b0a5424f8ac11cb6286c08b8af505de2bcc7874295852a1e0c177838915ea286c7978ac0852b10143fe87f9148a08f4177860f1f461be483684d70e06066408b8721052a0314730847f158212ec1f083e507c6089a3b6c48505ca40ea13bc27719e91d96175876c8d5f0e143b743d9806a3ef21e7c38501e50d261ec8349079d1a2e40683d2899f4a8441d440f85a21f1a1e9c3d3145a1abc5a488cf12d6103c5a387651592133c3b88e4f0d151d962078b4707a625ac3578b49145a1f2c53c81c90b5e2d0c09c913a881f0f4c51687cb14f2103c147896b0d5e2d24175815505a2019414f82071ae235942549237104e031459a440f87a6103c51646af92d605543e58a7905ea0f4c516828f05ce42da1e9c81300ca0f4c5a3923d0efa1a24554896a8d170bac3b243d380ca1f2c53c823f025e072416793b705922a44402868b1692045c23f896b119e0f4c0b49167166a28d48c6876516822b243c18e130d5e2cfc724831f13a91f2e4b5868b2672233a3b2cf0f262a2d045848a1b0eca2cd23e1c67d1d411e3611f850e8eab179c30193f48a370bcc30785f30f1a3b4428d8ee30eaa1e2a3c6c2f3218d1d563448e7e8e1b15d417281b722424cf21b4c36915b110963c88e5126790da656b88af0e1a2b74212894d09460bac80d87830f161a0c34493f314321d543cf8adb06d243123aacad715ba2534301847f088a297a386c755115e1c3456b47558f8622bc23f894d02aa1d5414b82e72672362417a8a588eab1d540758ada8eab191c3c682f50eaa29623e1cad708c611140aa8d9a8ceb19d46c4478d95b20b9c6b98297263a373a37cc2ff0de21bbc5228e4f0df11dfe24586388c47188c09441c5a03a089479341c1838a070209ecceb198204f4670477388fe39dc37447418bce46ca08cc2e102311bee17088a88deb17c42f78b4c867304bc96042f18ac60ce201dc03b05e20bcc4a146c1887e3e84783415d89f213fc0ae46bb81d22b42119ca110d56270210ec5810466087218bc3170efd) (ReplayFast.packedGroup 6 0x18240738a7f09021192155c37b0d1600e4339823307ce118c15587050b110aae5468589089a2a02119c0390b1e186411982879cb6399431f86430a8908ce119837b007219cc3d7868b065e0a1c4a18935126e403c1b385770e5612043b3838712790a1e2508a7114d2403c2408455276508ce01c867306f60fdc0fdc7af233d07e61c78673156904de09b868a812b025421e4137826e41c43be868903f2186431893d908b504de11981fb026e29c20fdc1f903f6121c1b98e5b087e045c4e086390ef61acc72488a48467250c83887770e7a250c807893683f307e454690710eee1cf42f3900f09c2425a0fdc6310cfe00e20fcc68b090e42cc3bb873d03f2127437f894283f31a2c24390b30ef61a1c8199019150100e601c81fb084605540fc868a845b157c10285410b7107e623184511b3d00e60fd8039045a29c201cc1f900ca00e455a81fb114a1c443808f5f04660b0c54041f980ca07ec3848753088d00e60fc81fb045a29c4211858f0cd2250c30b80e7094e1fcc6958e251e3e00e2116c4231642250c78f86f900c907e63458fd705be179c0fd842308a241c40fc87770ee22c8439e83fb022e4d4424e859c83f7466c5468a8714ee11542318f8283f341c43bd86870bce121c22881f909323e420fcc935093a12e20efc5e7234e407209eced52035048e09184168253164c35840d38f6a04a4069813c82031a2c1e68100837b06f439341939ac620bc3e441919296057c0c88ad521021e2c3448aa915a106464a5819303220f4c2228ad1158e118c24e82971bdd064e0c883d3088a2b1c23190eb129646a475387148323252c70b8a5715a20a5c99c88ac82bf057c56981df142e0644567819315aa19cc1e9828f053e0dfa0c9c1df0325057e0ef8a1703222b1c0af89c7129642b456885a90db9057e567858503222b1c0ef8a1703f6295c0af8acd037e168421f8abb06ca15ec4a590ad0a36129c3708ad505ea07e20fdc1b515a1077e4a581df14ae064456383d3093a029445641df959e077c1438ad283bf08b456a8191158e252c175815f159a15e40fd87850e7a077c568422d92964edc17a8ad320522b444e38aad0ded06465678ad10322295c1558ad52376252c56981b78bce06da0efc5e70af218141748297136a4d847f784f9138e37ac565419195a22b3c0c88e1715aa057c5668579039208fc14b92ed0f0a1e0c39e86831fde2b2c1cb855d138e132437b8ad3059e3c043cf419183262b5430c81df03262b544a58acf142e057c0c8822d0ce62b44569829904f108b611785630b0a3f0c1164191938e06445684193942e2b3c0af8acd12960bac28d8ad30abe2b442f689b51e1e13f43c28acb0bf641020afcacf02be064c56a8ad11296081c1e941938326186c50b91d715a62b4414c861b129609e40efcf1714ad064e50b8ad1158e0abc56a861703be2b2c3f28ad307a6395c0c9876083bf0abc56a8a1715a20a4456381df053e0f4c1bfc463088a37c20efc67315a6077c1e942af942e2b1c568894b09524c6a0afcacf15a2057c569855f055e2b1c303837f15aa0aac52b859507a611fc2228a5f12950dfe0af863b15a50abe0af8ad3055e46ec56a42af8c3604bc155878d14ad057e1bf8a57129604bc0af861b0a1e17841218241055e11fc29542af855e2b421bfc12f02be186c3c6415f95a215fc563837f15aa0aac52b894b1e8a1e0c34186f7138e158c0af437f825e185c1e9844508c62b1c4a5849d12962b1c1bec3cf23010aae32c86ba84f30b8c17e82ab0de109de14c82e32296139a131cf1f02e109162c2823f025e07242b182f1045e09e495b9027062a0e4c8918215076e08620efd2cb1cad06de14b92db0de24dea0d2c90712061fb447a417585be1c0a08fc40d1cc101460288865036e219c08f884903bd047e08f885f00a221940ef87711c9e06dc433817510aa15f443186031db505d60db88671436216424d868a823f014443281df0ee2393c0db86d910cd01463fb81b7023e213416880511d4219f41688ea103921614177822f04f20ec42ee837f02ea13547c681a519e9014608f884d05a2014442e824510c21614177822f04f244dc1bf8276848b047c42682d1036e219c174856d0392429c431411f8392014442781b710ce091442e85f702d64acc88a88610da6157c72792ed0afa047a122c8630aca17ec028884f0d1606dc43381c920821e141fc811f88f62152028c245109a0b4c355856d025e0df48af81bf04f208bc2c2811f0bba1524363928b00a20134875928d04c6035a1bec1b710ce218484087871de63e4c122884d037e082423f82d30ada125423d88570812214c42a885d06ce3f12122c68b036e219c122885306fa21842ba82251fba3bc43a2437d836e1eb4143c55f0b2a135c23882ee848b06dc8c587ac83bf1a2c8898856836f091443281df109a0a1c79082df10c61bdc3b883fb1e2e21440db837c850f1a2c0ef884d048a219430c886310b2179c22893bd2039077e3fb81df10c6213c12288650be61fdc0e182870eee1cf46f68856850f09144328e591da6214c2308860848f0a1c1ab4245848a2184339868b048e1864431885908a20a5c23187f71be216f414f4247848a475c430424590ae1a2c4318de110c617ac122864910aa0f8c2bb84c110a612047e9836710ba0e1c3b39096848b)))) (q (q (q (ReplayFast.packedGroup 6 0x3ff46949335016e0c94096848f03b6419c798818104060dc43e842038ada1cdc5b741db81c6144a096c00f01c6144c99488150259038e1bd800f241a482c07180e1009a156a059c1551a52003c905837b1a52445c289401d82aa368a007c00f0ca60b3c17b812f1c06193a007c209025e193c2af800f0a22007476386531fc21fc438b91290a25003e00e812f0c9e14c432982cf1fc2082400781550e2e144c3df80c1024900763298209059e04bc327855f040605540ed80b3003a07be191868a81671a2c05981ee842f118c19140b3a0ce02cc4ed905903b641846e682250791080e097864f0a6219ba0f7c05110163622091c2d70245079603883a0837b0a8c25941a587ea19b20d0c1e5074500f601e871882eb0ebc188416b9d421aac3ba410b8eea037c009879502d50416076838501e1029e05392cf2491029e0d0810b085a26c4085812b0342029c89f8d15041e09fc6a640a7834244fc08280a7034205d40d190fc82eb042c0958d1504fa3612082c105014e080c0d2410582ea10b2053c1bd014e3a9c08241a59baa1f5c6fd4105834a37540de81051a4209f43fa41a5834206f40d2825f020a07bc13d8db883df09ec691827f1bb106f60d081a5085a097c095913f09c906960d0810b0d920a7c3e288350255042e0d0810b249906860aa815882eb029c753416b848609ba09ec13d0ded02fe17290e48137026c05f816b121224140ba82ab0a9a236439588f30342009c43c41a19212420448489050aee1e1c3c2874b0dbe1cf42cb84f91bd622442cb84ff11f613e43018e55089e2384846833682d705d415581a1034a06f484087870f061d2c341833103de0c2427c88d11bd605ac44141bda1021e0c3418309004e21ba0d2c1a1264a235a0d0c0bf11b602fc48385e70b2605d42bb82ab0a9a0dec0d2939706121de47799273062649bc43d90470da905de1fa82f6817f026c1bd8497017e026c48282ab06f6164c1fb8177119e121c1614177891a0b0a05fc2ab02ea026c05f857706f605dc46c88d1258e179c937886f2666220c89d87310eee13e427f86df11a608a49a182df234105de04d82ab06f6164c0bb83f70f2d05de1bd82890d1502fe05f85770e564aec46c87791cb102fe28185e906ce02fc46c902b1dd60cc204dc1750556026c0bb82170d1606842f4850325d643320d0c68b0a9a06844688413090223bc30b858700a212840de8e8283431a2c1b385770341085e04d817506ce15dc155868b042e23c40d0d1d308fe0e1c39381a0842f1a2c10b8ef309ea235a10bc68b0e4e235c24081a19d0601420bbc175055605dc483868b050a235c24081a111e213d477987271f49068634588d709020d9c2bb83870f0e3c6a0bbc09b0b261f0c345817502ee23441c188f482ef3f4c86688db042e1d1204dc17505560dec2c9809b0b9e17ec320864b07ee1a2c0d081770f6e235a0d0c68b0b2620bc1a28f3120ce146433485870c4e1f2a0bbc5fb02ee23d439588da82ef17ec0978257210206843c380b90e960b44198817683430b946e288d127d6222204dc2350342191c23f817505560dec2c983f70d16023c483862d18da026a11ac1a10c8e11fc0ba82ab06f6164c1fb868b18e231b41328301003a1cb46f0830b216a1da404dd081093e08d404d87868617236c12b886e860311fc34583df08c61cb2132c68b0c8e023a0d0c2ab06f6164c1fb868b034220bc1328301105e0c2c7138de110dd0c2e345848110dd0996417868b0b260744112834320ce02cc25641a182ea20bc0d0868b06f6164c1fb81750556099443b830184120a7c3b687c11bcd099679f8747148a3e8a0d0c8a509e221dc79f87510d12089445282cf0eda0c0a04dc3670aee1534779870b0e961d341c583c1013612ba0bac8c702ea2324155837b0b26068413282d107ee05546ba4265852e0994155886d0e7208943a8868906020142132c57511961f7c30b8f17034105d62a688c70bce099446581750a521f7c30b8f1700a214bc44b4175918e0c2c281817511810c2e15588c70bce153434041758556231c2f3926f10da153413288cb09f213fc6f588c3110205d411442658bce15d4301841104ae42040b58aab0a0621b43c38881112e230416681c304c90b0e0aa8d9485570dec314428580ca127c463425780a21a2c17584248467103400c41f985ca30da0b8c58d099905ae84091b50f0503460688018826f08bc0df8802812705ac25f8fb1050a0f4430e8694807304dc34580930466095c547803902e2114455a41719562118c1f38a8f06f638a43ab80f12302251201cc1370126095c54782330d1600e42c981f908a225140aa817120d6367212bc233026e00e4155859304ae07e2155c2ab06f60fdc04981370d1608cc1bd82ab0616467a155c09306f63e5212bc29702aa35b414f80dd04ae35ea119c0930d1604dc2c7837b04662a3c4a284a114e60dac1b982ab065e10fc0aa88a713860b6c72642ab81264d1401c4233893a2512049c68b007219cc11982ab065e0f9c0498a8d093a250a049c2330d1600e433982ab065e118c1bd870505860fdc9408093093a0ef461a8f7b121608946ac40938eae03c494083f712720a5c04c8d69012643ec1ff42c38466118c34582330e0a05546c942af94ee127449b42ab846600e4339868b026e0aac0fc89411516) (ReplayFast.packedGroup 6 0x4a6413b82ae809f1224242847f03224a6493492cf160e0adc72540038256013c0f68201090a11fc00186a90cfa020c94c81d70b9a4172100c15504960a6414f804b809635c20f6c12b049607ae36a8976809f04ac125804e82570a6409584a30d3504ae11d81ed05320144125815503a207ac570829f1ae235b402587c90c8e0a042eb86a3238604aa0f6c23b0532092c0f6890b0ada01440f581bf098e11ec4998743126907b611d8299049605542078051039207ac2d7855f121a11ec244860b121d07ae0aa868b0cfa3cac7b08d71170e0cbc907921107fe20bc259413785aa04dc1178698830306046b141e7813622d20f2c29705d20dd20e0c2e50381076e6588bd1031a1af20e0c2eb1241004e009800d019e055a07fc6b712ed02fe07f80af80f626a40328593015e26ac12b930f03d902be03285930c6601ee05780bf12360894032807b12a60f9c2c9867d20c214447bd8ec71b3102be02880bf12360894032807b12a6164c244807902aa18440578963105e163c11181bd1ef6323a05fc1c1128601ec4a9806500a212242b683e7037e076c4d58575017e11ec09941db80ca01ec4a98051091205541f38593011e1fbc1de87aa83830b442c98f611e2619f203dc07b12c6019424a92990363260424c846304a6416a03dc129092a0db42b580651cca392c731858d08c6102c206829b0382055448d807b044a13aa0d6c2d51ec106866d281451a31046e174811a8037006c03c8226833f0a5c4c041798b1e060a0bac59b02c30b04086c471053503f691a87fa81f310f41a9829280e7172c0398156816b0de400c40b1893610ba04ec59103c9023624590190dc64312005c2eb0f2100067b080b10b4e16ac2d8800b035a02d420f8f57021635ec991810d02c203e407e8d511ad234346638d6f069e10a404e87a10d1a1a44000869f011905860d6800b0b6216ac05880b5083e3d5c2d3810b1af64c8c6de810d9aee343c0c0915482173e8426440b5847e02d4086912921bd02d62d3859f047e09d40d081a925ba19e405880b5058a159c2a090f501c502d696e81ad0162002c33c87b9016a4c8c06dc2531aed02d67d082ee816308fc05a85b51d4e09c204bd1331995002e11f812f0a7e002c11f81c90592025c06d839d25720ae40bc80b106c644aa06dc161001608fc0e482c9012e14ec06d841f0182091206dc2310549002e04b823f02c2036c005826f067248540d88cbc8017058406d81ad047e072416480971d6e040c2c2823f025e002c38e821907b205d490a810a81b707241ce823f0592025c0d685851d6e0a6c08181e7033e036c19c4161839208fc16485a703d604bc78e8678820f030406181a904e1025e04b8f60820701a4126844081b708fc1648ec5025e08040b08ea515ce186c0bf80cf0489025e026823f025e167c2d885a701b6043413a810303920b2403880970432058475283af211d040e06d823f021a09d408383ed0b4e167c0d68e5b0a0e04848e4827c81b7169c2d5859f00a606b411f812f083e09bc08180db034209ec0ed90a504fa058c0f583c5088109f62d385ab0b3e014c18a82f10b9213ba13dc5a70b3e06842d585b1025e19e432b87b304f5076e2d385ab0b62167c02981db08824944277871d002e41fc935427b8b160e6c0e684ee833f068c0cf826e835b0d7c11f92250ff505d60d686c481df0064077839102e909b633c8f6084cb0b6c7b0425f85d21bea12bc48b00a108d61fa862f0069019e8cc806684371ddc3c2901484231c3c3898e4f0eee4052066c271083e1dd4066855d0b3508262c983fc80db072c03682110435079e298839883b7070c15c81db0f6619dc7b041db8f62076c0f382038cca3d820f3c7b10cd21ecc0e182b90cfd076e73590368337451c13641819afa35da085c4db021505c66c185c31b0d04b624984910321038e05d805081670b6c02082dc80c30184042820b015a18c42f3868b016622340718e65110a04b43c287830e7a1a0c20a907109f2066c43f412d80c2224c345808501c63994442849b1ee20142071c47f0d16082c05685e700c2224c30180e300a20e2481140e38d16082c22a888281671a2c10580ad0bce01844498603010a02cc7328a1b08fe222c0228a410cb613fc3bc84b10c2902ce34580ad00c2224c442829d110502b644880611126082c301868b015a11fc441845514be0142056c08506e602b4446858300c2224c3458e65110a126c10584511106118c719848110fe0d5c91040ad80c2224c34580851cca221424d820b08a2164c18282ad11110216440868b00c2224c10583f90f0a1cf4807888280c3220c03088850d161134231805102aa054a030c68b00c20214047888c810b45ec030c68b00c2220402881550942021444880ad041602cc43f8487219241c2059c581209e461c2718d7a815b19fc042c061127619cc43f809b111901861a382df0b1a396c08b806110fe24ec44888830be202140b8850b10d207144464085910621f455384b510d1018670b806100cf3f0c2c68619050d018670b887d1cca11fc72d811706e60d1c16f889121661dc41fd872f10d210fc8db400380062e1c0c8400386f602cc2b680e3000616ec056808500ce20c2001c00300c21a2a001c0b30ada195407181e706f60eac001853b1061038e07180b30ada193c32a82d106f6)) (q (ReplayFast.packedGroup 6 0x2bc03582cf00a2003401d848912921cec491403b85a20b3c0aa8019001a19d415b803b00fa10143ac80c508fa191c29d8316815f01ac1678931009626aa035c0af00d602f612a89aa815f055403dc68b003201ec24f82f71b0d01ee006883680d701ac345800d128e24d424f807b12160b4c05e892080f7006400689350afa1a2c24f86610f0e3bcc2af80511ebe24cc24a836d0b0a4f22035c68b0032003403582d300f624d44a080af121501ee03582d30d160064006807b134e259c48f80af8aee0f8c3068f7480f701ac0288155003201ec0c9407d8f463ce203dc2d300f61a2c242870d122101ee3458019001a258448c857d093e07e433089510f0612541b68a45270611e2035c019001a01ac03d892b06a2269a03dc00d003201ac03d896706a2249203dc1550d16006400683e305ee360409483f680d71a2c49089470e7624d201ec07b071d00ee29a864d08f1006600c803d0076055434584cf001a0a7c414403d807600640358001047e17940aa803d0d1501ae00c803b099e060a01dc03b00d6060a039c3f708c606f2035c15505be01ac9b7846280d70064345800d24d20fdc0de406784a6364a01dc0191e2600ea01ec0fd037900ee00c867d1ec10066033801902aa0b7c01e868b0076382c061403b80ce00ec32284c480cf00f401d82df0306019c32381791c89019e345800d170e382c1fb846302aa12ca01ec2df007a060c3398f28807b157c01d82df0c260af43e7801980760b3c168801880770b7c00685350a8614ec1b6837700ce173c2e985d5025e17ec32586410ce20a7c01e8d2903060484168812302aa0c8c403803b0ede411403e8f8b089247940b3833b0b65019e29a82df001a01ac167861302aa1a2c14f84710c9e01cc339806706861f242d888190f35019e29a82df00d6184c238864f059e01cc15d8473042a1a2c1b682d1222e04841bb853b001a4a4423185df00ce0acc0ee8ed880cf0a7c0aa82df015e07fc0f885ad01b20c8415382e700cd02be16f831a80e7184c238868b02aa14ec1de867d0686413c231406b8a760b7c0c1866f209e191c33983bd02aa197434540679246012c4a9403b8c82085a00cc2e705d21b9417789a6801b00640068e5b08c61a2c01d864b0c8e19340aa849506e6398425985d900ce0a6c2c187570b321ffc0b74067896644641b98072801b164400c803b06e619342f1864702aa003417b81831b1100ee00c8155001a12541b9803b0d16019c905923522520304097806b0c8619f42c185390b3501ae32884b30abe1d5a033c06709ae396c231803b227e055400682f700fe036a033c03b023e038201dc06702aa003401d868b1af601ac7f88d6313de128c41a406b80ce41cc231800d228e107c138816b0bb619f42c1828680cf05546bf800d02aa019c03580af0b56034c01d820b053e0602069c3730b06157c1f8801902aa125409780010ca218bc7589131186a1c7c17d859b016e090c08380f6815f19f46bf406b8c6200ec05680d70d160144033815500d6040405785e502a61a5a057c01900ce18c401d80ad01ae01ac080868b00a2055424a837308de1ee404c80ab079601a461a82350bb609d40d480af05de1d5c15240af8032014424a862f0d2e02dc898849d094a147c0bf406b80a2055472d8ff302064c8a033c68b02aa06f2006c06708c61a2c01d83b502aa00341dc8d9d053e35a4069849d106900369db815500ce118c345858d0c5e00343398f29045a12cc80f829307de0cf2006c019092a16348498223025e0554345806706e6030c32186470536003473085250bb210340c5816302ae01ac1ea87570b32037c2b380e2801b0064033868b02aa030c32386430c5e424c097858d092a0dcc05b80af0b360d2400640c388c6023c07d8d9e801b0304121800d0c3e041c06190fb1fda13ba057c58d00320dcc30b901f0452004c321817480330dcc057813724c6073423c8475016e103400c8069186a164404881491ef60bdc3df41cd826e0dcc2af8583279104de09b83730abe160c14d836f258e09ca09bc155015e399433e846303dd02be72582f51cc610343c08e6508c61a2c1b984790b1a05543b5859a80770dcc057855f0b060a6c0aa824b007610ec0e684d107e6482c2f1829f04960be494a824e807704dc0aa824b05ee00ec2ff413786e602bc2af85830536092c3399247203e06bc267822d09a2087409b40af815e012c1c7419385ee19d2057c1930b26012c33e80af009601940aa824b0f3a02843928cec8327092c345808f02aa0a7c147819283831a2c080815311bd00ee01d81c112620b8c509403b809600ea0f6d09b0cf1075e243848302bd0476097902906aa4c7a027c6eb01ce127408e916480971a2c001c003009e075c02581ed0b2624ec03383f70c52026c8cf84a1115507b614c8463009e092c0aa829f07be35a2025d25b053207b423f8155009507b600181ed0ce60a64027815511aa35ac6f088b31ad224ec23141ed85321e4a0ebc04f00a1020e8dd8252809f092c14f8003009e0a640aa80831ae21214339819312e1034e010830700cf019c7328fc30c7e14fa041c2990095013e1008155049611fc2428489009e034c031819124164a64934922f08c60b4497e81bc80c70554069819124160db4031922e809f000c250849d009e1224242847f0322) (ReplayFast.packedGroup 6 0xfa4050807919221f3464d407380361864795866502aa361c03984511b3a1f3483581ce80e70b9c08d40218b9e014424e80e71a4e10e46ce401b8d16186400d811f024a0a5c9bd86f30e7a403c039401b8c2e18642e780770786008400d892700a226044be8187091618dc48a856f0eee41044bd402180ee0a7c30c802105ce05546b886651ac901de2ed93b1059a006e2ed93b10036018c02081a8803706a42ed93b10c320da4243869d0efa1a243bd86b30eee1cf498c81170c2e164c0f981f1026227944f187bb00ee179c14b909701120c0c22f845d003507ce30c8369090e1a743be8689056a4dec02841f18c32122c3bf80630ef61acc79d81a9022e0104724836883db40a4166820282b3037c48385e710f640743be8689026a3d84025823f02b2059c7478f61051a0974181822110464914383415983924f64165408581be1c8c46d402389f61cfc7758022808f298c0f68a5d052e05645338047010907b6531808503e226dc2ac81ed025e056453385e70c1e0ba480e80271e224d843bc8a61114214a436581351cf107c60f680850bce05645338deb09f210444da8a610a1222820f6ca0d0522056453380850c1e07b44db8e5f0eee1cf435b819083db02142f381ed14c202140ac8a6705d22af20f6c1ed06e610fa0f6c89514aa296c0ac8a67010a298c0f3c49f0a1901162f8849f090601120acc08514c6079c1b4893314b612740ac41e794c6079c530800d1c8e11fc49980850bce2ab452041e7810a160452d8a63209e0b7c44a848b052e20b48624159811a2252006c36d001a05641b9836d03ce128401c893283cf00e452a41598b260ef41b9836d03f5029e05381e702b1050e0a18cca83cf44fc7b941dd8a660bda0e6c1290fcd072e28b8d7a838f08cc01a4003800607b2059c00301650706001826c837b000c21541878006061a0d8c00303e506a600183e081eb000c07a41a780061dca0cbc0030d1d00c600180308327000c0d3418b80060d6a0c0c0030df905fe001853c82db000c0b64179800609620b7c003074d05ae001881082cf000c3ed41638006138a0b0c003032d02a600180a882af000c5034153800646da0a4c0030be904e600189f2826f000c1634135800619e2099c0030cfd04ae001867a8253000c16d41258006260a091c00312c904860018904823f000c5bf411b800626a2086c0031725041e00188a68203000c46c40fb8006240207bc003149503c60018b6481c7000c4ba40e1800626b206fc0031211036e001894481b3000c5dc40d780062692069c00316f503160018b2a8187000c5db40c180062ac205ac003125d02be0018496815b000c57e40a180062552042c00314c9020e001891c80fb000c4cb407b80062d72039c003167501be00182d880d70c3c20680b480cf04e4768406380060b72025c00304c9007e00184428033181435b400d8072296a001c0670d16055400f800d00d6000c025808500e6368494c8489090a0642001c06b00ce1a2c00c800d00de000c031847f092a22d40f383dd071e46ec39a890680c7000c0aa806b00ce1a2c6d09299116a120446b4003803e00640aa806b1b0e019c34580031af601cc6d08063018901ce03581551e6e35ea037c01f041601ac0aa8003001a231c0508135161501ae033868b02aa000c00684a1094601ac4638b31127646ec560838f07ee0c9c24487ab011d01ae001868b094612840338155003e00340258881145224ec8dd8a1507ee09ac24487ab1b31019e345801f00060034033849d094228840258b1680cf055400f80030c62019c056804b08c60702033c01f02aa1a2c6bd80191b0e000c79586470c463684031c2b709121214031403d852a2c0a00fc01f025e000c00c800d02aa00f49db8067080a24ec00286190d16447c1fb80cf024a069403780690c8e190c991810d0ede199c0b84067807a4edc033856b092a0db49e74067803e0554345800d00e500f60aa801f001a00f4167823f0bca49a41fb867d0d1603f4259403d803e0bdc0aa8019225d007e2af80030032003401e867302aa1a2c00f82f70b0a0b3c3cf81610bc9007e6c3801f09422c3446584850ce900f62af8003001a3b5c35585bd02aa1a2c01e858123760874794822d08c606f41a580f1190602643a78100807b000c3ce8019001a20ac17b84a11c3100ee2e68432806f1614007402d88da1482007c0130536166c0e581c702ad000e01b8003007a00ec016800f007600b40aa868b00320034033856b06da094c23187bd0562165433393c880cf00b40aa868b001a0fdc32e402d82aa003424a83f7005a118c033403b825e055400c800d080a24ec002861907ee00b40d2823507ea3604037911f0cce190c086403780a2055401d80030d160034492820b007a24ac04783e3006e24ec1fb892309121eaa01bc92708c600da01ec155000619cc04191bb0fa500ee001868b001a012c4b1803d237606c2001c68b001a014401d806b12ce26ac0018931025e4634548895708fe0f744bb8de1097a1c9c779828309ea2664999831f0c5d01ae0aa807b0076055400c800d0bca01f403587a304a6470203ec23f057e20d485b406b82aa00ec6bd868b001a04cc24f812b12b224946f085eb025e28d44af8579023500ee0aa8019001a01ac057803b092a0db423c82b725321e8c6c3403b8d16))) (q (q (ReplayFast.packedGroup 6 0x247c17491ef1235003e3458049001a122c007802d218a246a016c049001e13743be868905fa0a5c48d400f8d16012409481551af618bc006875b0096127425082e71ae63ae4332805b025e00b4007854722a21dc41fd938d007226ec4dc8047080a0e7c04a803480b7016c4d781b70415016e0be80459e4a116201ec2b71ec100de01480628067018c7b040298d1604e40aa802908c605e40b68d351b3a103409d80f31a2500a601980290272055498f848b006e02bc04380a6806f184c16f83f3047e4c7c98c803713ce2cf42f881c50b5e2df201bc49d1b4a16bc095403382aa00be32c81350f3900a698f868b005200bc25182e9006621bc8898ed51ed900ce2518559027a235c2f892ac805f1a2c1038120805308fc014931901bd00a60aa823f263e4c6446d887b05ce17c40e281591205008e2b185a7039900360068077024100860d8800d8d1600bc019800d120e008c0148021098e1e6401e402f8042008c014822f037e16042b181d1001a01440aa8045025e11a42d0802f006e08747b0919b20c215cc07a8ca10d2e15041a5809f093a40cc082805a8047008c2c98133011d008e2a58021001a017c01182e50eaa436c243803c804722e40b0809b21660dcc1d9877711ea1cf401188fd14361a5c0ec890680bf017c1b6854b1c8e11fc86d87e280bf00340108593025612d434b805f0162097c70c405f9f961e3c1b6859302563d842a582df00be4184042829d0c6a234c26c88ba80530034014838e805f00840998563006e199400684c1045e10fc02881550c5e0de4022812f0a0a071c29f80b7257e00bc0b2404580c21db413c403780423f5c09985630b0208bc21f84c70d7e01b41bb875f0ba206340378617038d00ce074800c804304a40e0804b004204ca014c29700e50086010804b02521a2c332805102aa35ec2508051001a07540db806110ee231c0978e7506e600dc2f7855d11e10086094800d00a205541ae400d8d162294006842300a21274022400d8d2e00a44548033001a228c009c3470072011c1f6841b041a3eca006c029115200cc05c800d00421a5c30c8e5b0a1e004c05b81b90491008601488a9114a014405c842308a21274231802106f90036014800d115100ce45281070066225483885c10eed00ce30488970066128402840458d2e114482e403380661a5c22881070c5622640b58463080631d425b8419052e443c44f806103be0c4c823886a80670db408385e7005222a405c86191c8e461c009847f1132378498488a30b0215840ba904e8053041c44c816b0be2183c0198697093600a4201844d202e084473d821b114610741ed840106263a541948045008e15841b68067075a21ac92286a720061dc41968896808b226401986970936183c08385f102d6086c2008e950652405c73d83db0052228c7cb84ab112d00ce4528107113217c40b58033112e10c41fc80470f06019c34186a710d500ce02281071cca02bc2b0806707da21ac2ac803300f10116307816b1132041c451854b008a229444b8de102ba1d02033c8a5020e180c44c816b098e3784451854b053a019c3a0869702ba225a03cc8991bc205ac30181070c7a1d043b884f91c9e04541fc889680ef041c850810080cf180c022889880cb02bc23c40419cbe082a00bc12f07c9005646f80651302005c546938d0dda1df400a40178092005c020878280af128c872402580ae00945c0804980363c5a012c11f00ca122c0128057039216444c0865900ce005c39989e4804b015c17a8b810c1e047c16f81c913020dcc23d8b3925921d9402487790a4e0e3c779843b03ba15744f28369004a2dca033c11f099a40a41b483c30aae1684033838e80af2604546806500ae279425a8369023e155c3f0938c80af047c1768a7b16710106341811f22262ce200bc98125522e0200ac11f25922ce2008c0790cde010434586710006173c2ed801b002204944c0819f12720b8497185e71bb6112c73a931d12261b040b840118d16004408d80db052e0b842288e150f9a376a008c07704521a2c0088943011a0142008c1b5133a0b841958e0f0682401419f830d0022005400b805500ae43ec077818f0aa501de4b1812300ee256a03cc66f0d1619c4001801b032a12644b1812300ef06d449a40738bce0b8496d86ac808304cc337401b8d1601e400d8077008201cc044c48b188a4ba203bc5db014206a403b80b3276101de0398077014201e40988665008211fc31b877b0d66006c30c861302aa045c1318088826306a47b080b3015d028603b847f008201cc315801b0c0201e431b815503da1df414f820b0eda1a245f982390bf24dec4b94077803618642ec80a1026201dc23b413180e6122c0aa81ed053e1db46b540a180e601e42458041003618642ec86370ef61acc23b847502aa098c08b836d0113246c724895280f3006c30c85db00ee4c62020c0730036185c2ec85e70be6082c03c8f550266010404488f9116a121c85987790e16398c3a988c6811301cc2f385f304163d540998041011201e400d86190916028488b815504c60e0464e40a19eaa1994309408980e6179c2f981ed041501e60d485db263201cc2f381550bde006c30c847104c626542ae84c480ef0554131805080e7006c30b8619035201cc24e849902aa014408d8123052e114421d808303a6) (ReplayFast.packedGroup 6 0x9c01d894280b700e426080468077179c0444035809200d416681c0806b009c23f80630c721df43448155006a08943d2933d0606418416f81c9051a024409b90b100e500d60aa81351b4a00ec06d80ae800b009c002806705c24b6c378876d05f90016028802700ce33e405e803500c6019c260823d05c2009c67c812d2002045c02d819112ae0464002836880b7009c09686370ef23e4c170823d2002045c67c807d010601d44bb80930d4a05a402d853500c9020e01382e1047a400408b800501060aa401381b50329020e170823d004e400408b808281270c6403a4083800a009c4b98119002901f62b4904702f60c4c02d4075804e33e44cc4067804e17c42f3897280b71dc41fd8f810a46124c3be86890ee20fec3bc8ef305c23e040d9852d071a01d47b381f4806b009c01a89730bce39d201ac34d004d00661a380108007000c01a802700c617cc0248018806b092c01a40199cea250a001c0030532009c0318e5f0eee1cf436b87130be618ac345896f0d6e37841eb84830b8a171c2df83130126094427c899102d2026c26f400380c6092c00181ad004e397c3bb873d0c0a0a640ef877107f6006409a80a304a624dc95582df209d000e01380630c0a0a640ef8253049600cc01381350006199c07b8186804f038c013819700b6027c07087850e7a1a2c807811a80b701440c5805b026a02bc00e4027804e01f403381e50235009e03380b50106042c013811a8217046c14b8197013603843c2873d00ce183c35b80e281c3019c976857d00560dcc07040b5832e0c7c05a828f00a2042c36b90cf01c5042e03382e904c101160c4804480db164c036402380460112009c0130089041e0ee804480030004022410188c2011207fc7cf00890336066804481f7042c02240f985e2011207bc31d008903d615c804481e3174402240ef8b5e0112074c1e90089039e806804481cb052402240e18992011206dc1af00890366234804481af10fc02240d588760112069d2b90089032620d8044818b4a2c02240c39f360112060cf29008902e62848044816f164c09940b38b560112058c5a7008902b62d280448153168c02240a78b3e0112052c5850089028e2c080448143158c022409f8ac2011204dc55d008902562c983fe8123164c288408d845e0112045c5b10089021e1f7804481030fb4022407b8b6e011202bc06f0381010637b8040806f199c15b8427006d013e0a281428027385c009404580f625c403d83d3008a2cdc02b8a7f05da013a02bc07b008a2cdc1e9838f093a01ec02b808111aa1dec24586872031013e006804f2719020603d805711aa122c83d902b0c7228bc0f08b4c808b015c03d83d312e2022c0408a2f010e0112040c61900f625c41738057080a04bc002852107ea140428a80cf022e391c53f823726a611fc37683fb20021df437786f50c7242cc17f89d902be0884823817b074a0e6c040408b80f60f4c5af8207071d021e23f929903ad01ee02b880d090617c431b87770e7a13a202bc057065e0aa40de405780f6021c2028057018a0434045847d06da0ef40c084d28117045c03d80c300ae03142be80d71d3e1e2435c82f3029a052c04580e502560554400405780f6030c0438a1b0326399423f8e5b022e035c1798e9f021a1e2435c814d011602441ed805680f70434043807b02a6031203dc08d015a021c0aa80fb00f6461c06b82e71b0e025407b875902c6035204ac087080a055406b82e71b0e461c30c812f01ba06941fa80cf0482199c12381291af502361da837b0515021e06b80d3021a1274043808d0186034c07382f5012a0b9c2fe409581923c7c98c408d871e034c25480e702661aba043c0c1014a03ea042c58d01f101e6054840d027201e4079807e80f302bc1b683bb015e15bc0944077873e084a039c10f1b1101b675b91410eae12ca01dc03b0f4d019e02d80e080c7002c04140618b5604ca02fc54315c5016e0248196805725644b1868b0246120c6f0805b0d16048c9de802a80b7016c091405da19e014202dc5f112b100a609c80290cb2070409a82b705d24042015d113218a25ca014c68b00521e0c5228683222624dc1728763022e10140d3875c80531a2c32c81831e1e399c01485f1090600ac67c89348057286c088402992de286c4ac402183423622007c00f120e008446d80df052e1824166800b1bc2077a007c00f0052272412d92c908ce1dc414b8624805300a400782cd0056002a014c00f0356016c16f82f7059a002c80e877d0d120bf402d82f7052e00a44d5405b801e016c14b8b6313564b243b883fb0c26017202dc05b05ce377498e8d8880b7096c11f8e808057003c0d5901d0efa1a243bb873d056e016c14b802a80b726ac016c2e7202100ae9bd89ab106603fa007c0e101e2036417382970c120bf4379873d0d6d002e00781c1025200b400582eb001e05540158117026a4252015c063025200a4016400b8016003c4ee400b8e521df4344800b005a003c02d400b8ee2393c01682eb262a3c3c7a2800b00c2277a005c2eb0efa1a243bd86870ee21ad472787770e2617c424181270016128c02f82fd05fe115c229865f014606642e2822b08421b3c015822680c3273c50d89ea80bf120c25184ba80574224015814e80b72aa45044045808a41ea016c00f005900d603181c0805b)) (q (ReplayFast.packedGroup 6 0xc00280490f4a00040058d7e800b009c3458011016e000c6d2849d000a004c00a880100420e540818009001e3fa40124015816e004434580051d6e01b47ed8209073e0272002c0051b31004e4178d7e80231a2c008882f0031004605b8322801704a40b380490f4a00b2002c0af001605541b6801107b6000c013846f0d1612cc2319045002604bc00b8015086e177c11a806909ee001200ac00326921faa006c01b003e037c00182f3004e007c006813502aa0054808401b82aa1a2c001802f003e006c0ab801c8037007c001847f01d6241a006c0010019006605b8d7e802b059c6bf40138062004a008c0070016023c345400b826a02dc003c0270022028c00386710452176c00d800b1c8a0db400a8019254a15c40094019866a1a2a00ac0f10251002e0518007018219c42ed801b001602bc00c80a30ce2006c06084c3043d002e95280af00264c742b8810104d2078c10f400782aa0044345802b0146039400386690026008c01b40078022001c014802b01460394238866508fe0b7c08b868b01ae00cc0bf8015218a367c0058771209a1c12019c0030966127440084cb094900ae0aa8029000e1a2c00880a306460d0c058800304260264667817902de122c07b800c80533c7c003c0110146413c0038029009a00ac01940298052004400380c7080a4e940768055006a0de41b981db1d1500d60088007018e028c82780ed00a601247a38ff3080a44fc23a80d70066087c06640298146413c00880071e8e0544063868b015202cc0ba8342802300d42319045002249740848113080a000c0148e6105423f0405d4029880a186405480a3209e01c401482b7046a004a014c0030152028c827802901fe08349914037825e1512014c00306e63f04991401188c61014051904f0c32004429080328023118c30c80a3209e00dc06c80390052418c202907301fe48d404d80a1030a066c7db80108053118c2028029015e11d2014c2b70052118a01cc13908c500de051803508c6413c202854309a211d48318037043e130c05740378a6e028c2319073208a00dc074807b00b20424051904f0006084c991403788c6028c0fe904e806b028c7a384628067009c0aa81630eda1f1a018c001006500ae0978104804f00ac23e840509e6055400187ff006a179401581550006009c0328037006100d60158155000602ec23c8079039500c63d28106805700ac0aa803502e6000c01380bb06b2081410781cb006200e498c813480730de42a18535002604a40fa92bf04ce01ac068403580561ffc001402b8056032c0b6402b827203ca000c001053e1db40aa8d71009204d2000c1c3263e0b34762871b016e0284000802b01ea034c813811d06b2029407c80c5072605dc276804480571c6c05b808c805310142908012803f0124006400f801e00a4015801f009212d4025401f801e00ac14f802900060bdc40087ff047e01dc81c80fd003d00ae87d90eb0129003e00180290aaa2004007855500521ffc01480e702ce3d82014c0b7026a199405880a7053e00a482c8003025e084c05d80cf0b360adc0004029853e02dc058802900020adc833800301f602ea014c1a300a602dc09a8665010e02c404580a70052084c02f846b080d00a605b80b100520f1c1dd4029816e04d433280610346030c04080af258e0212013c07f0005007e09a81ee8027055400940198006010c9a0813e80270a7c03780118eda358a007c0ad042500261b080ab00ee0252002c0970282013c0a38cc28007009c004800f00060014009820b0d160044498805103ce0062009c003003e006c009802700a23c8416f868b02fa3c949f9401f80120a7c147801e8027002414f828f0026196400fc1350f25004e4d580118092000a002c009004e018c02087770dae0014105805d12e5001600880270012018c02087711c9e004c015800507f21a2a002c005001207aa008c005004e002472e8930800b001400182f5001e028c0084005804e018c345800900821ddc00f80050027000c0078027039203240c340058012003c0028013124d007e39e8009004e07dc3b683ea8007002400280271242250c14c80031272181c014806303be11443454003800a007c4a3805b004e00144a1801f128e00e4023800f037643143bb80091242000c9b782df033900a63458005126e0024002892112860a6401381f7222611543bb87130dae1cf472a83d70b7e171c18984f904a247a40b493711279007e004865900ad006606a802a801f00240078049003207ac4d54019817e009a007c0b7003e0026002800f128600140078029128e009c00c854b0bce48f405b87770e7a0a5c94f83a926ce13e449e88a11bd619ac00480628053003c00289430cb20064007802703061d5200cc019004e001400789431cba251a00cc00f000a250c01480a3004e48f43be8689006a4f6400c40358052009c91e87770e7a179c3458005001e4ba449c4029801e001401385510ab224f40318deb1286014449b84f901724b2445087770c0a1cf46f08620801f003c013805100921a2c0aa8135007d007609a801c801f00d4014815b004e070409a800e805300a409a8029006a11fc30c8005004e250c05b90c5052e028c3be851d0ce100a601a80290c3203742f081a480530bdc0c19010801f00a40074035800a00d449c868b00a2) (ReplayFast.packedGroup 1 0x340aa80050002000c0c181351b11000e17b8001826a009c01e800300020ccc01083590869000601380011afe0af407780ae800b001c000c155004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28929 : (runProg 6 (evenMask 217) (s28929,get4 s28929 0) p28929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h79 h87 h91 h96 h106 h109 h111 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s28929 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4514 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1160 87),Z5186,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2083,(R Z6330 u16 16),Z2083,Z2083⟩,⟨Z2999,(R Z7754 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z264,(R Z4788 u78 78),Z264,Z264⟩,⟨(R u27 Z1358 27),(R (R Z5548 u106 106) u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2359,(R Z6710 u64 64),Z2359,Z2359⟩,Z3317⟩,⟨⟨(R u4 Z566 4),(R Z4899 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5705 u124 124),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2675,(R Z7162 u64 64),Z2675,Z2675⟩,Z3672⟩,⟨⟨Z914,(R (R Z5026 u79 79) u124 124),Z914,Z914⟩,⟨Z1937,(R Z5815 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2834 117),(R Z7455 u16 16),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4604,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1182,Z5364,Z1182,Z1182⟩,⟨Z2161,(R Z6410 u30 30),Z2161,Z2161⟩,⟨(R Z3073 u64 64),(R Z7814 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4821 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5574 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2410,(R (R Z6792 u16 16) u64 64),Z2410,Z2410⟩,Z3412⟩,⟨⟨(R u109 Z644 109),(R Z4938 u79 79),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1761,(R Z5736 u112 112),Z1761,Z1761⟩,⟨(R u53 Z2724 53),(R Z7253 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3758⟩,⟨⟨(R u68 Z1002 68),(R Z5050 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,(R Z5860 u124 124),Z1965,Z1965⟩,⟨Z2895,(R (R Z7483 u16 16) u111 111),Z2895,Z2895⟩,(R Z4085 u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4714,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1270 121),(R Z5402 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),(R Z6529 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3197⟩,⟨⟨(R u65 Z418 65),(R Z4853 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,(R Z5660 u124 124),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6886 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3498⟩,⟨⟨Z722,(R Z4975 u79 79),Z722,Z722⟩,⟨Z1817,(R (R Z5769 u106 106) u112 112),Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R (R Z7401 u16 16) u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3808⟩,⟨⟨(R u117 Z1056 117),(R Z5112 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2001,Z6002,Z2001,Z2001⟩,⟨(R u57 Z2918 57),(R Z7648 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4747 u78 78) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1327,Z5528,Z1327,Z1327⟩,⟨Z2268,Z6630,Z2268,Z2268⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4874 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5688 u112 112),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2611,(R Z7053 u16 16),Z2611,Z2611⟩,Z3577⟩,⟨⟨(R u65 Z840 65),(R Z5008 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R (R Z5786 u106 106) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2782 117),(R (R Z7433 u16 16) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3859⟩,⟨⟨Z1104,Z5159,Z1104,Z1104⟩,⟨Z2035,Z6206,Z2035,Z2035⟩,⟨(R u121 Z2944 121),Z7708,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4542 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1165 87),(R Z5191 u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u121 Z2125 121),(R (R Z6346 u16 16) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7761 u30 30),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4793 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u27 Z1366 27),Z5554,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2363,(R Z6749 u16 16),Z2363,Z2363⟩,Z3339⟩,⟨⟨(R u68 Z581 68),(R Z4903 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1692 65),(R (R Z5710 u106 106) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,Z7183,Z2693,Z2693⟩,Z3682⟩,⟨⟨(R Z940 u23 23),(R (R Z5038 u79 79) u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1946,(R Z5842 u112 112),Z1946,Z1946⟩,⟨(R u117 Z2844 117),(R (R Z7460 u16 16) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4664 u112 112) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1202 32),Z5372,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2196,Z6450,Z2196,Z2196⟩,⟨(R Z3078 u64 64),(R Z7834 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4825 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,(R Z5578 u124 124),Z1447,Z1447⟩,⟨Z2420,(R Z6829 u30 30),Z2420,Z2420⟩,Z3424⟩,⟨⟨Z659,(R (R Z4945 u79 79) u112 112),Z659,Z659⟩,⟨Z1765,(R Z5747 u124 124),Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z7286 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3762⟩,⟨⟨(R u68 Z1010 68),(R (R Z5054 u79 79) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,Z5864,Z1971,Z1971⟩,⟨Z2901,(R Z7512 u30 30),Z2901,Z2901⟩,(R (R Z4112 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4724 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1282 u91 91),(R Z5412 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2241 u111 111),(R Z6538 u30 30),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3201⟩,⟨⟨(R u65 Z427 65),(R Z4857 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u125 125),(R (R Z5665 u106 106) u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6936 u16 16) u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3530⟩,⟨⟨(R Z726 u16 16),(R Z4991 u79 79),(R Z726 u16 16),(R Z726 u16 16)⟩,⟨(R u4 Z1831 4),(R (R Z5773 u106 106) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),(R Z7414 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3828⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R Z5131 u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2009,Z6074,Z2009,Z2009⟩,⟨(R u57 Z2927 57),Z7674,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4752 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1332,(R Z5532 u106 106),Z1332,Z1332⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6662 u111 111),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z515,(R (R (R Z4886 u78 78) u112 112) u124 124),Z515,Z515⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5692 u112 112),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2639,(R Z7078 u16 16),Z2639,Z2639⟩,Z3594⟩,⟨⟨Z864,(R (R Z5012 u79 79) u106 106),Z864,Z864⟩,⟨(R u117 Z1900 117),(R Z5797 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2786 117),(R Z7439 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3863⟩,⟨⟨Z1113,(R Z5172 u112 112),Z1113,Z1113⟩,⟨Z2052,(R Z6234 u16 16),Z2052,Z2052⟩,⟨(R u57 Z2948 57),(R Z7720 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4562 u106 106) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1174 87),(R Z5337 u124 124),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2140,(R Z6362 u30 30),Z2140,Z2140⟩,⟨(R u57 Z3013 57),Z7782,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u87 Z310 87),(R Z4797 u78 78),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u27 Z1398 27),(R Z5566 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,(R Z6782 u16 16),Z2367,Z2367⟩,Z3353⟩,⟨⟨(R u68 Z589 68),(R (R Z4911 u79 79) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1706,Z5719,Z1706,Z1706⟩,⟨(R Z2714 u124 124),(R Z7193 u16 16),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3708⟩,⟨⟨Z970,(R Z5042 u79 79),Z970,Z970⟩,⟨Z1951,(R (R Z5847 u112 112) u124 124),Z1951,Z1951⟩,⟨(R u117 (R u87 Z2848 87) 117),(R (R Z7473 u16 16) u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4671 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1221,(R (R Z5379 u106 106) u124 124),Z1221,Z1221⟩,⟨Z2212,(R Z6494 u30 30),Z2212,Z2212⟩,⟨Z3158,(R Z7842 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4842 u78 78) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1472 u30 30),Z5582,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2459,(R Z6839 u30 30),Z2459,Z2459⟩,Z3455⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4951 u79 79),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1799,(R Z5751 u124 124),Z1799,Z1799⟩,⟨(R u117 Z2737 117),(R Z7298 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3778⟩,⟨⟨(R u68 Z1016 68),(R Z5081 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,Z5868,Z1975,Z1975⟩,⟨Z2905,Z7541,Z2905,Z2905⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4737 u78 78) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1310 u30 30),(R Z5416 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2248,(R Z6562 u30 30),Z2248,Z2248⟩,(R Z3206 u125 125)⟩,⟨⟨Z436,(R (R Z4862 u78 78) u106 106),Z436,Z436⟩,⟨Z1535,(R (R Z5669 u106 106) u124 124),Z1535,Z1535⟩,⟨Z2582,(R (R Z6943 u16 16) u111 111),Z2582,Z2582⟩,Z3550⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4998 u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1848 68),(R Z5777 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z7423 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3832⟩,⟨⟨Z1076,Z5142,Z1076,Z1076⟩,⟨(R Z2025 u111 111),Z6126,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2932 121),(R Z7689 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4759 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1337,(R Z5539 u124 124),Z1337,Z1337⟩,⟨(R u109 Z2330 109),(R Z6671 u64 64),(R u109 Z2330 109),(R u109 Z2330 109)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4891 u78 78) u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1569,Z5697,Z1569,Z1569⟩,⟨Z2658,Z7107,Z2658,Z2658⟩,Z3615⟩,⟨⟨Z888,(R (R Z5017 u79 79) u106 106),Z888,Z888⟩,⟨(R u117 Z1909 117),(R Z5801 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,(R (R Z7443 u16 16) u64 64),Z2806,Z2806⟩,Z3873⟩,⟨⟨Z1120,(R Z5176 u112 112),Z1120,Z1120⟩,⟨Z2066,(R Z6302 u16 16),Z2066,Z2066⟩,⟨(R u57 Z2952 57),(R Z7726 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4578 u106 106) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1178 87),Z5354,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2151,Z6386,Z2151,Z2151⟩,⟨(R u121 Z3037 121),(R (R Z7795 u64 64) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z334,(R (R Z4816 u78 78) u106 106),Z334,Z334⟩,⟨(R u32 Z1407 32),(R Z5570 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2406,(R Z6787 u16 16),Z2406,Z2406⟩,Z3375⟩,⟨⟨Z600,(R Z4917 u79 79),Z600,Z600⟩,⟨Z1729,Z5724,Z1729,Z1729⟩,⟨(R Z2718 u124 124),(R (R Z7201 u16 16) u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3716⟩,⟨⟨(R u4 Z987 4),(R Z5046 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,(R (R Z5851 u112 112) u124 124),Z1959,Z1959⟩,⟨(R Z2881 u64 64),(R (R Z7478 u16 16) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4038 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4688,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5397 u112 112),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2225,Z6517,Z2225,Z2225⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7847 u64 64) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z387,(R Z4848 u78 78),Z387,Z387⟩,⟨Z1478,Z5586,Z1478,Z1478⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6862 u64 64),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3465⟩,⟨⟨Z717,(R Z4970 u79 79),Z717,Z717⟩,⟨Z1813,(R (R Z5758 u106 106) u124 124),Z1813,Z1813⟩,⟨(R u117 Z2742 117),(R (R Z7304 u16 16) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3787⟩,⟨⟨(R u53 Z1041 53),Z5104,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1984,(R Z5872 u124 124),Z1984,Z1984⟩,⟨Z2909,Z7601,Z2909,Z2909⟩,Z4154⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4742 u78 78) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1316,Z5523,Z1316,Z1316⟩,⟨Z2256,Z6610,Z2256,Z2256⟩,Z3211⟩,⟨⟨Z462,(R (R Z4866 u78 78) u106 106),Z462,Z462⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5677 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2602,(R Z7026 u64 64),Z2602,Z2602⟩,Z3568⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5002 u79 79) u106 106),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u68 Z1857 68),(R Z5782 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z7429 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3840⟩,⟨⟨Z1088,(R Z5153 u106 106),Z1088,Z1088⟩,⟨(R Z2029 u111 111),(R Z6166 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2937 121),Z7701,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4304 u124 124)⟩⟩,⟨⟨⟨Z248,(R Z4766 u78 78),Z248,Z248⟩,⟨(R u27 Z1343 27),(R (R Z5544 u106 106) u112 112),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6682,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u4 Z554 4),(R (R Z4895 u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1611 32),Z5701,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2666,Z7124,Z2666,Z2666⟩,Z3620⟩,⟨⟨Z901,(R (R Z5022 u79 79) u112 112),Z901,Z901⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5811 u124 124),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2817 53),(R (R Z7449 u16 16) u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3877⟩,⟨⟨Z1127,(R Z5180 u124 124),Z1127,Z1127⟩,⟨(R Z2078 u112 112),(R Z6314 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2956 57),(R Z7736 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4501 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4525 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1161 87),(R Z5187 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u57 Z2086 57),(R Z6334 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3000 57),(R Z7755 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4789 u78 78) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u27 Z1363 27),(R Z5549 u106 106),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2360,(R Z6716 u16 16),Z2360,Z2360⟩,Z3331⟩,⟨⟨(R u68 Z574 68),(R Z4900 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5706 u124 124),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2677,Z7165,Z2677,Z2677⟩,Z3674⟩,⟨⟨Z915,(R Z5027 u79 79),Z915,Z915⟩,⟨Z1939,Z5816,Z1939,Z1939⟩,⟨(R u117 Z2835 117),(R Z7456 u16 16),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4610 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1196 32),(R Z5366 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨(R Z3074 u64 64),(R Z7822 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4822 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5575,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2411,Z6795,Z2411,Z2411⟩,Z3415⟩,⟨⟨(R u109 Z645 109),(R Z4940 u79 79),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1762 u106 106),(R Z5737 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2725 53),Z7261,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3759⟩,⟨⟨(R u68 Z1004 68),(R (R Z5051 u79 79) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,(R Z5861 u124 124),Z1966,Z1966⟩,⟨Z2896,(R (R Z7485 u16 16) u64 64),Z2896,Z2896⟩,(R Z4106 u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4718,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1271 121),(R Z5405 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),(R Z6530 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3198⟩,⟨⟨(R u65 Z421 65),(R Z4854 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u125 125),Z5661,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6902 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩,⟨⟨Z723,(R (R Z4976 u79 79) u124 124),Z723,Z723⟩,⟨Z1818,(R (R Z5770 u106 106) u112 112),Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z7406 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3823⟩,⟨⟨(R u117 Z1058 117),Z5113,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2003,Z6022,Z2003,Z2003⟩,⟨(R u57 Z2920 57),Z7662,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4748 u78 78) u79 79) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1329,(R Z5529 u124 124),Z1329,Z1329⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6634,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3237⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4883 u78 78) u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u32 Z1556 32),(R Z5689 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2623,(R Z7071 u16 16),Z2623,Z2623⟩,Z3589⟩,⟨⟨(R u65 Z843 65),(R (R Z5009 u79 79) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),(R (R Z5787 u106 106) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2783 117),(R (R Z7434 u16 16) u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3860⟩,⟨⟨Z1107,Z5160,Z1107,Z1107⟩,⟨Z2038,Z6214,Z2038,Z2038⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7711 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,(R Z4394 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4544 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1166 87),Z5192,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6350,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3010 57),(R (R Z7762 u30 30) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z281,(R Z4794 u78 78),Z281,Z281⟩,⟨(R u27 Z1367 27),Z5555,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2364,Z6759,Z2364,Z2364⟩,Z3341⟩,⟨⟨(R u68 Z583 68),(R Z4907 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1694 65),(R (R Z5714 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,(R Z7189 u16 16),Z2698,Z2698⟩,Z3684⟩,⟨⟨(R u87 Z950 87),(R (R (R Z5039 u79 79) u112 112) u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1948,(R Z5843 u112 112),Z1948,Z1948⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7462 u16 16),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4666 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1205 u23 23),(R Z5373 u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2198,Z6486,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7836 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4838 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1469 u30 30),Z5579,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2421,Z6831,Z2421,Z2421⟩,Z3428⟩,⟨⟨Z661,(R Z4948 u79 79),Z661,Z661⟩,⟨Z1782,Z5748,Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3763⟩,⟨⟨(R u68 Z1012 68),(R (R Z5055 u79 79) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,Z5865,Z1972,Z1972⟩,⟨Z2902,Z7514,Z2902,Z2902⟩,(R Z4116 u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4726 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1288,Z5413,Z1288,Z1288⟩,⟨Z2242,(R Z6546 u30 30),Z2242,Z2242⟩,Z3203⟩,⟨⟨(R u65 Z428 65),(R Z4858 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),(R Z5666 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2560,(R Z6937 u16 16),Z2560,Z2560⟩,Z3531⟩,⟨⟨(R Z728 u16 16),(R (R Z4992 u79 79) u106 106),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u4 Z1834 4),(R Z5774 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7418 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3829⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z5132,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2010,Z6094,Z2010,Z2010⟩,⟨(R u57 Z2928 57),(R Z7675 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4754 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1333,(R Z5535 u112 112),Z1333,Z1333⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6666,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,(R Z3259 u125 125)⟩,⟨⟨Z523,(R (R Z4887 u78 78) u112 112),Z523,Z523⟩,⟨(R u32 Z1563 32),Z5693,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2645,(R (R Z7079 u16 16) u111 111),Z2645,Z2645⟩,Z3595⟩,⟨⟨Z882,(R (R (R Z5014 u79 79) u106 106) u112 112),Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z5798 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),(R Z7440 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3864⟩,⟨⟨Z1116,(R Z5173 u112 112),Z1116,Z1116⟩,⟨Z2056,Z6250,Z2056,Z2056⟩,⟨(R u57 Z2949 57),(R Z7722 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4410 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4564 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1175 87),Z5339,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2145,Z6370,Z2145,Z2145⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7787,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4798 u78 78),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z5567 u112 112),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2368,(R (R Z6783 u16 16) u30 30),Z2368,Z2368⟩,Z3355⟩,⟨⟨(R u68 Z590 68),(R Z4912 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1712,Z5720,Z1712,Z1712⟩,⟨Z2715,(R Z7197 u16 16),Z2715,Z2715⟩,Z3710⟩,⟨⟨(R u4 Z973 4),(R Z5043 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1952,(R Z5848 u112 112),Z1952,Z1952⟩,⟨Z2859,(R Z7474 u16 16),Z2859,Z2859⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4678,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1224,(R Z5381 u106 106),Z1224,Z1224⟩,⟨Z2217,Z6498,Z2217,Z2217⟩,⟨(R Z3179 u64 64),(R Z7843 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4845 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1474,Z5583,Z1474,Z1474⟩,⟨Z2465,(R Z6843 u30 30),Z2465,Z2465⟩,Z3456⟩,⟨⟨(R Z677 u30 30),(R Z4967 u79 79),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1802,Z5752,Z1802,Z1802⟩,⟨(R u117 Z2738 117),(R Z7301 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3780⟩,⟨⟨Z1023,Z5082,Z1023,Z1023⟩,⟨Z1976,(R Z5869 u124 124),Z1976,Z1976⟩,⟨Z2906,(R Z7560 u64 64),Z2906,Z2906⟩,Z4142⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4739 u78 78) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1311 u30 30),Z5417,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2253,(R (R Z6566 u30 30) u64 64),Z2253,Z2253⟩,(R Z3207 u125 125)⟩,⟨⟨Z440,(R (R Z4863 u78 78) u106 106),Z440,Z440⟩,⟨Z1544,(R Z5670 u106 106),Z1544,Z1544⟩,⟨Z2585,(R (R Z6945 u16 16) u64 64),Z2585,Z2585⟩,Z3563⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4999 u79 79) u124 124),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u68 Z1851 68),(R Z5778 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),(R (R Z7424 u16 16) u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3833⟩,⟨⟨Z1077,(R Z5148 u106 106),Z1077,Z1077⟩,⟨Z2026,Z6138,Z2026,Z2026⟩,⟨(R u121 Z2933 121),(R Z7692 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4290⟩⟩,⟨⟨⟨Z225,(R (R Z4761 u78 78) u112 112),Z225,Z225⟩,⟨Z1338,Z5540,Z1338,Z1338⟩,⟨(R u109 Z2339 109),Z6674,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3292⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4892 u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u27 Z1572 27),Z5698,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2660,(R Z7118 u30 30),Z2660,Z2660⟩,Z3616⟩,⟨⟨Z895,(R (R (R Z5018 u79 79) u106 106) u124 124),Z895,Z895⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5804 u124 124),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2807 53),(R (R Z7444 u16 16) u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3874⟩,⟨⟨Z1124,(R Z5177 u112 112),Z1124,Z1124⟩,⟨Z2068,(R Z6305 u16 16),Z2068,Z2068⟩,⟨(R u57 Z2953 57),(R Z7729 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4580 u106 106) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1179 87),(R Z5356 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2154,Z6394,Z2154,Z2154⟩,⟨(R u121 Z3039 121),(R Z7807 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4817 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1412 32),(R Z5571 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2407,(R Z6788 u16 16),Z2407,Z2407⟩,Z3376⟩,⟨⟨Z601,(R (R Z4918 u79 79) u124 124),Z601,Z601⟩,⟨Z1744,(R Z5732 u112 112),Z1744,Z1744⟩,⟨(R u53 Z2721 53),Z7223,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩,⟨⟨(R u4 Z989 4),(R Z5047 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,(R Z5852 u112 112),Z1961,Z1961⟩,⟨Z2882,(R Z7479 u16 16),Z2882,Z2882⟩,(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4691,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1242 57),(R Z5399 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z6518,Z2230,Z2230⟩,⟨(R Z3183 u30 30),(R Z7848 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4849 u78 78) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1479,(R Z5653 u106 106),Z1479,Z1479⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3489⟩,⟨⟨Z718,(R (R Z4972 u79 79) u112 112),Z718,Z718⟩,⟨Z1814,(R Z5759 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R (R Z7306 u16 16) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩,⟨⟨(R u53 Z1043 53),Z5106,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1986,(R Z5970 u16 16),Z1986,Z1986⟩,⟨Z2910,(R Z7602 u111 111),Z2910,Z2910⟩,Z4155⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4744 u78 78) u79 79) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1319,(R Z5525 u112 112),Z1319,Z1319⟩,⟨Z2258,Z6614,Z2258,Z2258⟩,(R Z3232 u64 64)⟩,⟨⟨Z469,(R (R Z4867 u78 78) u106 106),Z469,Z469⟩,⟨(R (R Z1550 u78 78) u96 96),Z5678,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2607,(R (R Z7035 u64 64) u111 111),Z2607,Z2607⟩,Z3570⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5003 u79 79),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1859 68),(R (R Z5783 u106 106) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),(R Z7430 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3841⟩,⟨⟨(R Z1098 u30 30),(R (R Z5154 u106 106) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R Z6174 u16 16),Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R Z7702 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4306⟩⟩,⟨⟨⟨Z249,(R Z4767 u78 78),Z249,Z249⟩,⟨(R u27 Z1346 27),(R Z5545 u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6686 u64 64),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u4 Z555 4),(R Z4896 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5702 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2667,Z7126,Z2667,Z2667⟩,Z3642⟩,⟨⟨Z908,(R Z5023 u79 79),Z908,Z908⟩,⟨Z1924,Z5812,Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R (R (R Z7450 u16 16) u30 30) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3878⟩,⟨⟨(R u87 Z1156 87),Z5181,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2080 u112 112),(R Z6318 u16 16),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2977 121),(R Z7737 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4502 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4527 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1163 87),Z5189,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z6338 u16 16) u111 111),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3001 57),(R (R Z7758 u30 30) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4790 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u27 Z1364 27),(R Z5550 u106 106),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2361,(R Z6733 u16 16),Z2361,Z2361⟩,Z3333⟩,⟨⟨(R u68 Z577 68),(R (R Z4901 u78 78) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),Z5707,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2681,(R Z7169 u64 64),Z2681,Z2681⟩,Z3675⟩,⟨⟨Z916,(R Z5028 u79 79),Z916,Z916⟩,⟨Z1942,(R (R Z5840 u112 112) u124 124),Z1942,Z1942⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7457 u16 16),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4612 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1197 32),Z5369,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2193,Z6442,Z2193,Z2193⟩,⟨(R Z3075 u64 64),(R (R Z7831 u64 64) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4823 u78 78) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5576,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2418,(R Z6819 u30 30),Z2418,Z2418⟩,Z3417⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4941 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1763 u106 106),Z5741,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2726 53),(R Z7262 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3760⟩,⟨⟨(R u68 Z1006 68),(R Z5052 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,Z5862,Z1968,Z1968⟩,⟨Z2897,(R (R (R Z7487 u16 16) u64 64) u111 111),Z2897,Z2897⟩,(R Z4108 u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4720,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1279 121),Z5408,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R Z6531 u64 64),Z2239,Z2239⟩,Z3199⟩,⟨⟨(R u65 Z422 65),(R Z4855 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u125 125),Z5662,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6917 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3521⟩,⟨⟨Z724,(R Z4977 u79 79),Z724,Z724⟩,⟨(R u4 Z1822 4),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7410 u16 16) u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3826⟩,⟨⟨(R u117 Z1059 117),Z5114,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2004,(R Z6042 u16 16),Z2004,Z2004⟩,⟨(R u57 Z2921 57),(R Z7672 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4749 u78 78) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1330,Z5530,Z1330,Z1330⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6642 u111 111),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3244⟩,⟨⟨Z493,(R (R Z4884 u78 78) u112 112),Z493,Z493⟩,⟨(R u32 Z1557 32),(R (R Z5690 u112 112) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2634,(R (R Z7072 u16 16) u30 30),Z2634,Z2634⟩,Z3591⟩,⟨⟨(R u65 Z849 65),(R Z5010 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z5788 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2784 117),(R Z7435 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3861⟩,⟨⟨Z1108,(R Z5162 u124 124),Z1108,Z1108⟩,⟨Z2039,(R Z6222 u111 111),Z2039,Z2039⟩,⟨Z2946,Z7718,Z2946,Z2946⟩,(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4554 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1169 87),Z5328,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6354,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3011 57),(R (R Z7765 u30 30) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z302 u23 23),(R Z4795 u78 78),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1394,(R Z5556 u124 124),Z1394,Z1394⟩,⟨Z2365,(R Z6764 u16 16),Z2365,Z2365⟩,Z3351⟩,⟨⟨(R u68 Z586 68),(R Z4909 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),(R Z5716 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2704,(R Z7191 u16 16),Z2704,Z2704⟩,Z3691⟩,⟨⟨(R u87 Z956 87),(R (R Z5040 u79 79) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1949,(R (R Z5844 u112 112) u124 124),Z1949,Z1949⟩,⟨(R u117 Z2846 117),(R Z7464 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4668 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1211 87),(R (R Z5375 u106 106) u112 112),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2207,(R Z6490 u64 64),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7839 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4839 u78 78) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1470 u30 30),Z5580,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2455,Z6835,Z2455,Z2455⟩,Z3451⟩,⟨⟨Z670,(R (R Z4949 u79 79) u124 124),Z670,Z670⟩,⟨Z1787,Z5749,Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R Z7296 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3775⟩,⟨⟨(R u68 Z1013 68),(R Z5056 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R Z5866 u124 124),Z1973,Z1973⟩,⟨Z2903,Z7518,Z2903,Z2903⟩,(R Z4118 u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4733 u78 78) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1296,Z5414,Z1296,Z1296⟩,⟨Z2243,(R Z6549 u30 30),Z2243,Z2243⟩,Z3204⟩,⟨⟨(R u65 Z430 65),(R (R Z4859 u78 78) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1531,(R Z5667 u106 106),Z1531,Z1531⟩,⟨Z2576,(R Z6941 u16 16),Z2576,Z2576⟩,Z3546⟩,⟨⟨(R Z729 u16 16),(R Z4993 u79 79),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u4 Z1837 4),(R Z5775 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R Z7419 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3830⟩,⟨⟨(R u117 Z1067 117),(R Z5135 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2013,(R Z6110 u16 16),Z2013,Z2013⟩,⟨(R u57 Z2929 57),(R Z7681 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4757 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1335,Z5537,Z1335,Z1335⟩,⟨(R u109 Z2326 109),(R Z6669 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4888 u78 78) u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u27 Z1565 27),Z5694,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2648,(R (R Z7081 u16 16) u64 64),Z2648,Z2648⟩,Z3596⟩,⟨⟨Z885,(R (R Z5015 u79 79) u106 106),Z885,Z885⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5799 u112 112) u124 124),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2788 117),(R (R Z7441 u16 16) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3866⟩,⟨⟨Z1117,(R Z5174 u112 112),Z1117,Z1117⟩,⟨Z2059,(R Z6294 u16 16),Z2059,Z2059⟩,⟨(R u57 Z2950 57),Z7723,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4412 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4566 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1176 87),Z5352,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2147,Z6374,Z2147,Z2147⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7788 u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u87 Z323 87),(R Z4814 u78 78),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z5568 u112 112),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u109 Z2382 109),(R Z6784 u16 16),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3357⟩,⟨⟨(R u68 Z592 68),(R (R Z4914 u79 79) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1717,Z5721,Z1717,Z1717⟩,⟨(R Z2716 u124 124),(R Z7198 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3712⟩,⟨⟨(R u4 Z980 4),(R (R Z5044 u79 79) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,(R Z5849 u112 112),Z1954,Z1954⟩,⟨Z2878,(R Z7475 u16 16),Z2878,Z2878⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4682 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1234 u96 96),(R Z5383 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2219,Z6513,Z2219,Z2219⟩,⟨(R (R Z3180 u30 30) u64 64),Z7844,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4846 u78 78) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1475,(R Z5584 u124 124),Z1475,Z1475⟩,⟨(R Z2475 u64 64),Z6858,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3460⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4968 u79 79),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1805,(R (R Z5754 u106 106) u112 112),Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R Z7302 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3782⟩,⟨⟨(R u53 Z1030 53),(R Z5085 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1977,(R Z5870 u124 124),Z1977,Z1977⟩,⟨Z2907,(R Z7563 u64 64),Z2907,Z2907⟩,Z4146⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4740 u78 78) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1313 u30 30),Z5521,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2254,Z6594,Z2254,Z2254⟩,(R Z3208 u125 125)⟩,⟨⟨Z459,(R (R Z4864 u78 78) u106 106),Z459,Z459⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5671 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2600,(R Z6981 u64 64),Z2600,Z2600⟩,Z3564⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R Z5000 u79 79),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u68 Z1853 68),(R Z5779 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),(R Z7425 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3835⟩,⟨⟨Z1079,(R (R Z5150 u106 106) u112 112),Z1079,Z1079⟩,⟨(R Z2027 u111 111),Z6150,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2934 121),(R Z7693 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4298⟩⟩,⟨⟨⟨Z228,(R Z4762 u78 78),Z228,Z228⟩,⟨Z1339,Z5541,Z1339,Z1339⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6677 u111 111),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z546,(R Z4893 u78 78),Z546,Z546⟩,⟨(R u87 Z1594 87),(R Z5699 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2661,Z7120,Z2661,Z2661⟩,Z3617⟩,⟨⟨Z897,(R (R Z5019 u79 79) u106 106),Z897,Z897⟩,⟨(R u117 Z1913 117),Z5805,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),(R (R Z7447 u16 16) u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3875⟩,⟨⟨Z1125,Z5178,Z1125,Z1125⟩,⟨Z2072,(R Z6306 u16 16),Z2072,Z2072⟩,⟨(R u57 Z2954 57),(R (R Z7731 u64 64) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4582 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1180 87),Z5359,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2157,(R Z6398 u64 64),Z2157,Z2157⟩,⟨Z3061,Z7810,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4819 u78 78) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5572,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2408,(R Z6789 u16 16),Z2408,Z2408⟩,Z3384⟩,⟨⟨Z602,(R Z4919 u79 79),Z602,Z602⟩,⟨Z1750,(R Z5734 u112 112),Z1750,Z1750⟩,⟨(R u53 Z2722 53),Z7244,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3729⟩,⟨⟨(R u4 Z990 4),(R (R Z5048 u79 79) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,Z5856,Z1963,Z1963⟩,⟨(R Z2883 u64 64),(R (R Z7480 u16 16) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4066 u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4710 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5400 u112 112) u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2235,Z6519,Z2235,Z2235⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7852 u64 64) u111 111),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4850 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,(R Z5656 u112 112),Z1481,Z1481⟩,⟨(R (R Z2480 u16 16) u64 64),Z6874,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3491⟩,⟨⟨Z720,(R Z4973 u79 79),Z720,Z720⟩,⟨Z1815,(R Z5760 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R Z7385 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3799⟩,⟨⟨(R Z1044 u23 23),(R Z5108 u112 112),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1995,Z5986,Z1995,Z1995⟩,⟨Z2911,(R Z7633 u30 30),Z2911,Z2911⟩,Z4166⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4745 u78 78) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1325,Z5526,Z1325,Z1325⟩,⟨Z2259,Z6622,Z2259,Z2259⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z487 u78 78),(R (R Z4869 u78 78) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5679,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2608,(R Z7038 u16 16),Z2608,Z2608⟩,Z3574⟩,⟨⟨(R u1 Z814 1),(R (R Z5005 u79 79) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z5784 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2780 117),(R (R Z7431 u16 16) u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3854⟩,⟨⟨(R Z1100 u30 30),(R Z5156 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2032,Z6190,Z2032,Z2032⟩,⟨(R u121 Z2942 121),(R Z7704 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4310⟩⟩,⟨⟨⟨Z250,(R Z4785 u78 78),Z250,Z250⟩,⟨(R u27 Z1347 27),(R Z5546 u106 106),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z6702 u111 111),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u4 Z560 4),(R Z4897 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5703,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2668,(R Z7127 u64 64),Z2668,Z2668⟩,Z3645⟩,⟨⟨Z911,(R Z5024 u79 79),Z911,Z911⟩,⟨Z1933,Z5813,Z1933,Z1933⟩,⟨(R u53 Z2820 53),(R (R Z7451 u16 16) u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3879⟩,⟨⟨(R u87 Z1157 87),Z5182,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2081 u112 112),(R Z6322 u16 16),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2979 121),(R Z7744 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4503 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4538,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1164 87),(R Z5190 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u121 Z2123 121),(R Z6342 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R (R Z7760 u30 30) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4792 u78 78) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u27 Z1365 27),(R Z5552 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2362,Z6737,Z2362,Z2362⟩,Z3337⟩,⟨⟨(R u68 Z580 68),(R (R Z4902 u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),(R Z5708 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2692,(R Z7173 u16 16),Z2692,Z2692⟩,Z3677⟩,⟨⟨Z917,(R (R Z5036 u79 79) u112 112),Z917,Z917⟩,⟨Z1945,(R Z5841 u112 112),Z1945,Z1945⟩,⟨(R u117 Z2843 117),(R (R Z7458 u16 16) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4662 u112 112) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1200 32),(R Z5370 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2194,(R Z6446 u64 64),Z2194,Z2194⟩,⟨(R Z3077 u64 64),Z7833,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4824 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5577,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2419,Z6821,Z2419,Z2419⟩,Z3422⟩,⟨⟨Z657,(R Z4943 u79 79),Z657,Z657⟩,⟨(R Z1764 u106 106),Z5746,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2728 53),(R Z7284 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3761⟩,⟨⟨(R u68 Z1008 68),(R Z5053 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,(R Z5863 u124 124),Z1970,Z1970⟩,⟨Z2899,(R (R Z7488 u16 16) u64 64),Z2899,Z2899⟩,(R (R Z4110 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4722 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1280 121),(R Z5409 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),(R Z6534 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3200⟩,⟨⟨(R u65 Z424 65),(R (R Z4856 u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u125 125),(R Z5663 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6935 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3527⟩,⟨⟨Z725,(R Z4978 u79 79),Z725,Z725⟩,⟨(R u4 Z1825 4),(R (R Z5772 u106 106) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,(R Z7412 u16 16),Z2753,Z2753⟩,Z3827⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R Z5128 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2007,Z6058,Z2007,Z2007⟩,⟨(R u57 Z2922 57),Z7673,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4750 u78 78) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1331,Z5531,Z1331,Z1331⟩,⟨(R (R Z2292 u106 106) u124 124),Z6646,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3246⟩,⟨⟨(R u27 Z512 27),(R (R Z4885 u78 78) u112 112),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u32 (R u27 Z1559 27) 32),(R Z5691 u112 112),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨Z2637,(R Z7073 u16 16),Z2637,Z2637⟩,Z3593⟩,⟨⟨Z859,(R Z5011 u79 79),Z859,Z859⟩,⟨(R u53 Z1874 53),(R Z5796 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),(R Z7438 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3862⟩,⟨⟨Z1110,Z5164,Z1110,Z1110⟩,⟨Z2044,(R Z6230 u64 64),Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z7719,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4556 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1172 87),(R Z5333 u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2138,Z6358,Z2138,Z2138⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7779 u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z303,(R (R Z4796 u78 78) u124 124),Z303,Z303⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5557,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2366,(R Z6781 u16 16),Z2366,Z2366⟩,Z3352⟩,⟨⟨(R u68 Z587 68),(R Z4910 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1703 65),(R Z5718 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2713 u124 124),(R (R Z7192 u16 16) u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3707⟩,⟨⟨(R Z967 u91 91),(R (R Z5041 u79 79) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1950,(R Z5846 u112 112),Z1950,Z1950⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7467 u16 16) u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4669 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1212 87),(R Z5378 u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2210,(R Z6493 u30 30),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7841 u64 64) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4840 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1471 u30 30),(R Z5581 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2456,(R Z6838 u64 64),Z2456,Z2456⟩,Z3452⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4950 u79 79),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1796,(R Z5750 u124 124),Z1796,Z1796⟩,⟨(R u53 Z2736 53),(R (R Z7297 u16 16) u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3776⟩,⟨⟨(R u68 Z1015 68),Z5074,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,(R Z5867 u124 124),Z1974,Z1974⟩,⟨Z2904,(R Z7521 u64 64),Z2904,Z2904⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4735 u78 78) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1302,(R Z5415 u124 124),Z1302,Z1302⟩,⟨Z2245,(R Z6550 u30 30),Z2245,Z2245⟩,(R Z3205 u125 125)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1533,(R Z5668 u106 106),Z1533,Z1533⟩,⟨Z2581,(R Z6942 u16 16),Z2581,Z2581⟩,Z3547⟩,⟨⟨(R Z730 u16 16),(R (R Z4995 u79 79) u112 112),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R u4 Z1838 4),(R (R Z5776 u106 106) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R (R Z7422 u16 16) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3831⟩,⟨⟨(R u117 Z1069 117),(R Z5141 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2024 u111 111),Z6114,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2930 121),(R Z7688 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4758 u78 78) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1336,Z5538,Z1336,Z1336⟩,⟨(R u109 Z2328 109),(R Z6670 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R Z543 u91 91),(R Z4889 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1566 27),(R Z5695 u124 124),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2649,Z7084,Z2649,Z2649⟩,Z3614⟩,⟨⟨Z887,(R (R Z5016 u79 79) u106 106),Z887,Z887⟩,⟨(R u117 Z1907 117),(R Z5800 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),(R Z7442 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3868⟩,⟨⟨Z1119,(R (R Z5175 u112 112) u124 124),Z1119,Z1119⟩,⟨Z2062,(R Z6298 u16 16),Z2062,Z2062⟩,⟨(R u57 Z2951 57),(R Z7724 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4574 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1177 87),(R Z5353 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2149,Z6382,Z2149,Z2149⟩,⟨(R u121 Z3036 121),(R Z7790 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4815 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R (R Z5569 u112 112) u124 124),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6785 u16 16),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3373⟩,⟨⟨Z599,(R Z4915 u79 79),Z599,Z599⟩,⟨Z1723,(R Z5722 u124 124),Z1723,Z1723⟩,⟨(R Z2717 u124 124),(R (R Z7199 u16 16) u111 111),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3713⟩,⟨⟨(R u4 Z986 4),(R Z5045 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1957,(R (R Z5850 u112 112) u124 124),Z1957,Z1957⟩,⟨(R Z2880 u64 64),(R (R Z7476 u16 16) u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4686,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1235,(R Z5387 u124 124),Z1235,Z1235⟩,⟨Z2223,Z6515,Z2223,Z2223⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7845 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4847 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1476,(R Z5585 u124 124),Z1476,Z1476⟩,⟨(R Z2476 u16 16),Z6859,(R Z2476 u16 16),(R Z2476 u16 16)⟩,Z3462⟩,⟨⟨Z716,(R (R Z4969 u79 79) u106 106),Z716,Z716⟩,⟨Z1808,(R Z5757 u106 106),Z1808,Z1808⟩,⟨(R u117 Z2741 117),(R Z7303 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3784⟩,⟨⟨(R u53 Z1032 53),Z5103,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,Z5871,Z1982,Z1982⟩,⟨Z2908,Z7584,Z2908,Z2908⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4741 u78 78) u79 79) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1315,(R Z5522 u106 106),Z1315,Z1315⟩,⟨Z2255,Z6602,Z2255,Z2255⟩,(R Z3209 u125 125)⟩,⟨⟨Z461,(R (R (R Z4865 u78 78) u106 106) u124 124),Z461,Z461⟩,⟨(R Z1548 u96 96),(R Z5673 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2601,(R Z7021 u64 64),Z2601,Z2601⟩,Z3566⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R Z5001 u79 79),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u68 Z1854 68),(R Z5781 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z7428 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3837⟩,⟨⟨Z1082,(R Z5151 u106 106),Z1082,Z1082⟩,⟨(R Z2028 u111 111),Z6162,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2936 121),(R (R Z7696 u30 30) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨Z243,(R (R Z4765 u78 78) u124 124),Z243,Z243⟩,⟨Z1340,(R Z5542 u106 106),Z1340,Z1340⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z6678 u111 111),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u4 Z548 4),(R Z4894 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5700,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2665,Z7123,Z2665,Z2665⟩,Z3619⟩,⟨⟨Z899,(R (R Z5020 u79 79) u106 106),Z899,Z899⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5810,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2809 53),(R (R Z7448 u16 16) u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3876⟩,⟨⟨Z1126,Z5179,Z1126,Z1126⟩,⟨(R Z2077 u112 112),(R (R Z6310 u16 16) u30 30),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2955 57),(R Z7732 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4586 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1181 87),(R Z5360 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2159,Z6406,Z2159,Z2159⟩,⟨Z3072,(R Z7811 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z346 4),(R Z4820 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5573,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2409,(R (R Z6790 u16 16) u111 111),Z2409,Z2409⟩,Z3385⟩,⟨⟨Z605,(R Z4920 u79 79),Z605,Z605⟩,⟨(R Z1760 u106 106),(R (R Z5735 u112 112) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2723 53),(R Z7245 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3756⟩,⟨⟨(R u68 Z999 68),(R Z5049 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1964,Z5859,Z1964,Z1964⟩,⟨Z2893,(R (R Z7482 u16 16) u64 64),Z2893,Z2893⟩,(R (R Z4082 u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4712 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1268 121),(R Z5401 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u111 111),Z6526,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3196⟩,⟨⟨(R u65 Z415 65),(R (R Z4852 u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,Z5657,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6880 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩,⟨⟨Z721,(R Z4974 u79 79),Z721,Z721⟩,⟨Z1816,(R (R Z5768 u106 106) u112 112),Z1816,Z1816⟩,⟨(R u117 Z2747 117),(R Z7389 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3806⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z5109,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1998,(R Z5990 u30 30),Z1998,Z1998⟩,⟨(R u57 Z2914 57),Z7635,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4746 u78 78) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1326,Z5527,Z1326,Z1326⟩,⟨Z2261,(R Z6626 u64 64),Z2261,Z2261⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4873 u78 78) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1553,(R Z5687 u112 112),Z1553,Z1553⟩,⟨Z2609,Z7048,Z2609,Z2609⟩,Z3575⟩,⟨⟨(R u1 Z817 1),(R Z5007 u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1862 68),(R Z5785 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2781 117),(R Z7432 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3858⟩,⟨⟨(R Z1101 u30 30),(R Z5158 u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2033,(R Z6194 u30 30),Z2033,Z2033⟩,⟨(R u121 Z2943 121),Z7707,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨Z251,(R Z4787 u78 78),Z251,Z251⟩,⟨(R u27 Z1349 27),(R Z5547 u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2348,(R (R Z6706 u64 64) u111 111),Z2348,Z2348⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u4 Z561 4),(R (R Z4898 u78 78) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5704,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2671,(R Z7131 u30 30),Z2671,Z2671⟩,Z3671⟩,⟨⟨Z913,(R Z5025 u79 79),Z913,Z913⟩,⟨Z1935,(R Z5814 u124 124),Z1935,Z1935⟩,⟨(R u117 Z2833 117),(R (R (R Z7452 u16 16) u30 30) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3880⟩,⟨⟨(R u87 Z1158 87),Z5183,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2082 u112 112),(R Z6326 u16 16),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2981 121),(R (R Z7747 u30 30) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28929 ok28929)
