import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s24465 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008905281637974068) (lf 90117) (lf 90117)) (node (lf 15637815465) (lf 102262634922038) (lf 15637815465) (lf 15637815465)) (node (lf 123709085556937) (lf 124809335062566) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 7231916392896497319958) (lf 2023543) (lf 2023543))) (node (node (lf 1646737) (lf 126451891093509) (lf 1646737) (lf 1646737)) (node (lf 101716973740181) (lf 15033172046) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348809) (lf 1044959921273897028) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 122060555943968) (lf 3260681) (lf 3260681))) (node (node (lf 12147925139) (lf 1135026961187029020) (lf 12147925139) (lf 12147925139)) (node (lf 34638576148527) (lf 792710506875322380) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 6936768482219049484300) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 7969876248729490063420) (lf 3195205) (lf 3195205))) (node (node (lf 999903581619536014) (lf 138546787581996) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 8486466154191170060422) (lf 1022424877619511318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 7674692289463813898254) (lf 1859787) (lf 1859787)) (lf 3375485))) (node (node (node (lf 1138823) (lf 963872583764852794) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 15435874358) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728659) (lf 120958091026480) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164280) (lf 8560226081394077073430) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 81000833945388945089052676) (lf 119852807585820) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772698647) (lf 138552827412566) (lf 31339772698647) (lf 31339772698647)) (node (lf 190223699632210) (lf 15235530972) (lf 190223699632210) (lf 190223699632210)) (node (lf 3293461) (lf 6789194543922755797030) (lf 3293461) (lf 3293461))) (node (node (lf 3825410071) (lf 138546787581980) (lf 3825410071) (lf 3825410071)) (node (lf 1564861) (lf 1044959917515800588) (lf 1564861) (lf 1564861)) (node (lf 108203214782563847118798886) (lf 990895281510252556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457359) (lf 122060556189758) (lf 3457359) (lf 3457359))) (node (node (lf 12013854883) (lf 9371783754641110941742) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 1022420480244023328) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 7674566191972782178324) (lf 8523735143) (lf 8523735143)) (lf 126452897726469))) (node (node (node (lf 1220741) (lf 1089614) (lf 1220741) (lf 1220741)) (node (lf 8781442908838841073806) (lf 119859250413626) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443449493) (lf 1044959920468590648) (lf 16443449493) (lf 16443449493)) (node (lf 1711436586065756220) (lf 7674638256163890004000) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5435957263) (lf 1135006070465789980) (lf 5435957263) (lf 5435957263)) (node (lf 12416622761) (lf 139653010145376) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 6789068428839538032652) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309861) (lf 999913477626265638) (lf 3309861) (lf 3309861))) (node (node (lf 14563942553) (lf 123151745204268) (lf 14563942553) (lf 14563942553)) (node (lf 1597507) (lf 1022431474152505358) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 1044956069225103372) (lf 57731273498665) (lf 57731273498665)) (lf 3473755)) (node (node (lf 56628540203047) (lf 9372080992216517935150) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 747687704741068836) (lf 14698504331) (lf 14698504331)) (node (lf 974899) (lf 6936804515414115024916) (lf 974899) (lf 974899)) (lf 138546786828293))) (node (node (node (lf 204817) (lf 14630821978) (lf 204817) (lf 204817)) (node (lf 12148170915) (lf 119860458373196) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1022424880303865918) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114587327) (lf 999902482107170848) (lf 17114587327) (lf 17114587327))) (node (node (lf 7674638256168252850316) (lf 13690830876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33539064504365) (lf 138000521257008) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305049) (lf 7674566187574735667212) (lf 15101305049) (lf 15101305049)) (node (lf 3178809) (lf 122060556075056) (lf 3178809) (lf 3178809))) (node (node (lf 1319063) (lf 139646433083436) (lf 1319063) (lf 1319063)) (node (lf 13758963909) (lf 1022425976996937748) (lf 13758963909) (lf 13758963909)) (node (lf 892971) (lf 7305631307199385174030) (lf 892971) (lf 892971)) (lf 3359083)) (node (node (lf 3825541159) (lf 9298167918430513791028) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 120957285720100) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 990906277163565076) (lf 1859763) (lf 1859763)) (lf 8926461996)))) (node (node (node (node (lf 155655) (lf 1144013270325116980) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 119852807864374) (lf 3154485291) (lf 3154485291)) (node (lf 114912656949392) (lf 846773493613166640) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121147447) (lf 7674674279463350894614) (lf 8121147447) (lf 8121147447))) (node (node (lf 7379454317793767374980) (lf 16912449541) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103916265447573) (lf 126451891093582) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438467608) (lf 124809335324742) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195149) (lf 7674638258362913259556) (lf 3195149) (lf 3195149))) (node (node (lf 47832447000599) (lf 15033171996) (lf 47832447000599) (lf 47832447000599)) (node (lf 1432179320012849198) (lf 1022420478901846028) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 107598678076773038304280612) (lf 990888684440387596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342661) (lf 999913479102660668) (lf 3342661) (lf 3342661))) (node (node (lf 1297054836503805968) (lf 98967723868206) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4899528773) (lf 120956346195990) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 990906276760911886) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 1335435) (lf 102263507845178) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 16912449590) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698569923) (lf 1044959919931719728) (lf 14698569923) (lf 14698569923)) (node (lf 13872496542763149099064) (lf 6936714450018637217824) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 918813498284261508) (lf 8053424156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 123159932829786) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 127558584352872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 6936804525309719674918) (lf 3227927) (lf 3227927))) (node (node (lf 5972893717) (lf 837765192095219756) (lf 5972893717) (lf 5972893717)) (node (lf 1564849) (lf 1022407284896333838) (lf 1564849) (lf 1564849)) (node (lf 131407277777063) (lf 7969849200743446724620) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 8560226106682844512324) (lf 3342673) (lf 3342673))) (node (node (lf 88253503491431971867082756) (lf 9298122879135705120814) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 1022424878290599968) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 8560009907512451268628) (lf 8523735087) (lf 8523735087)) (lf 9060335644))) (node (node (node (lf 122887) (lf 138547391594574) (lf 122887) (lf 122887)) (node (lf 11215841098488869093392) (lf 9371972912422530613306) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269854691524) (lf 891816086956720188) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549821) (lf 6936804522011184791584) (lf 16980549821) (lf 16980549821))) (node (node (lf 3288604689) (lf 119852807667740) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 15301804132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144037465621479638) (lf 7674512144379207122956) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260711) (lf 8560118009296671146032) (lf 3260711) (lf 3260711))) (node (node (lf 1794195) (lf 139646432886828) (lf 1794195) (lf 1794195)) (node (lf 13624713411) (lf 124809469083662) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 6936642382528994508814) (lf 66527500738601) (lf 66527500738601)) (lf 3375457)) (node (node (lf 96218610196643) (lf 102266661453876) (lf 96218610196643) (lf 96218610196643)) (node (lf 12249124497688531386380) (lf 1022418281489170468) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 111830139851395718072385586) (lf 8560117993903508357140) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 139646432673797))) (node (node (node (lf 598057) (lf 1026943867054456837) (lf 598057) (lf 598057)) (node (lf 837768498751226002) (lf 126457528238156) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976631495) (lf 972881979761164350) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072801) (lf 7674701306558673305632) (lf 2072801) (lf 2072801))) (node (node (lf 10134659219) (lf 8053702684) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 16846127203) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272273) (lf 8560009903114404757516) (lf 15101272273) (lf 15101272273)) (node (lf 3359035) (lf 7674701319752812838968) (lf 3359035) (lf 3359035))) (node (node (lf 10805764239) (lf 1144031961552699436) (lf 10805764239) (lf 10805764239)) (node (lf 1630279) (lf 124809334915092) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 7674584203072756809742) (lf 909355) (lf 909355)) (lf 3539307)) (node (node (lf 7046766629) (lf 9371972909123995729972) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 792724800526483494) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389599349) (lf 1044956069761974292) (lf 8389599349) (lf 8389599349)) (lf 1035923580733145134)))) (node (node (node (node (lf 286731) (lf 8926117942) (lf 286731) (lf 286731)) (node (lf 3959775243) (lf 14362001462) (lf 3959775243) (lf 3959775243)) (node (lf 1728595) (lf 882802290632196144) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 999902481436082198) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155211) (lf 17046741118) (lf 1155211) (lf 1155211)) (node (lf 9002857885867424759972) (lf 138546787582030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 124809335406672) (lf 15101272279) (lf 15101272279)) (node (lf 3162383) (lf 7010591500505180471332) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 15301640220) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564847) (lf 891789698677653516) (lf 1564847) (lf 1564847)) (node (lf 128108474179749) (lf 7010591487311040937996) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 1044956072446328892) (lf 3260743) (lf 3260743))) (node (node (lf 1319065) (lf 1008901980485500974) (lf 1319065) (lf 1319065)) (node (lf 5436416069) (lf 738678306463055904) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 6789077440436839301140) (lf 8389501005) (lf 8389501005)) (lf 3383707))) (node (node (node (lf 1597603) (lf 1026932871938015237) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 1144052852273938486) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832787653) (lf 882806688678707256) (lf 14832787653) (lf 14832787653)) (node (lf 1007675) (lf 6789149504627947126816) (lf 1007675) (lf 1007675))) (node (node (lf 9961593089371192508422) (lf 11677319196) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 66524279136297) (lf 126458467762266) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 6789041407241773760524) (lf 16980353243) (lf 16980353243)) (node (lf 3490077) (lf 7010609516003201613862) (lf 3490077) (lf 3490077))) (node (node (lf 10268893333) (lf 918833285130780716) (lf 10268893333) (lf 10268893333)) (node (lf 1548473) (lf 1022418280012775438) (lf 1548473) (lf 1548473)) (node (lf 131407143297191) (lf 8560172032700990390284) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211609) (lf 990910679236673616) (lf 3211609) (lf 3211609))) (node (node (lf 125906229436579) (lf 9371954891426951331886) (lf 125906229436579) (lf 125906229436579)) (node (lf 8560262142083443769540) (lf 972865487086747680) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718383) (lf 7010510426915794632724) (lf 17114718383) (lf 17114718383)) (lf 125351036682245))) (node (node (node (lf 1171591) (lf 1026938371845161046) (lf 1171591) (lf 1171591)) (node (lf 11879702697) (lf 139650460008506) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269451923604) (lf 1022435875286089788) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9335178535360133824700) (lf 7969822190140798730272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805715087) (lf 138546787041308) (lf 10805715087) (lf 10805715087)) (node (lf 11585104751532957909034) (lf 138553901154406) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556769312) (lf 6789077436038792790028) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178801) (lf 990896383437815856) (lf 3178801) (lf 3178801))) (node (node (lf 119859250872458) (lf 1144016568389681196) (lf 119859250872458) (lf 119859250872458)) (node (lf 1613893) (lf 1022407285298987028) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 6124994650483552600078) (lf 128108541542600) (lf 128108541542600)) (lf 3424613)) (node (node (lf 783718705347707014) (lf 981883680853704756) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301381) (lf 882795693562429476) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 7969840197942238478356) (lf 2007251) (lf 2007251)) (lf 8925921324))) (node (node (node (lf 1384583) (lf 1035953267681312868) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 1026938369496236110) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 1022425980218163268) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 7674728328156437577760) (lf 3227907) (lf 3227907))) (node (node (lf 1237139) (lf 14362001436) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 675616916563476492) (lf 68723570810909) (lf 68723570810909)) (node (lf 8302034753247350751392) (lf 7674584201973245181964) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3506491) (lf 990906279579484216) (lf 3506491) (lf 3506491))) (node (node (lf 14966841505) (lf 1135030259721961516) (lf 14966841505) (lf 14966841505)) (node (lf 98531217785703672605851654) (lf 1022405086409916438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 990883187016384526) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424627)) (node (node (lf 11342766245) (lf 138550545711156) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 1022420480646676518) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 990879889018322966) (lf 8389566517) (lf 8389566517)) (lf 95666438078510)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546787041285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 1135030259721961526) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 1022431476434206768) (lf 6107586579) (lf 6107586579)) (node (lf 17114783959) (lf 7674737329858134196246) (lf 17114783959) (lf 17114783959))) (node (node (lf 1663115) (lf 98959536521244) (lf 1663115) (lf 1663115)) (node (lf 9002857885867424645268) (lf 9371954913417183887446) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272217) (lf 124809335472216) (lf 15101272217) (lf 15101272217)) (node (lf 3178773) (lf 7010609514903689986084) (lf 3178773) (lf 3178773))) (node (node (lf 963853893275631750) (lf 1144040757645852700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140200551866543) (lf 1022435872064864268) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 990893082486964236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391821) (lf 990906279982137406) (lf 3391821) (lf 3391821))) (node (node (lf 11208532131) (lf 1135002771930923054) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 792721501991600160) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 6493974571253223391252) (lf 15906676941) (lf 15906676941)) (lf 3506559))) (node (node (node (lf 172037) (lf 119855693643854) (lf 172037) (lf 172037)) (node (lf 105015240155303) (lf 12482887738) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443482329) (lf 1022435875017654328) (lf 16443482329) (lf 16443482329)) (node (lf 2056379) (lf 8560036935707285307424) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 1026919677798285340) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750364184) (lf 125359358771296) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1135030266232520908) (lf 990869992742436876) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3277089) (lf 990896382766727206) (lf 3277089) (lf 3277089))) (node (node (lf 10805780629) (lf 98964099989548) (lf 10805780629) (lf 10805780629)) (node (lf 1515697) (lf 1022421578547707918) (lf 1515697) (lf 1515697)) (node (lf 9076870067985174806694) (lf 990906276626694156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 122060556402776) (lf 3342681) (lf 3342681))) (node (node (lf 1026919682161262724) (lf 11677925422) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980291) (lf 122056528912416) (lf 13758980291) (lf 13758980291)) (node (lf 958547) (lf 7674638249566820237332) (lf 958547) (lf 958547)) (lf 1105948))) (node (node (node (lf 57349) (lf 117656670634070) (lf 57349) (lf 57349)) (node (lf 3691421747) (lf 13690847308) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788998) (lf 124809469460540) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832141374) (lf 7231970441589584003104) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11879456909) (lf 1008908577555300380) (lf 11879456909) (lf 11879456909)) (node (lf 12819325107) (lf 139654889193596) (lf 12819325107) (lf 12819325107)) (node (lf 123710025179345) (lf 6789122472035066576908) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 990906279042613296) (lf 3309873) (lf 3309873))) (node (node (lf 33537050976269) (lf 119852807864364) (lf 33537050976269) (lf 33537050976269)) (node (lf 13490495683) (lf 1022420479438716948) (lf 13490495683) (lf 13490495683)) (node (lf 128108541313192) (lf 6125039686479826386958) (lf 128108541313192) (lf 128108541313192)) (lf 3424615)) (node (node (lf 1035923583015338118) (lf 9371909858729212428340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 936838889090973732) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 7674701299961603538964) (lf 2023603) (lf 2023603)) (lf 125353251864620))) (node (node (node (lf 1384581) (lf 125352379449351) (lf 1384581) (lf 1384581)) (node (lf 93091568025198314593337380) (lf 1135024762163740750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 120959433203780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 8560226086891635212320) (lf 3383707) (lf 3383707))) (node (node (lf 83417800140907063963435012) (lf 1026940568519524380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139100906021045) (lf 738667311346778124) (lf 139100906021045) (lf 139100906021045)) (node (lf 811043) (lf 7010510422517748121612) (lf 811043) (lf 811043)) (node (lf 3277119) (lf 7231979464182001549372) (lf 3277119) (lf 3277119))) (node (node (lf 1564815) (lf 1144040757645852716) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 1022418280549646358) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 7969786151448175050766) (lf 1941675) (lf 1941675)) (lf 3424633)) (node (node (lf 11879653541) (lf 102259816349750) (lf 11879653541) (lf 11879653541)) (node (lf 53331750395921) (lf 1022425978204897318) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549813) (lf 7674593214670058078230) (lf 16980549813) (lf 16980549813)) (lf 837768495663366196))))) (node (node (node (node (node (lf 155653) (lf 12080685108) (lf 155653) (lf 155653)) (node (lf 15637881001) (lf 1135009369000722486) (lf 15637881001) (lf 15637881001)) (node (lf 123709085556881) (lf 124809469280294) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523817079) (lf 7305703369191469744150) (lf 8523817079) (lf 8523817079))) (node (node (lf 1384601) (lf 126451891093511) (lf 1384601) (lf 1384601)) (node (lf 103915996995749) (lf 15301640270) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769431) (lf 1022431477910601798) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 1044956070567280672) (lf 3293449) (lf 3293449))) (node (node (lf 12147957909) (lf 1144034160575987740) (lf 12147957909) (lf 12147957909)) (node (lf 69823216705591) (lf 1022413881831981068) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 7010555458514021908492) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 8560172059089269456956) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 139646433427500) (lf 1318945) (lf 1318945)) (node (lf 1035945575462789254) (lf 1022425977131155478) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859755) (lf 999902480899211278) (lf 1859755) (lf 1859755)) (lf 3391869))) (node (node (node (lf 1204359) (lf 1026922978548154426) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 126451891093558) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698602707) (lf 124809335144496) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543863466033208) (lf 990910675344359446) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 81000834017446539126980612) (lf 123151745122332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680279) (lf 139652339056726) (lf 34638307680279) (lf 34638307680279)) (node (lf 190223699632202) (lf 127558113624163) (lf 190223699632202) (lf 190223699632202)) (node (lf 3326229) (lf 6936768496512700645414) (lf 3326229) (lf 3326229))) (node (node (lf 5972893719) (lf 139646433427484) (lf 5972893719) (lf 5972893719)) (node (lf 12819308721) (lf 1022398488803180558) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563297027211302) (lf 999902480764993548) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211601) (lf 7674737355146901635140) (lf 3211601) (lf 3211601))) (node (node (lf 8338730055520019054755) (lf 112161863598126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 855771896774901792) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 7969714097152671875092) (lf 7449927759) (lf 7449927759)) (lf 1105925))) (node (node (node (lf 1351813) (lf 638983) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651726) (lf 123157785346106) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443482309) (lf 855787289937690684) (lf 16443482309) (lf 16443482309)) (node (lf 1711436586065690684) (lf 7969786161343779700768) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2214731789) (lf 102258474139676) (lf 2214731789) (lf 2214731789)) (node (lf 12416622745) (lf 9372081019704308629600) (lf 12416622745) (lf 12416622745)) (node (lf 14967070935) (lf 6936642381429482881036) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 990910676418101286) (lf 3162407) (lf 3162407))) (node (node (lf 14564139161) (lf 442412) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 972855591482097678) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 6124985643284297842702) (lf 66527500755017) (lf 66527500755017)) (lf 3490139)) (node (node (lf 88858040197222780681601030) (lf 918833285130797108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981896882577490058) (lf 1022408385884373028) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 7305739396888977145876) (lf 811091) (lf 811091)) (lf 138547391594524))) (node (node (node (lf 335889) (lf 14630838362) (lf 335889) (lf 335889)) (node (lf 12148170899) (lf 9371927886321861476428) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 891817186468347966) (lf 135804653084887) (lf 135804653084887)) (node (lf 9408965512754617893054) (lf 8560136014899087638560) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1204243) (lf 1144026463994478620) (lf 1204243) (lf 1204243)) (node (lf 33539064504349) (lf 138001326563388) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305041) (lf 7969714092754625363980) (lf 15101305041) (lf 15101305041)) (node (lf 3277113) (lf 7010609525898806263864) (lf 3277113) (lf 3277113))) (node (node (lf 1319055) (lf 1008923970718318636) (lf 1319055) (lf 1319055)) (node (lf 15369576645) (lf 1022431474555158548) (lf 15369576645) (lf 15369576645)) (node (lf 909411) (lf 7674566188674247294990) (lf 909411) (lf 909411)) (lf 3391851)) (node (node (lf 7046766631) (lf 8486529193584326639668) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 124809335046180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 999913476418306068) (lf 1728691) (lf 1728691)) (lf 138547391594540)))) (node (node (node (node (lf 286727) (lf 1144013269854748679) (lf 286727) (lf 286727)) (node (lf 3959791659) (lf 639030) (lf 3959791659) (lf 3959791659)) (node (lf 123159329734800) (lf 1022420481317765168) (lf 123159329734800) (lf 123159329734800)) (node (lf 8523800679) (lf 990893083158052886) (lf 8523800679) (lf 8523800679))) (node (node (lf 1138699) (lf 16912523388) (lf 1138699) (lf 1138699)) (node (lf 101716973625493) (lf 983118) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 124809469542470) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3244301) (lf 999895885305741348) (lf 3244301) (lf 3244301))) (node (node (lf 47832446984211) (lf 123153356161052) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819325103) (lf 855760901658624012) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 999895883695128588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 8560226102284798001212) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164750401552) (lf 9371756733043346669614) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416071) (lf 124809334931478) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 8560226076996030562318) (lf 8389501029) (lf 8389501029)) (lf 3506557))) (node (node (node (lf 1597579) (lf 1144016568860000314) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 17046683702) (lf 1433647) (lf 1433647)) (node (lf 14832836819) (lf 846777891659677752) (lf 14832836819) (lf 14832836819)) (node (lf 1024123) (lf 7010501426313609642016) (lf 1024123) (lf 1024123))) (node (node (lf 112159649513604) (lf 138546786959388) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104730988573316399126) (lf 9298167939321234718810) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305051) (lf 5903597691702104670220) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 7674674288259443916838) (lf 3277079) (lf 3277079))) (node (node (lf 3825475609) (lf 1008901980485435436) (lf 3825475609) (lf 3825475609)) (node (lf 1564833) (lf 1022408384407977998) (lf 1564833) (lf 1564833)) (node (lf 135805324288199) (lf 990896381021896716) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 8560262135479863541828) (lf 3424599) (lf 3424599))) (node (node (lf 88255274378863047984037892) (lf 119858445107246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 891800693793931296) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 6789140490831622602772) (lf 7449731119) (lf 7449731119)) (lf 117656804573212))) (node (node (node (lf 188423) (lf 981902375437156438) (lf 188423) (lf 188423)) (node (lf 11215841098488869093392) (lf 126456320278586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990910679371776148) (lf 936852083230507068) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980484317) (lf 7010591498306157215776) (lf 16980484317) (lf 16980484317))) (node (node (lf 5436088337) (lf 123151745204252) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751533025091634) (lf 138553766936676) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1843297) (lf 990873291277369356) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 7010609521500759752752) (lf 3309863) (lf 3309863))) (node (node (lf 1532043) (lf 102259816349740) (lf 1532043) (lf 1532043)) (node (lf 13624729795) (lf 1044959917650018318) (lf 13624729795) (lf 13624729795)) (node (lf 108807751456828358694338600) (lf 7010429358823966933006) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408225)) (node (node (lf 127004935774371) (lf 9371783757939645825076) (lf 127004935774371) (lf 127004935774371)) (node (lf 12249124496039062568972) (lf 846766896543399972) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023669) (lf 7010609506107596963860) (lf 2023669) (lf 2023669)) (lf 139646432673799))) (node (node (node (lf 79791760605869320014184452) (lf 1026943869269082208) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1482805) (lf 13691191372) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 124809335259198) (lf 118211661586583) (lf 118211661586583)) (node (lf 17047716064) (lf 7969849211738563002400) (lf 17047716064) (lf 17047716064))) (node (node (lf 1220755) (lf 138546787237916) (lf 1220755) (lf 1220755)) (node (lf 68723570860061) (lf 639588119544446988) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622460577) (lf 6789140486433576091660) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391803) (lf 990896383974686776) (lf 3391803) (lf 3391803))) (node (node (lf 12819112087) (lf 1008926169741606956) (lf 12819112087) (lf 12819112087)) (node (lf 47834058006599) (lf 124809469132820) (lf 47834058006599) (lf 47834058006599)) (node (lf 811083) (lf 6936723447322287325198) (lf 811083) (lf 811083)) (lf 3285391)) (node (node (lf 3825606697) (lf 126455917625396) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 1022413883576811558) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131109) (lf 6125039690877872898070) (lf 8121131109) (lf 8121131109)) (lf 11677319173)))) (node (node (node (node (lf 548875) (lf 1089590) (lf 548875) (lf 548875)) (node (lf 12550791339) (lf 14630469686) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 1022424879364341808) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7674701301061115166742) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476770955) (lf 17046683655) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 119861129461846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 124809469624400) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 7231952429390097743908) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044238889312262) (lf 1144039658134208540) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 17114325167) (lf 1022425976460066828) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229124) (lf 7231952416195958210572) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 7674728344649111994430) (lf 3293511) (lf 3293511))) (node (node (lf 1319057) (lf 1026916379263418414) (lf 1319057) (lf 1319057)) (node (lf 5973286981) (lf 1022407286104293408) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 6936651393026784149524) (lf 8389500973) (lf 8389500973)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 13691297868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770743823) (lf 918836583800078394) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832787605) (lf 1022424879901212728) (lf 14832787605) (lf 14832787605)) (node (lf 2072827) (lf 7010510433512864399392) (lf 2072827) (lf 2072827))) (node (node (lf 81605370723237347941498886) (lf 1144009971319816220) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 66524279119913) (lf 14630715482) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766861) (lf 7010402336126691033100) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178785) (lf 7674692302657953431590) (lf 3178785) (lf 3178785))) (node (node (lf 10805780631) (lf 963869282075574316) (lf 10805780631) (lf 10805780631)) (node (lf 1548465) (lf 846754801915494414) (lf 1548465) (lf 1548465)) (node (lf 9076870068535266394310) (lf 7674737324360576057356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227993) (lf 999917878491414608) (lf 3227993) (lf 3227993))) (node (node (lf 810740302977712260) (lf 125356003328046) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302231115) (lf 1022435873407041568) (lf 5302231115) (lf 5302231115)) (node (lf 139654017630382) (lf 990883187419037716) (lf 139654017630382) (lf 139654017630382)) (lf 125351036682247))) (node (node (node (lf 1237127) (lf 1035945571099918422) (lf 1237127) (lf 1237127)) (node (lf 11879702673) (lf 1144016568390189114) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854576788) (lf 120958896332860) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2089087) (lf 990893083829141536) (lf 2089087) (lf 2089087))) (node (node (lf 11879456911) (lf 139646432886812) (lf 11879456911) (lf 11879456911)) (node (lf 12819341499) (lf 139653412798566) (lf 12819341499) (lf 12819341499)) (node (lf 193520556703776) (lf 7674521151578461880332) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211569) (lf 7674728336952530599984) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 963882476215304236) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 1022408384810631188) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108541542568) (lf 7305586271203111387150) (lf 128108541542568) (lf 128108541542568)) (lf 3457381)) (node (node (lf 8486285992611741450374) (lf 12080234548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 1022424878559035428) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 990895282047123476) (lf 2007219) (lf 2007219)) (lf 112159112134700))) (node (node (node (lf 1646727) (lf 15301910628) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 1035945568885194830) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1022431477776384068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3416479) (lf 7969876233336327274528) (lf 3416479) (lf 3416479))) (node (node (lf 1466515) (lf 117655797940252) (lf 1466515) (lf 1466515)) (node (lf 68723570745373) (lf 1022399588180606988) (lf 68723570745373) (lf 68723570745373)) (node (lf 827491) (lf 999889286625263628) (lf 827491) (lf 827491)) (node (lf 3522875) (lf 8560226100085774745656) (lf 3522875) (lf 3522875))) (node (node (lf 1237135) (lf 1144037459110920236) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 738672808904917014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 6936768483318561112078) (lf 1958125) (lf 1958125)) (lf 3252619)) (node (node (lf 11879653543) (lf 139650057355316) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412361) (lf 1022421580158320678) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564533) (lf 6789149499130388987926) (lf 7852564533) (lf 7852564533)) (lf 1144009971790233646)))) (node (node (node (node (lf 1138821) (lf 138547391594550) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 1144037459110920246) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761491) (lf 936845487771353136) (lf 1761491) (lf 1761491)) (node (lf 16577781975) (lf 999907978994302998) (lf 16577781975) (lf 16577781975))) (node (node (lf 42333143965709) (lf 3624239132) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796951) (lf 125358687682646) (lf 31339772796951) (lf 31339772796951)) (node (lf 1008925627905540248) (lf 124809469689944) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195157) (lf 7674692301558441803812) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 983068) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 120955675107340) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 7010609501709550452748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 999913479236878398) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 1144009971319881774) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 1022413883174158368) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 6789122476433113088020) (lf 16980484301) (lf 16980484301)) (lf 3539327))) (node (node (node (lf 303109) (lf 123154228576334) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 1144016568389845050) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836757) (lf 120958627897400) (lf 14832836757) (lf 14832836757)) (node (lf 68727329366077) (lf 6789194540624220913696) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1140973581) (lf 1035926877187244060) (lf 1140973581) (lf 1140973581)) (node (lf 94300641405253634983526424) (lf 126458870415456) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123710025195735) (lf 5903624713299868942348) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178789) (lf 999903582021468198) (lf 3178789) (lf 3178789))) (node (node (lf 12416393365) (lf 1144013269854748716) (lf 12416393365) (lf 12416393365)) (node (lf 1515681) (lf 882783598934523918) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 999913475881435148) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 1044957173837004888) (lf 3359067) (lf 3359067))) (node (node (lf 1026919682362613892) (lf 138550143057966) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698520779) (lf 124809469231136) (lf 14698520779) (lf 14698520779)) (node (lf 958515) (lf 7969786154746709934100) (lf 958515) (lf 958515)) (lf 8926461980))) (node (node (node (lf 139271) (lf 117656804851798) (lf 139271) (lf 139271)) (node (lf 3959857203) (lf 112158239735884) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788950) (lf 1044938474623098940) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832075838) (lf 7674692299359418548256) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14026940557) (lf 12482723868) (lf 14026940557) (lf 14026940557)) (node (lf 12550824107) (lf 137998105337868) (lf 12550824107) (lf 12550824107)) (node (lf 15101321433) (lf 6936696424625011425292) (lf 15101321433) (lf 15101321433)) (node (lf 3424565) (lf 999913478297354288) (lf 3424565) (lf 3424565))) (node (node (lf 1279055281669775380) (lf 639020) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 13758931139) (lf 1022421578950361108) (lf 13758931139) (lf 13758931139)) (node (lf 128108407095464) (lf 6493974567954688507918) (lf 128108407095464) (lf 128108407095464)) (lf 3457383)) (node (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 1022431475628900388) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056419) (lf 7969849205141493235732) (lf 2056419) (lf 2056419)) (lf 1089580))) (node (node (node (lf 1646725) (lf 1135032459349426276) (lf 1646725) (lf 1646725)) (node (lf 93091568025198314593337364) (lf 1026940568519524430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 124809335308356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 990910676015448096) (lf 3178761) (lf 3178761))) (node (node (lf 10182728842672787832836) (lf 1035947767908483100) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091061) (lf 1022407284762116108) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 7674593209172499939340) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 7674701321951836094524) (lf 3350935) (lf 3350935))) (node (node (lf 1826959) (lf 983084) (lf 1826959) (lf 1826959)) (node (lf 127008023044291) (lf 846759199962005526) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 990888684574605326) (lf 1958115) (lf 1958115)) (lf 3449251)) (node (node (lf 12416524453) (lf 981886979388424246) (lf 12416524453) (lf 12416524453)) (node (lf 101553310987325458780586000) (lf 1022431475763118118) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 7969741119849947774998) (lf 2007269) (lf 2007269)) (lf 98964972617780))))) (node (node (node (node (node (lf 548869) (lf 98965107179572) (lf 548869) (lf 548869)) (node (lf 8560118009301034123428) (lf 112155421147190) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123159329734856) (lf 1044959919260631078) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147495) (lf 7969786155846221561878) (lf 8121147495) (lf 8121147495))) (node (node (lf 1646745) (lf 1144040758115811430) (lf 1646745) (lf 1646745)) (node (lf 103915996995733) (lf 125352379449422) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769417) (lf 1022435875957178438) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 8560036937906308562980) (lf 3326217) (lf 3326217))) (node (node (lf 810731505810817156) (lf 1026943867054456860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705583) (lf 1022418279878557708) (lf 69823216705583) (lf 69823216705583)) (node (lf 64328208785445) (lf 7674638245168773726220) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260741) (lf 7674737350748855124028) (lf 3260741) (lf 3260741))) (node (node (lf 53328528777241) (lf 1144052852273938476) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035945575395639430) (lf 1022431474689376278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 990896381156114446) (lf 1663147) (lf 1663147)) (lf 3416479))) (node (node (node (lf 1335431) (lf 12483338298) (lf 1335431) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 1144040757645852726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430134467) (lf 138003474677808) (lf 14430134467) (lf 14430134467)) (node (lf 113643491687329514818043960) (lf 6493992592248802672672) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 81000834017453136398098436) (lf 126450682658844) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34638307581975) (lf 8412724223781565628506) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558312547387064394) (lf 127558584336488) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3162391) (lf 990888686185218086) (lf 3162391) (lf 3162391))) (node (node (lf 2214797333) (lf 1144052852273938460) (lf 2214797333) (lf 2214797333)) (node (lf 12819308705) (lf 720654012348891150) (lf 12819308705) (lf 12819308705)) (node (lf 135805726957799) (lf 8560136003903971360780) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 8560181070686570725444) (lf 3244369) (lf 3244369))) (node (node (lf 1351717) (lf 11677581358) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1022421579755667488) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 990879888884105236) (lf 7449927727) (lf 7449927727)) (lf 8925839388))) (node (node (node (lf 1613957) (lf 1105998) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715618958) (lf 9298167921729048674362) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832672917) (lf 882808887701962812) (lf 14832672917) (lf 14832672917)) (node (lf 14020088513050675347516) (lf 990888685782564896) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288473613) (lf 5234933788) (lf 3288473613) (lf 3288473613)) (node (lf 101716906541208) (lf 126459138850916) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114587355) (lf 7010429357724455305228) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 122060555993126) (lf 3211559) (lf 3211559))) (node (node (lf 7969822190145161576596) (lf 8053506092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5033746499) (lf 1022435872199081998) (lf 5033746499) (lf 5033746499)) (node (lf 66527500754985) (lf 6493920524759159963662) (lf 66527500754985) (lf 66527500754985)) (lf 3539291)) (node (node (lf 88859811084653856798556166) (lf 1008905279020384308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 792723701014855716) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 7969822183543728963604) (lf 811059) (lf 811059)) (lf 138546786828295))) (node (node (node (lf 598033) (lf 119855693889626) (lf 598033) (lf 598033)) (node (lf 12550824099) (lf 123158993305676) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1022425979815510078) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089213) (lf 7231979448788838760480) (lf 2089213) (lf 2089213))) (node (node (lf 1543675923) (lf 117653516173340) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860085) (lf 138001460781118) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890896033) (lf 990879888347234316) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309881) (lf 7674692312553558081592) (lf 3309881) (lf 3309881))) (node (node (lf 1564833) (lf 14362001452) (lf 1564833) (lf 1564833)) (node (lf 15369609413) (lf 1022435872601735188) (lf 15369609413) (lf 15369609413)) (node (lf 1007727) (lf 7969714093854136991758) (lf 1007727) (lf 1007727)) (lf 3457387)) (node (node (lf 3288670245) (lf 125356405981236) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 124809469263908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056518695862450) (lf 990910675210141716) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 95661135872005)))) (node (node (node (node (lf 548871) (lf 102258474139653) (lf 548871) (lf 548871)) (node (lf 3959808043) (lf 8053702710) (lf 3959808043) (lf 3959808043)) (node (lf 123159329702032) (lf 855780692867924016) (lf 123159329702032) (lf 123159329702032)) (node (lf 8523800663) (lf 7010609507207108591638) (lf 8523800663) (lf 8523800663))) (node (node (lf 1006739467) (lf 16912449543) (lf 1006739467) (lf 1006739467)) (node (lf 103915996881045) (lf 16912449614) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 1044959921408114758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260685) (lf 8560081973902582349860) (lf 3260685) (lf 3260685))) (node (node (lf 10256632912558071889926) (lf 1135030259721961500) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564859) (lf 882782499422896140) (lf 1564859) (lf 1564859)) (node (lf 130307766132933) (lf 8560081960708442816524) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211591) (lf 990910677894496316) (lf 3211591) (lf 3211591))) (node (node (lf 1297089471455625232) (lf 918829986595913774) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286983) (lf 124809469149206) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 990910674807488526) (lf 7315693645) (lf 7315693645)) (lf 3539325))) (node (node (node (lf 1335443) (lf 112159112151116) (lf 1335443) (lf 1335443)) (node (lf 34637904994343) (lf 138546787582006) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564352197) (lf 1022420481854636088) (lf 14564352197) (lf 14564352197)) (node (lf 1040507) (lf 7674584212968361459744) (lf 1040507) (lf 1040507))) (node (node (lf 112159850864772) (lf 139646432804892) (lf 112159850864772) (lf 112159850864772)) (node (lf 1515577) (lf 9371954915616207143002) (lf 1515577) (lf 1515577)) (node (lf 123709890977997) (lf 6124958620587021942796) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326231) (lf 990893084231794726) (lf 3326231) (lf 3326231))) (node (node (lf 5972959257) (lf 11677319212) (lf 5972959257) (lf 5972959257)) (node (lf 12685090993) (lf 792711606386950158) (lf 12685090993) (lf 12685090993)) (node (lf 135805324288167) (lf 8560145011103226118156) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473751) (lf 999913479773749318) (lf 3473751) (lf 3473751))) (node (node (lf 88255274414891845003001860) (lf 123156980039726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 1022425977802244128) (lf 15638077641) (lf 15638077641)) (node (lf 17114718439) (lf 6936714443421567451156) (lf 17114718439) (lf 17114718439)) (lf 119855693643804))) (node (node (node (lf 319495) (lf 1008923973201428566) (lf 319495) (lf 319495)) (node (lf 1369121227842846736) (lf 12483231802) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269854691476) (lf 1022431477239513148) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980484285) (lf 7305739403486046912544) (lf 16980484285) (lf 16980484285))) (node (node (lf 5436219409) (lf 442396) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751533025091626) (lf 139653278580836) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 53332287299617) (lf 999880490532110348) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 7674692308155511570480) (lf 3457325) (lf 3457325))) (node (node (lf 1794187) (lf 1008908577555300396) (lf 1794187) (lf 1794187)) (node (lf 14161600707) (lf 1022399588717477908) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757233557544) (lf 7969660050658608447502) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3490145)) (node (node (lf 127005338443943) (lf 112162266251316) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082885) (lf 1022420480512458788) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 7231970434992514236436) (lf 2056437) (lf 2056437)) (lf 95666437472300))) (node (node (node (lf 1187975) (lf 15033475168) (lf 1187975) (lf 1187975)) (node (lf 33538930286643) (lf 138552156323916) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804653068487) (lf 1044959920871243838) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 990896382364074016) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 1008923970718318620) (lf 12013707411) (lf 12013707411)) (node (lf 33538661785629) (lf 1022395190134030348) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272225) (lf 6936714439023520940044) (lf 15101272225) (lf 15101272225)) (node (lf 3440955) (lf 7674728341350577111096) (lf 3440955) (lf 3440955))) (node (node (lf 14966595735) (lf 14630469676) (lf 14966595735) (lf 14966595735)) (node (lf 56630687948871) (lf 1044959918052671508) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 7305658328797149446158) (lf 811051) (lf 811051)) (lf 3482023)) (node (node (lf 7046832169) (lf 9371981916323250487348) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551622) (lf 1022418281623388198) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8121131061) (lf 6789122477532624715798) (lf 8121131061) (lf 8121131061)) (lf 11678031918)))) (node (node (node (node (lf 286739) (lf 1105974) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 119854821228598) (lf 11745452171) (lf 11745452171)) (node (lf 5839151123) (lf 891809489886953520) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 990896381692985366) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171595) (lf 17046757502) (lf 1171595) (lf 1171595)) (node (lf 9002839869819446395028) (lf 123159664394326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 1044959922079203408) (lf 14564384921) (lf 14564384921)) (node (lf 3260687) (lf 7674674287159932289060) (lf 3260687) (lf 3260687))) (node (node (lf 14429659287) (lf 15435874332) (lf 14429659287) (lf 14429659287)) (node (lf 2089151) (lf 1022431474018287628) (lf 2089151) (lf 2089151)) (node (lf 9003074085041039229092) (lf 7674674273965792755724) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 7969876249829001691198) (lf 3342663) (lf 3342663))) (node (node (lf 1843361) (lf 11677384750) (lf 1843361) (lf 1843361)) (node (lf 7047028805) (lf 747685505717813280) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 990874391325884436) (lf 7315497005) (lf 7315497005)) (lf 3441023))) (node (node (node (lf 1089541) (lf 117656670355534) (lf 1089541) (lf 1089541)) (node (lf 34637770711055) (lf 112162668904506) (lf 34637770711055) (lf 34637770711055)) (node (lf 14161584277) (lf 1022425979412856888) (lf 14161584277) (lf 14161584277)) (node (lf 2089211) (lf 7969741125347505913888) (lf 2089211) (lf 2089211))) (node (node (lf 11745222795) (lf 837768490630152220) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119897) (lf 138553095848026) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305037) (lf 7674485122781442850828) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 999902482509824038) (lf 3211553) (lf 3211553))) (node (node (lf 12416393367) (lf 1008905279020367916) (lf 12416393367) (lf 12416393367)) (node (lf 1548449) (lf 1022420479036063758) (lf 1548449) (lf 1548449)) (node (lf 9076870068535266394278) (lf 7969885229540465754124) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277145) (lf 8560262142076933308496) (lf 3277145) (lf 3277145))) (node (node (lf 1026913085091496068) (lf 9371972905825460846638) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107537483) (lf 120957017284640) (lf 6107537483) (lf 6107537483)) (node (lf 974965) (lf 6936768486617095995412) (lf 974965) (lf 974965)) (lf 125353386082332))) (node (node (node (lf 1368199) (lf 14362386518) (lf 1368199) (lf 1368199)) (node (lf 97318457376912) (lf 9372080998813587701818) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 124809335242812) (lf 1761367) (lf 1761367)) (node (lf 1720444884832141422) (lf 8560118000500578123808) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14026940559) (lf 102259816349724) (lf 14026940559) (lf 14026940559)) (node (lf 12685107379) (lf 16912449656) (lf 12685107379) (lf 12685107379)) (node (lf 15101321437) (lf 990874390789013516) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 8560172052492199690288) (lf 3244337) (lf 3244337))) (node (node (lf 33537319477269) (lf 13690830892) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940559313576148996) (lf 1022418280415428628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1049465172316979368) (lf 7674521152677973508110) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359079)) (node (node (lf 1035920284480454790) (lf 117659824472116) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 891802892817186852) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 999902481301864468) (lf 2023651) (lf 2023651)) (lf 8926117932))) (node (node (node (lf 1187973) (lf 125352379449349) (lf 1187973) (lf 1187973)) (node (lf 33538661720085) (lf 14362001486) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 972885278296047684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 7969930276531855818784) (lf 3482023) (lf 3482023))) (node (node (lf 1728659) (lf 1144031961552699420) (lf 1728659) (lf 1728659)) (node (lf 12685107381) (lf 720652912837263372) (lf 12685107381) (lf 12685107381)) (node (lf 843875) (lf 6789149493632830849036) (lf 843875) (lf 843875)) (node (lf 3162431) (lf 990910677626060856) (lf 3162431) (lf 3162431))) (node (node (lf 1564823) (lf 15301640236) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768226848774) (lf 1022408384944848918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941731) (lf 7231916388498450808846) (lf 1941731) (lf 1941731)) (lf 3375481)) (node (node (lf 12416524455) (lf 9372080995515052818484) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412305) (lf 882796793074057254) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549861) (lf 6936723451720333836310) (lf 16980549861) (lf 16980549861)) (lf 1144009971924451374)))) (node (node (node (node (lf 1204357) (lf 139647037456438) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 1035953265466703926) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794259) (lf 972874283179769904) (lf 1794259) (lf 1794259)) (node (lf 66527500640313) (lf 990906277297782806) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 42334217805837) (lf 102258474057756) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638441930791) (lf 126458199326806) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 1044959922616074328) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 999902482375606308) (lf 3227925) (lf 3227925))) (node (node (lf 1677910037) (lf 16912449564) (lf 1677910037) (lf 1677910037)) (node (lf 17114325167) (lf 124809334849548) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 7674692288364302270476) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 8560226103384309628990) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 8264979110216524578862) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1022418281220735008) (lf 13490512069) (lf 13490512069)) (node (lf 138554371768524) (lf 6936696429023057936404) (lf 138554371768524) (lf 138554371768524)) (lf 119855693643783))) (node (node (node (lf 565253) (lf 125353251864654) (lf 565253) (lf 565253)) (node (lf 7010555477762724118670) (lf 117660227125306) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443449541) (lf 124809335210040) (lf 16443449541) (lf 16443449541)) (node (lf 1711436586065756268) (lf 6936768493214165762080) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214731791) (lf 12080021532) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289750265880) (lf 15033368672) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101321435) (lf 6051198665889813790732) (lf 15101321435) (lf 15101321435)) (node (lf 3195173) (lf 999907980068044838) (lf 3195173) (lf 3195173))) (node (node (lf 14563877013) (lf 102258474139692) (lf 14563877013) (lf 14563877013)) (node (lf 1450145) (lf 1022424877082640398) (lf 1450145) (lf 1450145)) (node (lf 66527500755045) (lf 990910674673270796) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 127558248792168) (lf 3391835) (lf 3391835))) (node (node (lf 1368103) (lf 139649654702126) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1044923081460310048) (lf 13758980235) (lf 13758980235)) (node (lf 974947) (lf 990888684977258516) (lf 974947) (lf 974947)) (lf 8053293063))) (node (node (node (lf 204807) (lf 1008926172224684122) (lf 204807) (lf 204807)) (node (lf 3959873587) (lf 1144026463994495052) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713690646) (lf 1044959920737026108) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114783967) (lf 7969840204539308245024) (lf 17114783967) (lf 17114783967))) (node (node (lf 14027071633) (lf 1135009369000722460) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029098) (lf 137999447515168) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321377) (lf 7010483400919983849484) (lf 15101321377) (lf 15101321377)) (node (lf 3473717) (lf 8560226095687728234544) (lf 3473717) (lf 3473717))) (node (node (lf 1279055281669775372) (lf 8053702700) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 125907840311491) (lf 882786897469407252) (lf 125907840311491) (lf 125907840311491)) (node (lf 909421) (lf 6789122473134578204686) (lf 909421) (lf 909421)) (lf 3309929)) (node (node (lf 2751782949) (lf 9371927873127721943092) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 972867686110003236) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056371) (lf 990896381558767636) (lf 2056371) (lf 2056371)) (lf 360455))) (node (node (node (lf 1253521) (lf 15436128358) (lf 1253521) (lf 1253521)) (node (lf 93091568025196665124454420) (lf 14630469710) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 124809469526084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 999917875270189088) (lf 3211529) (lf 3211529))) (node (node (lf 10182836929063844724740) (lf 14630469660) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138551150198964) (lf 747674510601535500) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892579) (lf 990883186882166796) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 8560145037491505184828) (lf 3547567) (lf 3547567))) (node (node (lf 1827007) (lf 16912449580) (lf 1827007) (lf 1827007)) (node (lf 963880284776317062) (lf 1022420479572934678) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958091) (lf 7674674275065304383502) (lf 1958091) (lf 1958091)) (lf 3187075)) (node (node (lf 15637749925) (lf 1008908577555300406) (lf 15637749925) (lf 15637749925)) (node (lf 12396576851988690042896) (lf 1022435873809694758) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443547829) (lf 990883187553255446) (lf 16443547829) (lf 16443547829)) (lf 98965106835508))))) (node (node (node (node (node (lf 90119) (lf 1135006071070359604) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 13690830902) (lf 1400875) (lf 1400875)) (node (lf 1008921229187940496) (lf 1022418282294476848) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147479) (lf 6936804516513626652694) (lf 8121147479) (lf 8121147479))) (node (node (lf 1646761) (lf 1144040758250029158) (lf 1646761) (lf 1646761)) (node (lf 99517816152213) (lf 15435874382) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769369) (lf 120959567421510) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 6789194542823244169252) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 1035951066443415580) (lf 1237015) (lf 1237015)) (node (lf 69823216672815) (lf 846753702403866636) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 7969786150348663422988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293509) (lf 990906279847919676) (lf 3293509) (lf 3293509))) (node (node (lf 53328528777233) (lf 810743594062610478) (lf 53328528777233) (lf 53328528777233)) (node (lf 1646665) (lf 1022435872735952918) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 999903580410855438) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441021))) (node (node (node (lf 1204363) (lf 12483354682) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 983094) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 124809469362224) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543862660726840) (lf 6789140497428692369440) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 79174300680324) (lf 360476) (lf 79174300680324) (lf 79174300680324)) (node (lf 93696104730989123407855654) (lf 8486511200076538052698) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967087323) (lf 127558247841891) (lf 14967087323) (lf 14967087323)) (node (lf 3211543) (lf 8560081975002093977638) (lf 3211543) (lf 3211543))) (node (node (lf 3825410069) (lf 95661135872044) (lf 3825410069) (lf 3825410069)) (node (lf 1564857) (lf 1022405085873045518) (lf 1564857) (lf 1564857)) (node (lf 131407277777095) (lf 7674701295563557027852) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260753) (lf 7969930296323065118788) (lf 3260753) (lf 3260753))) (node (node (lf 55528894341157) (lf 117659421818926) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 882793494539173920) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 999887088138846228) (lf 8523735119) (lf 8523735119)) (lf 98959536390151))) (node (node (node (lf 1105927) (lf 8926462030) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 9371954898024021098554) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443285653) (lf 1022424880169648188) (lf 16443285653) (lf 16443285653)) (node (lf 16980549853) (lf 8560081971703559094304) (lf 16980549853) (lf 16980549853))) (node (node (lf 5435957261) (lf 117653515976732) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 9371981942711529554020) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 7231790286609372577804) (lf 17114587351) (lf 17114587351)) (node (lf 3227943) (lf 7231952435987167510576) (lf 3227943) (lf 3227943))) (node (node (lf 1532051) (lf 138546787041324) (lf 1532051) (lf 1532051)) (node (lf 13356277955) (lf 124809334865934) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 6789068429939049660430) (lf 66527500738633) (lf 66527500738633)) (lf 3318163)) (node (node (lf 88859811120682653817520134) (lf 12080037940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 990893083023835156) (lf 679987) (lf 679987)) (lf 138547525812252))) (node (node (node (lf 598041) (lf 1135026961791287386) (lf 598041) (lf 598041)) (node (lf 12550824083) (lf 125358016593996) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 936853182742134846) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089185) (lf 7305766425083811184672) (lf 2089185) (lf 2089185))) (node (node (lf 3422740499) (lf 639004) (lf 3422740499) (lf 3422740499)) (node (lf 33539064438813) (lf 138001863434308) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101304993) (lf 999887087601975308) (lf 15101304993) (lf 15101304993)) (node (lf 3326265) (lf 999902483717783608) (lf 3326265) (lf 3326265))) (node (node (lf 1826977) (lf 1135024762163740716) (lf 1826977) (lf 1826977)) (node (lf 8412634141899923931268) (lf 120956211978260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 990879888481452046) (lf 909387) (lf 909387)) (lf 3506539)) (node (node (lf 3825541157) (lf 1026919679140855860) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 1044959919126413348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 122060555845652) (lf 2007157) (lf 2007157)) (lf 837765197128482862)))) (node (node (node (node (lf 155659) (lf 102263507337270) (lf 155659) (lf 155659)) (node (lf 3959775267) (lf 1035945568885194806) (lf 3959775267) (lf 3959775267)) (node (lf 1008921229187940496) (lf 1022421580829409328) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 7674692293861860409366) (lf 8523800631) (lf 8523800631))) (node (node (lf 9597722763) (lf 16912539772) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 17046683726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987383320) (lf 1022435876628267088) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293453) (lf 6936804524210208047140) (lf 3293453) (lf 3293453))) (node (node (lf 10256777027746147745798) (lf 1144037459110920220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325179) (lf 1022424876948422668) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644005) (lf 6936804511016068513804) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227975) (lf 122060556173372) (lf 3227975) (lf 3227975))) (node (node (lf 10625756950164750401552) (lf 981880382318624814) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028807) (lf 1044959918186889238) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 5903633724897170210836) (lf 7315693613) (lf 7315693613)) (lf 3359103))) (node (node (node (lf 1597587) (lf 1008918475643289676) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 139646433427510) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352149) (lf 1022421581366280248) (lf 14564352149) (lf 14564352149)) (node (lf 1007707) (lf 7969732118148251156512) (lf 1007707) (lf 1007707))) (node (node (lf 9961448974183116652550) (lf 1008901980485435420) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524279136309) (lf 125358956118106) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853197) (lf 6493893502061884063756) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 8560118003799113007142) (lf 3391773) (lf 3391773))) (node (node (lf 5973155865) (lf 1144009971319816236) (lf 5973155865) (lf 5973155865)) (node (lf 12685090977) (lf 1022413881966198798) (lf 12685090977) (lf 12685090977)) (node (lf 128108608413863) (lf 7969876222341210996748) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178841) (lf 990910678565584966) (lf 3178841) (lf 3178841))) (node (node (lf 99517145063587) (lf 9298167915131978907694) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638143177) (lf 1022431475360464928) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 8560027921910960783380) (lf 16040911023) (lf 16040911023)) (lf 123151744991239))) (node (node (node (lf 581639) (lf 1026938371710943318) (lf 581639) (lf 581639)) (node (lf 1369121227708629008) (lf 138550948364346) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1098997070428668052) (lf 972880880249536572) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980353213) (lf 7674674284960909033504) (lf 16980353213) (lf 16980353213))) (node (node (lf 9731956877) (lf 8053506076) (lf 9731956877) (lf 9731956877)) (node (lf 11585104750433446281258) (lf 15436021862) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 193520556769360) (lf 8559955859918876213260) (lf 193520556769360) (lf 193520556769360)) (node (lf 3506477) (lf 999902483180912688) (lf 3506477) (lf 3506477))) (node (node (lf 1794235) (lf 12482723884) (lf 1794235) (lf 1794235)) (node (lf 8338874188302428700867) (lf 1022405086275698708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659657) (lf 990873291411587086) (lf 128108608659657) (lf 128108608659657)) (lf 3514795)) (node (node (lf 127005338427555) (lf 9371864822732938641460) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849541) (lf 1022421580024102948) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 7674692292762348781588) (lf 2007267) (lf 2007267)) (lf 98964972404780))) (node (node (node (lf 1253511) (lf 1135030260326170720) (lf 1253511) (lf 1253511)) (node (lf 33538930286629) (lf 139651667968076) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 891820485003231300) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 8560145022098342395936) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 1035945568885194780) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810925) (lf 1022398488668962828) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101206689) (lf 7231862344203410636812) (lf 15101206689) (lf 15101206689)) (node (lf 3473723) (lf 7969876246530466807864) (lf 3473723) (lf 3473723))) (node (node (lf 14966595727) (lf 15033172012) (lf 14966595727) (lf 14966595727)) (node (lf 98530627489893313900199942) (lf 720658410395402262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 7969741115451901263886) (lf 614443) (lf 614443)) (lf 3359091)) (node (node (lf 7046897705) (lf 12080578612) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 846767996055027750) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 7969714098252183502870) (lf 8389566565) (lf 8389566565)) (lf 11678048302)))) (node (node (node (node (lf 548883) (lf 8926462006) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 15033172022) (lf 12550758563) (lf 12550758563)) (node (lf 6107586627) (lf 936845486160740400) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 7969876227838769135638) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400971) (lf 138547391594616) (lf 1400971) (lf 1400971)) (node (lf 9002857884217955877012) (lf 9298167937122211463254) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 120960775381080) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293455) (lf 8560118002699601379364) (lf 3293455) (lf 3293455))) (node (node (lf 14429642899) (lf 126451891093532) (lf 14429642899) (lf 14429642899)) (node (lf 12819325103) (lf 972854491970469900) (lf 12819325103) (lf 12819325103)) (node (lf 8707908163813707907236) (lf 7969822179145682452492) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375437) (lf 999907981678657598) (lf 3375437) (lf 3375437))) (node (node (lf 2617548835) (lf 95665565122606) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 1022408385615937568) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 6051252713483388846100) (lf 16980484325) (lf 16980484325)) (lf 3473791))) (node (node (node (lf 106501) (lf 117656804573262) (lf 106501) (lf 106501)) (node (lf 97318524510375) (lf 1008908577555464250) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832836805) (lf 1022431476971077688) (lf 14832836805) (lf 14832836805)) (node (lf 2056411) (lf 990883188224344096) (lf 2056411) (lf 2056411))) (node (node (lf 783705509597364358) (lf 1008905279020367900) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11511025036863824265240) (lf 139652607492186) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353229) (lf 7969633027961332547596) (lf 16980353229) (lf 16980353229)) (node (lf 3244321) (lf 7674701309857208188966) (lf 3244321) (lf 3244321))) (node (node (lf 14563877015) (lf 12080021548) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 855762001170251790) (lf 12416589985) (lf 12416589985)) (node (lf 9076843046387410583718) (lf 7969930265536739541004) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293529) (lf 122060556337232) (lf 3293529) (lf 3293529))) (node (node (lf 8412526037914533249156) (lf 126455514972206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 124809335013408) (lf 6107553867) (lf 6107553867)) (node (lf 958563) (lf 7010555462912068419604) (lf 958563) (lf 958563)) (lf 126452897726492))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 981896874993238092) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 122058407960636) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 7010609512704666730528) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715085) (lf 981886979388424220) (lf 10805715085) (lf 10805715085)) (node (lf 12685107371) (lf 17046683768) (lf 12685107371) (lf 12685107371)) (node (lf 123710025212065) (lf 6493974566855176880140) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260721) (lf 7674737344151785357360) (lf 3260721) (lf 3260721))) (node (node (lf 33537319477261) (lf 117653516173356) (lf 33537319477261) (lf 33537319477261)) (node (lf 11953940561512800755716) (lf 846758100450377748) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1049465172316979368) (lf 999881590177972238) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408231)) (node (node (lf 1035923583082487942) (lf 9298122882434240004148) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960662733) (lf 1022425978070679588) (lf 130306960662733) (lf 130306960662733)) (node (lf 2023635) (lf 8560136008302017871892) (lf 2023635) (lf 2023635)) (lf 119855693643820))) (node (node (node (lf 1253509) (lf 125353252028516) (lf 1253509) (lf 1253509)) (node (lf 64324987297813) (lf 117655797940302) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 1022435875822960708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 990906277968871456) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 1008926169741606940) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 1022405085738827788) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 6936723446222775697420) (lf 811075) (lf 811075)) (node (lf 3244351) (lf 122060556140600) (lf 3244351) (lf 3244351))) (node (node (lf 1826967) (lf 15435874348) (lf 1826967) (lf 1826967)) (node (lf 118210990497987) (lf 792716004433461270) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941707) (lf 7305703364793423233038) (lf 1941707) (lf 1941707)) (lf 3408249)) (node (node (lf 15637749927) (lf 918836583665713206) (lf 15637749927) (lf 15637749927)) (node (lf 53331750395977) (lf 1022424878693253158) (lf 53331750395977) (lf 53331750395977)) (node (lf 2072821) (lf 7305658333195195957270) (lf 2072821) (lf 2072821)) (lf 98959670804485)))) (node (node (node (node (lf 1335429) (lf 102263507501114) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 1144039658134208566) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 1022435874480783408) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164312) (lf 999913476552523798) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 80999653353768227677749252) (lf 5234851868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638441930775) (lf 14362280022) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558312547387064394) (lf 14899970147) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3277077) (lf 7674701308757696561188) (lf 3277077) (lf 3277077))) (node (node (lf 2214797335) (lf 17046683676) (lf 2214797335) (lf 2214797335)) (node (lf 12819341489) (lf 124809469067276) (lf 12819341489) (lf 12819341489)) (node (lf 108203214782563847118798918) (lf 7969840193544191967244) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359055) (lf 990910678028714046) (lf 3359055) (lf 3359055))) (node (node (lf 11476983971) (lf 102266258800686) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 846764697520144416) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 7010483405318030360596) (lf 1957999) (lf 1957999)) (lf 125353386082309))) (node (node (node (lf 1155205) (lf 638981) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715651750) (lf 9371909862027747311674) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564237461) (lf 124809469427768) (lf 14564237461) (lf 14564237461)) (node (lf 14020088513050675347516) (lf 7010555469509138186272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288473615) (lf 98964099989532) (lf 3288473615) (lf 3288473615)) (node (lf 11511308765289616048152) (lf 138553498501216) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321431) (lf 6493920523659648335884) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 990906278371524646) (lf 3227941) (lf 3227941))) (node (node (lf 12416458905) (lf 119852807667756) (lf 12416458905) (lf 12416458905)) (node (lf 855787295642878112) (lf 1022425976594284558) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 57731273498697) (lf 122060555780108) (lf 57731273498697) (lf 57731273498697)) (lf 3440987)) (node (node (lf 30239724216359) (lf 1135002771931463726) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504387) (lf 1044959918857977888) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 8560081965106489327636) (lf 974931) (lf 974931)) (lf 9060679708))) (node (node (node (lf 598023) (lf 1026940570734198874) (lf 598023) (lf 598023)) (node (lf 12550840499) (lf 117661435084876) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 882809987213590590) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114718431) (lf 990895282852429856) (lf 17114718431) (lf 17114718431))) (node (node (lf 14027202705) (lf 1144016568389681180) (lf 14027202705) (lf 14027202705)) (node (lf 1548349) (lf 137999715950628) (lf 1548349) (lf 1548349)) (node (lf 123709890961617) (lf 7305631306099873546252) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 990910677089189936) (lf 3424567) (lf 3424567))) (node (node (lf 1279055281468375052) (lf 138546787237932) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 15369543875) (lf 1022424877485293588) (lf 15369543875) (lf 15369543875)) (node (lf 893003) (lf 7010483402019495477262) (lf 893003) (lf 893003)) (lf 3342697)) (node (node (lf 3288670247) (lf 123157382692916) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1022435873675477028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 8560145015501272629268) (lf 1859795) (lf 1859795)) (lf 1105964))) (node (node (node (lf 1384593) (lf 15436144742) (lf 1384593) (lf 1384593)) (node (lf 101716973740197) (lf 1144034160575987790) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1044942872669610052) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 8560262115688654241824) (lf 3227913) (lf 3227913))) (node (node (lf 10182836931263069331460) (lf 119854821228572) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564735) (lf 1022408384273760268) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 6789194529629104635916) (lf 1859779) (lf 1859779)) (node (lf 3178821) (lf 7674728343549600366652) (lf 3178821) (lf 3178821))) (node (node (lf 12819030159) (lf 17046683692) (lf 12819030159) (lf 12819030159)) (node (lf 1035937878814244998) (lf 882787996981035030) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 7010609502809062080526) (lf 1958059) (lf 1958059)) (lf 3219847)) (node (node (lf 12416589993) (lf 12482723894) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632368042000) (lf 120957419937830) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007221) (lf 8560036930209727168534) (lf 2007221) (lf 2007221)) (lf 981883683739484212))))))
set_option maxRecDepth 524288 in
private def p24465 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dec3c35017826a022211cc23903a540562308467030140260c6900909191a963be86a4a0270fac22b88368d371dfc34d501192760b944a8500f8d1219f2806c6b7031d402e072810e8dbf1dec36f47718ef61dc42e447338ee61cca348c77d0d21402639987730d6d1cb630884590e5a147a344c77f0d111f3e17482e50f9d401e06e8088a00b1af433e5003891e1a0603586810e693ffe7ff867ea0031ccc7ffc7730e493ff602882468d7f1dcc35f4ffb828602227fcc121025e116a229c1e50351112e22585d108a53fde1a6834708913fd637986fd0e893ec631883030e991cae3bd872a9e7f107479f4f458c623d123c7c6fd0de51d6e3b6875a8caf18c41818fb08b831e3c374862d0cae17041644ff39e821e027a7c6311e9d1d2e31884a28e331c643c2874a9f6713d47d94ff18c16168432a4f778c7a3dda7bac595013a3dd27f7c3a90111127e209849e9fdb1ae47f5c68100d53fa60fe85588e6f1cdc372c7470dc93f86209845a9e9b12447f047838a5e155a33cc6790ca91d963b285708ce719cc3c146798c5e1e3c3c986790ce61e0439e8f4c9fcf084c2c34fe58c7a1e2c3a18f769fc70d941ef4fe1883611da7e1c7910e753dde31784a30942159c7e1465b8c5a196a38fcf770e3d1d3630786588c7b18ac3c787930cf219cc3c0873d0c7919de33b874c9f4701ac7d182be8c7b128c250855f0b7218f27efc5f708993f5e2c98fd70ca9107e20f8421006511ee31c831b0cc511d623d85d708e93f762d4862d0c1e0c1c32b4fdb8c5a182c2d086569fb308042ab452389ea148a7ebcfb50c853f560fb81f10a293f4e27e850103a53f463b186548ec319e43b085708c8b19147e7c5710f021e443b047438cee1d0a7e6c5911f9718b47e4863d1edb1e0433c873b0f1e3db27e4c3b70b4e18b42da85b90caa102c24f4fc78f0a1cf21dec3bd077200ca7e2c6550817102c39e47598eb21e527e1c5bf0ca93f0627f850100653efe30686548e371db438d4e9183de07a47484fbd8c5a195a7ddc4fb0bea165c28a4fb9834207627dbc21304853ed67d4878e8eb31dec3ac4fb386da148a396c75b0eda1cb27d8c25d05913ebe106825d05a13eb6315863c8e2f15ec2b987168cab18b432a47178bea14521e4c49f07921cec3c887169f571cec7d4c7910f013e9e0e885af03a93e9602a81d10b5e3dca7d1c6e30d031dac3404fa1868e0dfa14cc04303e206640db428f851e174c14c4f9f80aa07cc11c81d09f3b1a6c3bf86b481df030c0c440ed81de03b42f24f9b84be0b727ccc39f08113e5e2ec85e308e5117e22f84630bc93e567ca8e7f073239d27cac39b072e39e27c9c041027602227c8c4fd0a62161a7c7c19903693e362ff82929f13015c7c44f8b975a0e2c5d74f8986960df27c3c143075e3e1602a81f501113e0e07581049f0307ac15b446d81d604ec082446988da11a42f24f7f80ae0e8c0444f7d89fa18d430b85e49ef703ac14581049ef30eb42ac40a7807e029a35ec77f0d793dce0f8805503320752000c013000e0004035836f0cf61c2e3be870a880310040444f6b8cf21e043224f678c561ba437886790cee1e043a18f4d8942128c2dc855f0c893d1616785c709491bae1d6808887db2454569862d07da0bfc510860f0cb21e4c33986eb061a292c12e8311136e25dc10682e705913d0e0a4814d00653d063c886e887db3d0455883ed15a519d6316825d0c1e0b447b0865687db24541f68675029e292c7a284b315a20bac7a14f45829e292c7b98f208ceb053c52586370c5a129c7b5878f0f2619e433987810dd63d34568859b0cea3d9c328467585be0bec4bb89eb0416096c16743ed950e169c2658a69080a0fc41d98f4502ee129c7b584c31c3a1e3c3cb8a9d0cf219d43a48721099e115c1f64f4594d20fc479b84b11e893dde3c887489e8b169c3168ad11e9a3d143c18655081719cc3c94405880a02042054f7587e20ecc1e44f678c5a1e047a685f715a13be677c8d1b078e3bea7aec3f109a53d0656989151e82292c7ae82e712ed3d76316897704162b3c3018f5b1e9e28827adc62d0dd61bc433986770f261d0c32a856709453d1e2ca8f5a9e873dcc7ae4f4195a63d0433c87811e863d9c568450b89e617cc2c7850a9e870bdc1868f431e8d3dce1818a209e831e3c7a04f7184be0a5a289c4fb0a253dbe35487730d253db631685a7076e19542df849e9ed718b42618a9d150e18342d386549ed33d2c3a44f678c5a3d367a689769ecb13ec1b2851a9ec717c42c982ef0c7d3d763168f5d0cf21e0432085b50b7619641658f618f263d7e3c286ea9ebb18b4374878f0596170432c4f5b813a089a285c1a70a153d661f884ce9eaf0ea42ac4f558c5a1cec39e86790ce61e043c9863d0aba19527a0c62d1e813d1e31c8f4705b93d0e31c85d31e8629a42cd84b70ca13d4e31685a90412195c3b1c5710f261e143b14f518bd2164431f4f4f84ba0b3a7a5c7910f1d3d1e4bb862f1e8e2b447a687810cf21cec7a584a29e9b164c32182f312293d2e1db8a869e8f18e42bc862f1e8e128c1da8a69096e3d262fb86509e8f084c4db873d0ce61e4c7a3866515a53d1e2d486551e8b180c5674f4395a60ed43178f410f2619cc39e84a29e83288430786550b4e2a1a79fc4b10951154e1d9836d07d915462a880870aa5) (q (ReplayFast.packedGroup 6 0x1292861c59114c943062d89088a17f164c7d650bd8c26182456750bb8b5226da853c30b214d42e6307860915ad42de2d489a4a16b17c483650b38b2625523acc7591f5142c630d8534a15f0e647ff476f8b561dba856c3b7076a2962855c3b7094542a632082f312dd429e109906ea14b0bc42f88640a147032c7f6cfed0311428633f8692a13f17a481b509d84ba0b2a84dd09b13e20b8c527509b85e20bac4e4509983ea075a84bc4a3076e2a2a84ad09505e20bb44be509593e20bcc49b509381020d9a848c41b0899423e7d584a2a11b097c149508b8652198a844c3130cc5421e2af8faca10b082c12d82cea107082c16650819ed2134283fc25f0bc93ffe7ff83fca0fb180c2f48f54a0f7180c50590798b4e0edc32a9075a0ea1e4a83bc58b0bde3eb283acfc7094541ce10b8219083d024e04980a6895b0eec25650718f160576358815ca0df0bd47cd50658616411a7aacf55094a157c2b39064a0db3d547bb506b9e9612942b38654a0d300a413450678e861282832c6550f2619cc7d6503f877616641b2903f09b20f7a831c41d089141867da863ea0bf06740d9505d868e0df2819c4af083a40fc8198365075e126c09e84509f5f40dc1f88faf0f15416e20d8448a0b307dc0e8505786a61bec03550558e9e1dd281ec5972079414e3398776a0a30ecc322455584061552827c5eb0a7a1882826c2030ab1412e22c872b0e7d412609d8104a08f084c16e50338b3240ca822c4fb06ca113c821c0ed0209410633e86d9049940fe20e84af06ca112281ec5f50a253f8e25a8365083612442fd844884a716647f1425184a60944044503b895e1074254503984b60b4281bc5911f5940d62cc85fb20670d94289455387e2154a80cc5e90b223dec7d58faca0173fcc1664fd78e421d027d7c677099d3dee2098f45876a1292256c4ad09511916315820d05d619126efc3b709491e461da84a28f0b19f436c824e8eff12ec3bec42309511dee241861e8ef308341684773840215623b7c2090e8d1db61a38380814b00dc05243c98c5e0f223b5c62b1fad1cb627a872c8ed30ed47a24675860619d22a9c5a30aa51d9e025900a8ecb13d480c423980aa08e23afc62d1bbd127e317849e88a700ec229475d86023eba3a6c62d0e991d5609d8f7a859b18c4166450789e6141a07cc03901f1147e27a851e835700ec0d541ad807606b20d4c03b03510d4e01e835286ab00f41aa40a3806e028a04fc037013d028601b80a08223012c088410f8096043a089c04b02250436025810c81fb00e407e40af809202ba059c049016502c602480b0838b01340e241c7809a071a0e1c04d038503fe01c80fe86af00f41ab40fb807203ea1b8c04f06e10dce027837286df013c1b74375809e0dd232cc62d0cb1148627a85208d5f1e1435745c98f2217223a7c7910ea91c163b587048d931dac364468d8ed61a3236bc76b0dad1a563b586948e4f1dac39347118ed61c4200cc77300311c0e3b987028d8f1dcc36346a98ee61aa234ec7730d391c3e3b9870e8e3b1d3c38e46b18e9e1ac23a3c76d0ec91c263bd87788db71dec36d46fb8df61c2239cc6fb0ebd1ca637d87388e2b1bec39447018df61c5237ec7470eb91b663a386d88d971d1c36546c18e8e1b02337c77f0cdd1bd63bf87008cdb1df433646c38efa1bd2342c77d0d8517263b785c88ae31da42b846838ece15c2035c68500d519f6341806a8cf719f403546718cf601aa00cc671003119be33780188de71bcc37e879b1f791cf63c987850e7a1292164c63105910b4631882d0859718c416542cf8c620b3a321c62b0c853d463158f50894718bc25144a18c5e1282252c62f094914262798508a053015c814502389fe408a7dcc0551f713e960f88fa49f4f01547d3503181b2029a7a4c6331e913f5627d8fd49f43015c7d0502f8b4e3efa7cdc6391f353e3e0f88f8e88db01042364f8380823e0a7bcc2031ef140b604880a683a301540e841d380aa074a0eac05503a9076602a81d88703015c1c0438580ae0e121bfc05706fd0df602b837c8707015c1c146638c6a198a0ebc05503ad06d602181b4895318dc2544f3f8c6e3cfa055c03f0155068e28081a2869f13fc1a741058082041205bc051016d14e627e85388233014c08c40a9807e02a2056c03f0159145627d85148a3313ec28c453789fa14da29ac4fd0a6914ce27e85328367010c0d941bb808606ea0dbc043036d06e602181b886cf01141b342dd8c720b727b1c62b1ec5145e27d85168a3713ec28d46518c6619427e9c0551fa519b63368018869b0e0427f834d0bc940ae2c18219042e1794212c425084e00ca814c34b06fd409e02880550481409602b84749bbb106c2274d2b9a5637740a98e6ca0470e841d3834e9e2f379c0a98d3e9b0f361c78d83eb1e2d357e7338d5f07d639a2374c62b0dd13ea627a85a50c263ea22e0c3050b813ea60e085208b8316a431585c09ed717bc2c5863f8c5618fa366c76d0d99190631586409bbf104c25045c18c7e3ea42e047218eda1c82696cddf1a5a054c73746e99ed61ba2810c2690bc9407e318820d06020b223a9c2790ea61db436e501d83ba3012807d00f00d50296035900f01491cee39d87910e92133a80dc76d0ea540662d0851e8cff1dcc33f806a9fff3ffc035500580d640140d447518ea2) (ReplayFast.packedGroup 6 0x14a62948558a477050c162470d86e61c341aa52398a5e075291bc0d7246b0f74054523387aa101a918c203011148be1d0837ca45b03c408c4f7f83fa3dfa891c04f224548ae00e8023011148a60ce8268a44f006c0108088a44b0d241b35223809e0d0c82b5221851211b290fc039031e1ad435b869b0cfe002407d4737891e1cdc15f521d846a02ba90dc1f1230148661f580b0a40300e49005217819e029a90ac41b08f9447e1d5911e8e1b1bd4386422988ae043a051c21f014508961128561045144461d49110a427143c14c52118dca0ada907c6cb038d438601d812300960e6c870471183ce0a7c15b436f8e223fac002836ea30f03248c34f9d83163e7407d505d873a4172375c0df0dd5483622b8b8e857304ac15c520b812a3f028c8d1e523212d665ac8bc9185a09d45aa5209817a2d02903c11d01ca04328f5c4fb13c9479e8f38c810722325280ed1eb203a2f9a902c27521dd480e096812516c948067f5869f01f53e8e0ab8b21161e2c64576839b03de3e8a8ffcc2d02ae2c127d1c03d0c3a012405e8fa2a3fb3fac30e86e3057d43ee27d850121f547ee06680bf168147e625b8366a3ef18744f74b59a3ee2d641378b50a3ef09c41398bcca3eb2fc41388b52a3e7138c89551f1989a133462851ef89fa13ec2a851ed87b202a28f5c1e903c62f0a8f4c03d00762f4a8f3c399072a31ca802c1972009242e06180cb1629241e483890aa21b19fc33d868b0d3644328eed1dd1612054c5ac51dd82aa47728f2c02100da02a2145c28b2339478e64a84cd1939478602680491655477e04780b6a3bb055c57751dba3b630a40ef8c04a3b707b40f18beaa35f0e848d751d99776475e64984cd193547565b284cd16c52d365b084571699474e08f8125170e46245b251b9a372246a8e8c53d13d5473e39a848ea39b3e0c0379192a31304c48c451cb8d2202ba8cec4fb0a024672483c4fb09fa241c29e8904a3932aec55cc53d1571471e61b8c33078e2c128e2c5031751470e08f810ea383013c0258b82a37f03243c251bd804e04128ddc5d50bbe13f427f837f08f146e627d84fd122a14f448851b79922133464c51b589f614040fe81b6a367104c25051b18dfa19f28d7c4fd09fe11841c051ad87a246ae1d28366a3530a845b851938082464a8d3cbe716da09cc620435780d61bec1ab51a5963a054c5b451a3976e2c740a9917916d144ae06d912aa30f19fc8c351a181b6101a8cfc6850ce146760fd81b6a33704940f19136a33317cc2818278a32f2e745c98273169d46566458c9b08ae2e328c9c0eb232302447e0518f875a037c206518d8bea19423c1c3a30f051a0634084889f0319f43728f80a31715cc2bc8242a21704dc885518981d204123c1c1f70f051c1630e850310f111c6006805d00be12241aa87050e6911ae23584710bc9461e35b818ca30b07d40ea518381d204c408c5181833206ca751c2351d4545fe0f982010a6d43e620990f8842f099410b82dca2fb14e482c8532a2f7146c0fe8512a2f304f47c151779a463a7410f8ecea28f180c8a384d0a29345243ba5175877612a28b9c4fd0c36434a8b8c44f07ba1132869c41b21a53d5630684131ea945be8308654a2db104c7d5cfad1f56377a8b5c607090645a67d69167a0a6187a8b2c4c10cc51d3e3a78780a01b19fc8065163896e3d228b0c4b11e91457e3c08f41059d3d962fd8f64895b12ec256515d8d16027a82ac6890da5147e30f90550a3d456e7de8569059106ee0fe81baa2b30ea41b351579bbe1d0c3c58642a2ab3eac250472d86da1cb28a9c53b206945463018654a29f1764148514d897611ca8a5c2eb0c8545267a58654a28f3da432a514586d20d3a8a1c36508a140ae31c902aa2830fb455d41cf839e44fe2d7823ea27744ec338513d81ca03f21f4c5730afa0f8a1f0c3e90aee0f8209ac13503ea0b1289dc6a50219143628683d306cd44e6293837ea26f030c01b804b01ca19ec89ac69b2267054c07d45fd8bfa146a887c3a3221d44c638086ac8db316b4331424b8cfa1b64125511ba2361aea897c083093544b606f840ea2570f64207512981b61032893c10d002a070a81dc3bb20754496043807f0819448e1c7867ea24317e4328443d8252039422b8110885b10b421e85e4a23f13a4207511d81e6024416a8150a2371a140e2511989d2126a88bc69d0d25445607280faa22707c40e851118a22156a887c52f06fd1a3e033806500d206a436086a10d1e443607c800f013d437603380650022005486e510b88ce046286ec09f21ba03ea884c46f06f9441e0e386850d7544161508197038d440e274840ca203023405950ff80fa126a87ecfbd1ec20b2287dc1f9036d3fbe0228feea1f3181c2418458a1ef17fc20f844ea1eb0e5c64a50f3990a2ff428e8c9c8a9b19f437e854c9dbf391476f84cd1db143c621284768edb0e743b650ef832e06a2876cb6d04ea2f9a875c2f321d3164c32150e781ae02b2872c0cf0159438e1f88a5ea1c307a47f550df8bd2190286ec68d0d3d0f2e1da83ca935b16a44d650db93be2ae40d3896ea1b3180c32c50d78b22190a154c2590551435651c83f11469434e2ff85e4a1a30ebc2ad50cf834e17cc28450cd834e09e2859c5912165432e4e683f113a540ae12f902b1f35432630d85e4a18f17f428950c58ad6))) (q (ReplayFast.packedGroup 6 0x3cc134531585d2195a942c57d07cd42762f692849ec342747b088fd262a25b298bc3f114f94276181860905a309747ad82d09ec319a484e83030c12458c2588f490aee3cfc7b0820b12aa25bc0be840512b60fc478c531585ce1e6a96cc3f1139949ee1d384508ad34b6497d42d185a215a42b7927aa627040c044531186a21142284c5eb0b1a1422987d30f126e0b8c453530f85c20b9c45e530d8c363e82985c311047d49f620d849108ea11dc2e5861b1f42113a32bc6090bd2195a88dc197223606b23cdd27d0f1e1e6c7d853099f7a169c546509d85be0c0c7d887931ebe427297dc5a71f7945160ba847c8caf0974181855d0c7e195c984415d82ba1bc287bc07f21ed43261a89144820f041c30d84769e87108c31b861b21923d0c23952eb80fa4bea805c2eb20164baa154c2af05514c262ae90608caf1e042b48f410cad432627e90c8a60f1e4c3399076a60b097416846e98dd20b22981c6db04f111ee2bf847a85830b040da530180fa09527a1c26106f63d0a864c42321914bfe173927c9ec30c0c12e8f610cb14bf6105927ea5f704540c892d68de71bcc16852f985de41823b0c20d0ec143163c387810ee23f0c86252ad8c62082c7df44b3877612cc3be4fbf87664ab27b0cf6105a1102e3af840b1f7d4bde92e8150a5b718bc32a879525b61e4a97ac25b04f94bce19a8bb0a5bb166c96e50fd860a16a410690fca5e31dc439f84a4a2cb45942be924e8ec316ac1d98760a57b0edc95e435d86ba0d3a977c5a70ca94ae627a92b88b830ba410585930b814bb612d820d059d3e060f58f80a5d70bac320529d83664a6c94e52e983e60952973c5cf09f63e3c14852e5a50e3462971c6190bc94b860218041052d16c62d891658c3245923b1c5a10ec54b7e0e08522a5bb12cc32852db8ee23f1c86252d98816377a96bc181012a02da96ac5d108f93f9e31a85b11fcd11ee30c84c708f54b4e952917ca5a325d429e8976a59f16b429950898c3216c484452cd8b2e146a965c4c70cc542262639088a5930114021851a9bb718642394d299a5239ac0a98ddaa58f0eec1f252c589ea168c1db8746a5870e6c92552c18b320f8a95fc3b30e8d41462c885ab20a14af62d58746a577015402b85388d93070c36486aa8a2f166428b5021805e00c481052b98b461d8295bc03106ba4a5272cc09102a1373672c81531b994ad604280830ab54ace1df8f428ad712942b58770a563041c23e52af8b5a185c29a40a981b202a26e9cdd31a42054c72f52ad8b2a1d1a955c1591cbd0f0e1a483c2a5532b54565853d15a1333e0aa8157199d4a9e18b92909eaf186c7ab52a580ae0dec01952a381b640b204cc09901220f92950c05300a2060294fc3a30e2d496692c921b0a5a145294ec5590a291c5e8bd85590a2514a690d85290e2d4a6e94a8087075206cc28a529987c20f9402283bca52f14547ab851aa52b146c8bd81b28ae30ed42b887470f1e1d043b452939f7e104c39e514f8b96453a948c2131f3510a62c585ef0a110efe21483bf0951423e1da908f20ed10062018400a51f3d7c168528d8a7a3ea2945c3a306f912b621184aca51302741768ceca50f02440555061a0c23ef2942c2af0c12188290fc125243d1cde0978736a08b17ec82247638c5a1d8a803c4e3200d48460f39210a26b049489a4f9d824a3e72911c38924450dbe027836e869b015c1a643c9876a0f2293fc60f24fd499e1cd92668e23047c388524d8c06493289bc11f226d40fe25a903ea06717ec819527d84ba49f2932c39b24c9498e09392628267014c09940a3818a028a90cc0c1243114a60fb85288453048c114520583ba48128e9c12d23a5464601f9190a2670494899513d824644f2827c605209d49de30b9276a4d307f4934450d875a14322fcc2f90bf10076080801ca22307f48885283840648ea91cc1f7247143be0ee90eea2730e8c89c5109873e4422880c0bb22014a060fc81b48ecf04743b347658c161d9211cc1f304711d76318875c8eab01043aa51cb817e09348e586d0a42f023c90b51df819e477a36cc6170db1458e2cd9162a0530e7c8144fa583323e927d0c39d1f413e3e0218f8ea4ff0c0c3798656a4fb082c18182c88ec713d43b18fdaa4af098c92b4dc182a6370293dc4a324f3102c7de455d8aba158487e5277898e1b6293aca29149e0c044dd4ffb83fe3fea939c1f9036549c6100855aa4df036c056526d8c3614da935c04b024619fa863c1b3218e06d2934c511036d499e0f7812f0cfd4996097861d091d1c0e01e87030cfe00341a950dd81b240b2347d0dd0d1d498e13980fea4c3036c1ec80aca4bf035405b46eb84021baa92ec099012e161a92dc0dd081d49667ea81d4a4af098401951138332444a92ac0d5080d401e20284b70cd504ce0999006a0ff18e483f50ff873e0dfa122c08121fd08f6122857f047946362cb918c8bf33e6c2fc85790ca1494e19a8292a4a30ba446c524f8846130425440d781ae40b2926c5e922dd1df6261877ca22b047488a524b9fd61cd4246523f805e48fa924c08d24913d962cc8f64a49302ec0505247832e070a922c03d07223faa921c3a101112ae655c9140a483013c80651ed81b647b291fc46706f948f613582b6a1ef01f4162401d804e008c00e802d21ed03d6088913106e503ce07980f50bc9) (q (ReplayFast.packedGroup 6 0x30a28e2c08100fe4e0a8bacc2317c6087c58e515783ce07ac5e3514d86a2113a5adcbcf185e09cc5ad50bd8b9e17841488c4117ce3174137821d127542e60f580c9049d42d61ea836688cf13f427f84670701425e5e1850317ed421623f844ea10712d41b3507da38a2e4a815d1f117413f960fb8fd29f6313ec28092809f33069c4bf4f7f97c6140c63d4f77801e44ca7adc0f124153cce1d5840c9a2b0eb49c14cfb9246244c29e8918980717fc970902a95af030c092815303112b5620d8fde959f104c83e4ac9884645d2559c61908461d7254fc07300de126a545c5a722a129ae2d68617257529361db9292944f010c7bf49b9874248fc885491b99f634540fa81d08ebb014c02b847c8953107425584a90922246c226844b0bf61d724bdd03b1469246e24884ad23123e0c9a5847500fa3e623aec491095a108c9128085073a3e0c8a6844c8e9b0a840e3467580ae490a068c0d1096743dc19f42cb85ee4b742e982dc85570aac5268561029e2aca0aec2e7013a057431e42ab8556158455984b1096629ac33a856115660b2c2658a8b080a0fc42618f3689670aac2b08ab3096619d2155c2ab0e9919d648d8ad50eba1e4c7af86750f2e158455984b105562b5c3189163231a29ac564897b09e6082c98a8a8a92371d743c9867318051d761558ad7153e40bc545474da6260b2a390c4cb07e2101479942ab8ac22acc2628a8b05562a7c996872085571d344dc8a8b0b561864513825d06021d7437786ed0eb61b7c99685611566108c56790bd03820aaa3a6ca8b0ac22acc2629089063a2a7c36c872192362b3c3908a8b0ac22acc16584cb207629ac20283f11e6e12c43a68ad48e430b2c2b08ab30f121c842a9938c8ac315843328ad5212e1d0c3c5891b27120bcc4bd4c0392361d3617593888ac32b5c3a68f7715aa15845268ad71fca128433a85bf1eb51d362b08a4d15ae1d0c3cc8fb1144d19d616f82fb12f642144f7463d85ce420a2b0c67515ae1d343c98fc70ce6158431e8fe515a918f633a8ad70c7a1d3233acad70cea26e41838a268ceb2b5c33a8a272172429c4f790b515aa300c3c98fc71fcb128c1da916314d5300e9cb8ad68ceb0bdc2b08fe515a915a631791570b864af22b0c2df05ee0bd456a89ef12f6164c2f8863e859b14040ec8c0285972af448d9391271e15a452682eb05960c0c51342cb8ad2293433a87450e861e3c3c582cd059615849c046758cea425c559539b8de24e663a187908cf33f0c2e18dde8ad34e4451385690cd22b5430786751566246c33c8a8aa72f4bbc5454569a72215a49c753938b264be22b4c9b9144e0c1c307867515664e4c2dc856915154e4e4dc9393144d4e562c982f30c7d4e4e7ee87930ce642fc4bd53918cce2b5a9c7c66915a919d60a78a4d0cea289a9c6d03b14d519d63338ad71516169c33a820b12f54e269c486428cf3169c85389ef05e219e29c5c1531a354e262c9897a8e9b1d345135387873e0e027d9c6111f653f3e279858b1f9e3daa9c2c7810c854e0e27e84fb0aad456e307915a8de30ba42c9820b0de21e2c2ddc63f0b760b3a9c0c5bb0c7d4dfe29c853506964a2a9bec5ff222607440fa8290a6f707f40da5071a0e23d8a9bcc1a7179d4d7617b91629f67168c7d9515fa2be18fa898c0950301441e2ff804300820a5214dcf8f0a724d7429a405d88b23f841b8829b2262043200cc69d0032017407c50ef832e441c8775377859e4dd62e384a0a6e73fcc7b553718c0e0db42d1851ea6df0694214477b8c0e1dea3b0c6310ec11d462c587510a0d125e25f85d10b96125c08a8476a6db14ec1b492ce8ecb14f43b2451f8a7a147a9b5cf4b1fb94da62d393070ca941ae7e1906aa6cf293c9b2c657145145362e885cb2299251e1738946a6c7195c46852b1a50e3482291c4c521810aae29182ab06d24ac29b0c0df08114d7e2c58faaa6bb0e8c0fe855aa6b70c3c837857f0cc549e693c875ea6b30c4c2d8506d8bd241b2918c3ad24610f262ca809d07914d5e262903a8953107425584a8a6ab0edc2d39292a6a717ec28a5351805200b40a8423783e6067c11b81d0a00b077480251278d521b1c893534f811a02ba9a6c3a7008a01440698ffaa69712ac278934982723e0a972c3c5013a4b929a3c02700fa04123a9c2ed0ea54d162418faea6073d8c17781a726061e1a9a1c4131bbd10a621487518ea241da9a0c35101ee114299fc2e9264a18fa973c3b50e8d446e0ee911aa56f178497352ab82a64aaa81fc599256d40ce81985fb207d4bee30692faa19f163c867513b809a44ea7d1c12b1f454cf603f855a8ea7163c86781a70ea54cee29e8acca6734b5c0698180a66f3c5c74053358756101a967c617259d15b639f87450ee21e3c2b682ce930b0b844c25333833e0762998c4c515694cbe3328aa0a65b0c5436c532b8b364482994cfc7093d4b262cb92c88e331c6426753278cca2472890c2fb22414c967f9901e9e9f082c7a753238cae247a990c30113151d3e83b874f25194c7e18a9276a03f097480f4f3f9e7e15dc7a4531d868e0d9a98ac5a71f7d415682a82489e87130c7a15313899619aa7b0c5ff089211341b093128caf3d8432b82eb262a229a98dc09100654c260cc9268a57f164495f4f618c120c0c7b093090f263d7c48e92ff12f940fe81f903aa633) (ReplayFast.packedGroup 6 0x173c15681971f6207045e9829504e622ea0cbc197025622ca0cbc1971702150c459419780a6065c02080e91f8226844cd8175037a1f9459e80bd11670cf45d447e5811e05a458780c3175106f6029804101d23f0404581e123fe31840de804d0af6160c59e824711661f9485049a185420a745c0817518c1266e27d84fd070e3f641c38c8123ce4c5406f9102832f3ec40cb829d065231824bcc53d19011d561c39315071e070e2338c70832f2d7c09381e117a6065c13981c30d0a1b8415b45438eaa0a840f0804d057a25e45e991e9032e070c34286cb0da2150c4c5c0bd018603244c2cb3d161e304c33ec08f2061150e27d84fd0cfa0e1c4c28c810a86151c50e498584020934609475585421b8435286850eaa005408649798542078427d8501056e09ac0dc46c78d8e05f463e475583c20a840e146c78af6160c36382471016090a363cb3d18c2221404680bb11661a4c363801509fa14040ec8bf712f22e0407282a516be070c0f081dd18661d545e9497982ee31f2442c4fd0a0208ac11a8884916713f428080af243a08ac442c1d917ed20266208be704de31723fac0bd01922cba29fc5a112ed0c5e29e82aa847f13f428087f5047e14fc442880903aa2fcc03c8317138122163fa822b134225e416f89f48a7f1fd4515853f05fe22cc2bd8583037a0a9414e824702e62de211fc7f5134225e4515853f05fe22cc2bd8583058e261444281bd053a08fc1998c2c910b26844bc82c7116614fc51589851012202c2bd87f50b060bfc12182fd05fe0cfc6168169053e2df2404c7f50a7e0bfc2bd8583139608fa3fac501134213ec0dc8a2b0a7e13f40ec87f517862024163830120224a4a3fac501134213ec0dc8a2b0a7e22cc14e8bc9131613f43fa8a2b0a7e266c0e088852579202627e850103b2268427d81b9145614fc4598bed17860a7c5ba8053136a462495e8b5304e620224dad293136a069c4a849cb86662fc24daca49060226d24e0c53f05fe26844e08a2b116613ec27e89cb1496292452989e8931740444c549ed80a2015412349c18af6160c27e8f7321f608fa4d0d1ef116614fc27e850113820764515933b1341270629f82ff116615ec2c185e109fa173c4e09027047e090c7b9930a938314fc17f88b3066627024f4cc41234e0a7c9c449c18af6160c2f085cf256e0a447d8823e92f328ac29f88b309f613f44bc82fb0aa24cec95b89a198820a7460249798a0213ec0dc8a2b0a7e22cc27e85512676310414e8c05101642f43278ca48a7f13ec29f84fd145e154427e853f144a13ec50f853d12f228c4636832126de46a24bcc53f1166178427d857509fa14042e7866912924cec2a88a1b18da0c84194832b235219448e68c5d18522efc0da82930442021c21d8b2123e6478a29fca55066614fa405c4fd0a0207cc0ea4317a57a015418b475792f22e7218bc57b0b060c5c7fe92bc8a7f160c2bd89a114aa47d45ad89a114aa1d5c45992dd26f230bc60789c1179e3a4401d8335174a04ac064853f214e3e6229fc4fb09fa27b44f4880b0a7d4de652a89a125ba0c2c7ccc5830af626848138f9914aa22cc2f085cf05fa4c2e8ff8294a5bb15ec2c184fd1ee60c8411f4b5b8b0615ec4d09027116613f4188823f04863dcc5ad91ff8082140427f809501d600ca8fac321048527062bd8583047e2fcc63649a1a3ea29543ab84fb1342262c8088321179d26863ab892f1f32270427d89b50b1617bc52a82df134147d63ab892f1f32270427d89b50b1617bc52a82df0a0206e44d0c2f513420974374c20b0dd13e6652a82fb1f3140464da81a7125d3e6628084fb037240447cc8bcea0230c8452a4bf389fa14040fb81d48a7f14fc8204a5597e647324fac5e1130a419449788b105da262a4c2d01114aa26144fa51a9916646a28e6c8b309f613f428081b90aa24cec8d4cc6d065242f25f9c757137a173c45985e105223ec427e8f7315fd2fae5ba8b8f0a3a2e0a57fc57b0b064c2a4bcd1a9172d24ee6168b9d02aa47fc8c98b548eaf13f4280822b03b21d5c0e08bf306520cac1908b9717e22fac49d8aff0442055c456493b97e222cc5f685e109f614042e78979158e0a4c0dc893b043a2f0a563d19300da40b24bcc26b239a47d23abc75709fa292c18684fd09f62b1c2c1850120de27b44bc81b926f14a3e2c185e106520ccc16e475789fa2b4c99d820d04ba3ea4947875694a714f452948b3a67622ca4cdc301149607044d048b38662160c193857b0672221c11f833b23de13f46028c5d18522efc63687f5045a266c3f982a5171e03c47e0809125ba22ca921d24311594e268c48b8ea7032fec6415321a6422eb299dc4fb09fa0aac99d8ad2a1eb43d41cd8399191d43d687a8c9ca6970e3c1c68c9ca35b13ec27f91ac97f7325428e8bfaa6432e5c28e8bbea62b0e541cd8c76910f13f42809184903b13f427f837e8feb207444381c10fe94b760ab8b20a0fb41f45df52bd828e052c7e052bb825a40327cccacd1f3227ca949d3211395490e9218a5505e6237a921c2e905ce249291fc3af040308049c14bdb97b62bec1e38bd2a44b2e6c10e8ba0a023404417782e91395414e27d84fd0406414a8b8d17106cd31365848c47078e3132829c3a90aad413e829904ea4172bdc5cd821f1725074e0fb81d2a3e30ebc9c150bda17a)))) (q (q (ReplayFast.packedGroup 6 0x17bc3a846c7865a2eea33ec4fb09fe02441ee90932469194602980f10cf90d868d68bb6865b02c41b091ad06590d860b383608ac30e7440e436181620d8421b8bb686c32ebc5d985610ca202c42ea85df09f613f47d08bad07d60d8433e80f108f22dc422b8a7114e6155c5df853d14ed155e2ef84fb09fe173c1d4917086c313f40588fa1175a2ecc2b08b4f09f613fc57b815917422edc253836106ce0f145d783eb072e2d3c09480c10072012427d84fd0d8e3ffc0ed85568d8f2ebc1f580c100922efc1cb86c70c3a0cc45ce46c789f613f45448a850a823ffa1b0c3610d33135432784b88ac315840584651975e2ecc02980570a0e2dc48098bac8ac31114650832d82ce2eda058cc7b065a02c2283c5d50bbe014c02b8478887b43848e741a98462472a088c3ab093502c663e80b1094e31ea058c2ab09f613f42a88111190202c463b861d186610f48dc8c7b0cca0cec19884b91752311c1ec81a8887b32040588c7718e618746198323099a1f92058c0b118f50c8e27d84fd23910446088866b09fa13ec2a88c81237231ec058832318ee2ea430e833b18650e060748fc0869b029c1f141118ac20442058c0b108762d7a0d4c157161d05c61359188822302c45af8c7b022212e421d8c77069a05c45d481a9099a31cc1ec8b0f02ae311c9108c33055613ec27e861d0aa232020d4c11109f613f45528aa7155617bc2c581a920ed05c663e816d02e205bc59e8c61170215ec2c1833d0676304c1218c3304620a7c4c7434d8222240427d88f90b1617bc27e88fb20ee1e2480d85070a7a23fa088cc7b01622d7c1c088a10c9e311c088834c870331ec1918ba902ce31f2191c0b116be0c8c1a6cac7161d0c8e0ab864f188d09062e783350ca1070e14f8f80837b01448ff41a98f12406c283853d1579065e27e84ff270d04461118221037902c663e81c30646065c5878ba918f649841208c13019202c461981a9024e05dc5c080e5022203f2196c4d518f90c8e12083250482304c0588c33065631840d480f70bc2173c5fb8aff045a0a749298986832f070c0cb81531752056419143258af6160c27e850102ca058c15dc24303b109060e1819721ba2c3c0a988b2838702c461981eb03ce06f66098fb117a5065e0de80b11866049c0cb8b8101ca06a407c843d022106a60588c3309f61404192411181ca012c63980b11866049c01c84fd09fe1a6434f86a51fd60e1c8f3838b18e20e0422a811105422fcc5fb4197837a31cc0588c33024e03dc01c85e109fa173c02981c3065a1b8c34f834d02e62cf4024867b0d7a09045e9829504e603e40718015035206b433e8b0f043e304c45d8197057647bc4bc467d8a0213fc01f931a848305cc59e857b0b0613ec7d88c131f1e2fdc120822f11610cb60de843d065911960f9823b1fa50cb601c81bd18e6070c0588c33024e3fac0268bf7016230cc27d832d05322f4c13987a6865b03dc2f084fd0b9e3dcc14a41c3870e0e5c1c581c318ed04de09b8465093508a6115824c837b02c46198229175206f41388323866a311a0dec22917520c8c587867d016230cc093832d167a05946308885037919f6062833d182508a64c58228865b05ec63e432584d609cc0dc8bd2845302c46198127031202c461986b703fe2f4c192826b04510c960588c331f62304c0f58127007213ec27e850109fe46d40db8c81010e448c4da4229816230cc35a869b024e03fa0ffc6b50d36498a058c4fd016208a4609833b1752049419683250d6e07fc7bc8c80864b03240c441ff8452304c0f6833b1752032409281ff0072270433f422984520c94196c0b102a62c3c191d26118f508a611490dd161d08a611486890cfa0c8c59e808d013e3ec45e9822306590c8e19182290d360cdc5d4812501f203940b98b808cfb030c192432384d646745e98275065907fe026888717ed02c60588c13110e2fdc01c804d087a077c19d8ba9024a0c8c0ff8c610cfa08bc0bc8b3c8cfb0c8c82041ff83be0134116904081630c940ff8b3d21ba2c3c0468229110e2fdc21e804d064631cc3448039024a3ec40a98bd32492077433f86b70d2602c41f8818a83ff19f44438bf704521af40ff8bd3161e1b1c196c32d188d07fe0ff875589f614040da46c78446481221ecc73069b033406080c713090c8e1c3899a8453221c01c8bf7009a1d545c0811d0d8e270433d8229069a31ca114c7551702039419186a707560e7c63b822918e10d3606680cb18260c9619b8ba886472fdc3aa8b81023a1b1c01c804d0d4e270433d85d50bc2176c27e85cf064a31dc8dd834d18e20c8c21e432597ee1d545c0811d0d8e00e402686a7138219ec0a1832508aa31f426c849a864b039408e811106470a946308323064a304a4e0c4fd09fe0e1c4cd89a119020e3c4dac37f18e126861018d14933713ec27e89a08eab266c63087550646304a3aac99b18c21d54192c0c906491d565fb81df133631845fb804d007213ec27e89b50cf60e1c3aa8555190126d60928325864a2ea24d0c55523cd266e5fb899b045a0ce4609499b97ee1b4c19c8c1303be266c63980cd0499266e5fb83391826077c026803909fa3de46408755133619ec06487e4933704943f2c33b17511b1e0f191ef1901150e02681e30cf506f659e86c7269e445c07c419796be202c5fb85e109fa) (q (ReplayFast.packedGroup 6 0x2940718381030a061c2ef85cf0162113427e80371932329461e839b0c3a07bc0de8b47009201ac7f587290dc6122c15f826b1f4246244424381814a177c2e7844d01c60e0401b80c302ae326462a812d037a48845a38c3d0092028c652839b0a8318740f790028147038c05285df0b9e02c43d083a5089a06f45a3808d02ae31549108c3d018613ec27f8367078a08045f98985184630048ab8be3045e087c82a80a2870310f458e40b591020c5c43a40a5a3de1e8421e84fd0a02029403f80df03aa27ba052c0e30d0e04b427d84ff01621e841d28367078a177c2e7844d087a13f42808541133227d40ea81db163a308c05a91bb0eda264c8e081bd014902d6071843d0f4213ec27f80b1074a0d9c34385cf13ea2c7427e8f730d4214040ea81db03b215044cc812d078a177c22680450702022c05a80a113d221c24fac541087a27be58e91db01c610f44cc8687025a13ec27f80b10f420e941b383c50bbe173c226804509fa00dc4fa91bb0eda264c4bc867b0d120284924808b13de03ac7e049ef80a22d1a2a0c687087a13ec27e880b13de014c02b85070f6e1ed43d58beb026e115c2a08a1f162527be40580b10f420e9427d84ff06ce10f402289ef163a287e40580e30d0e04b427d84ff01621e841d28367078a177c2e7844d09fa00dc06189f523761db44c989790cf61a2492481bd168d27d607180c3006e04b405880450702022c0508689194a30041cd854290e321c480749ef8bbe13ec28081db203a3d840db49e989fa013c0248fa1167d029601b84fb0cfe0294345821f24923e3c59449cb83da07940f58be705163102438c0b109fa3e844c9468789f613fc05887a1074a0d9c1e285df0b9e113421e80e31632272c343869110e2080460f89e9168a030c5f98bfd045e4d3a4f4c5df0b9e06f422648718bbe173c05887a1074a113427d84ff06ce0f1421e8b1901c6030c4e586890ac200dc64e8871132643cc5fe89e90a85272e92489ca93d32c6427e91d311660a241458c5117be088c45248718f4210f458c8561193a321407184fb09fe02c41d28367078a177c2e7844d10e2272e0de8b4490e3030c01b84fd0a02492434581d503b607d445991228ac3158405847a19932038c64880cb016213ec27f8575087a16041f28367073a0e1c3d391b7025a1e8424487350e661adc43889cb163a322401b8157009e31547f5922103de30f24e5c0cb031d21c605884fb09fe15d42c083e506ce0ea465247a1816213ec27f8575087a16041f28367073a1e823d1cafb05162c123d0cc8908ae1e7e6508177171510f607180b10d8e10f42abc0cb192110f62ef85cf089a155c05886c701c606f4328919300ae141c8f283c5087a2d2c09b88ef106d10f602b8651131e43d48db843d0a8a1c5439483ff191e320c5c284570911151602384fb0f4214f42a2879f00d51e8602384fb09fa21c43d0854900d510f602b8651131e43d48db843d0e2a1ca42478c8f168a32141f583fa887b01540238651131e43d48db843d23b61e8c035443d8ca2263c27d8501250210f21c0c053070110f664c8be3087a2e2a4e0c39707f64004244455781620ea42ab938300e2464a4ccc0c901862c0a4c9d34b190a0e6c646498f825a047c5c34979809e01345fc4885910a3222459c12d0fbb04ac61c46a1807600dc57d43618196482209bcc9d241a3232071c0e302c604da149c4fd23d647444f7413786c2038c09b80b10fba2d1c21b8b4516462d2c2f085cf066a0cec59a8293166209c48fb4361826e02c41b086a10fbb11145a346a1816204dc07183610d420ea41008b2f20a62cc427d84ff0a7615ec2ef85830b9e11348fc832b1672090c7f28b2b045a0a744cc875113251a8621b8b4686c3058c071c13701622c9c3ee83a90402414c1b080b1026e2c9c4bc87dd07524e0c5ce8b9b03d62ebc0668b4f024e00e427f84fb07520d9c02880450b0215d428081f703fa2e5c5c99197009a22cc5d9843707ca023c01980e301fa1a7c3508feb24223e2c150846716e122ce0268b9b019a2d3c01c847f072e155c45990048fbb0d840de87dc92f311145db47dd977e2ebc1cc8b4f12f22bdc06387dd131e049c0948b9d269a2eca4c7c98f17262efc0f4803b008a11945cb80510a0213fc04a8f5b00662dc4071913b136b0a940bc8ba48fbb2ebc4bc8af7018e2d3c5df8399131e2e4c0f4803b00a201145cd920b0fba3d6c5b8811d0f0925e64bc90e4931f2edc5df898f173a10dc4cdcbb30c3a0aaa4c7c4fb0a0207ec0da498b87ba43924c3c2031f25261614691b4916713ec280937b2415136627d84ff0752420a191c32315790cb61ce9082826f02c419688b3026e02c426c84fd1f42059c3f248ef992a0fac646469d82ce2c7a26cc0b1074a13bc06e840c826f13f47d085d50bbe13ec27f8bad07d62ebc5dd83a5235a1b1c1b38af7078a00dc05d92490d161a743998137087e2ecc1c6817716e211e422b926b024623bc0ed848b0a8a4e0c5df41378bbe173c5a7844d222a136409b8b7092f30f745db48fb9f42320a34bc6cb0d2d22ce19688e6910b326422b8b8a903b0ba431f47a78bbe13ec27f85cf06ce0e9c22646c789f613fc1d290b4865b0cb43638ca1016213f48d68fa10f4e1f9664983eb19151e9e058843709fa3e842ef85d508e605848ca8a748ea3) (ReplayFast.packedGroup 6 0x49401c80b5000a10dc051869f1922308c5c5804b194246bc644838b1fd607b40f58ca520a630f2051c0e301fe049401c80b50162001421b84fb1922308c5c5804b01ca445465080fd014646bc1358c89071606dc7f586ab240e0cc461e827305422f8c14c8c00836f13ec28081db03ca06dc5f143dd8162001407f80e30d3610dc21f87a7078a0f7488a83fb0ca22e2a1fdc0b1000a10dc58e43dd8d121a6c7bb80a08703076c0588005074e07ac9c18c4086eb03240c7436f800a02c41b78b3f235e2d221b7c4fd1f4205ec64540b58162001421b85611912038c0588005086e437458e80c3074e10fc3d38201194a03fc0928039016a0f141c7836f168e492434586892246150c0f78c01110e30f21b7c0b1000a10dc1d390dd0402329458e80ff01c6011402884651eb630048cd8b8a86c30e3c7f5432d8d8e001421b855701c503fe0588005087e10dc5b440b58162001421b843f01c643748d240a38162001421b80e302aa3152002c0b1000a0ea427e84fb1fb202c40029053016a038c05880a3235a13ec27f800507520d9c1ee890b078a11148fc84d90a7613f41968c8f16ca2c6461c8bfd183e00e40a981eb009a0d8407f838b1f4232121b0c9050ea22432196c0b1014600141d480e309f613fc1b383dd088a47e402285e10b9e0cb48ee938303fa0a5417e807125790cb605880a3235a001426c853b01c613ec1b08751120a0cb41b7436189fe13ec05880a3000a0ea48fc84d9235a038c486836106df133460c432d81c602c405191ad09f613fc00283a906ce0f7448583c509b213f43d989050f620cb21b0c0e30162028c8d684fb09fe00141d4836707ba242c1e291f909b213f43e287c1121a0cb62668c37162a07ac07f838d11f502d65f98004814b13ec28081b5178d001600281db014a13ec28081b5110e4072002c0b10146111400280b1014610f400280e30162028c8d6920316ca323c06585610072327464291230d6e02d40a9818a816b0e040028b190162028c8d690f5016903fe05880a3235a038c222920323aa19ec0a986890142003c90040b581c602c405191ad23ae11148ea913702ee2e1a002c0b1014646b4071832d01c6001426680a50162028c8d690f50ac2061c09684fb09fe02d401c867b00d61a2434d870106c20d9c040837501fe02b458a40ff9906054c899913701fe005c5c2826b06e604d49c043618162028c8d680e3099a475c1e283dd162a054c924817b168102d607180050162028c8d6844523a9001605280b1014646b487a8561030e02d4071812d055a00141e2844506c20e041b7868107f62d340bb8b6a87f7061c09682ad06de1a048dc81531626115c5798177163d0e06051867d01610d8605891ad01c60d84872890a800b02c405191ad01c60cb405180b1235a43d405280b50ac200140c380e3025a0ab41c083fb06de01ac38a91ad088a0ffc5b143fb816246b422283dd16c62d841f590e516450e0605180b1235a43d40528561030e038c096803900d61c5434083ff06e90dbe01c803b006e1e8c5774187910e25e2002c0e3025a02c48d6804509f6061c1b7837507f61c9438a8733091e1514002844516c200e4035804923823d6c59f40058e1e448c00283710a7a21a425a883086eb02c48d68c8308ae0e04649436f816246b4071832d81720d84485808f2469061e09684890e5e1c2c0c380cb01920d846418c1906ea11945fd418789121cd44e0836f190502d605884fd1f42038c09680b1014646b48f180b516420cb464a80cb21ea32340278037201902d6646804f01c602c405191ad192a032c8f1812d21ea11145b6803908dd029605880a3235a43d407184fb09fe22cc0c380a5016a327464a8b2123c6032c22283dd16da0d9c01c839d191a013c237c6810ca204da05ac0b10146061c05280e3116646b487a84fb09fe111405a8c39186e2c145aa84cd01960f7401c8367073a30d4027868108ae19445bc40b58162028c8d68445016a061c05280e3116643d434380a3016210f405180b1235a038c30e846f099a19f458a446f814602c48d680e308de2af40658361096a439458a40b589f613f401c8b650c3a02d2343c0b10146061c05284fb09fa0124343861d10f20c5c44146879632262c5a2446f814602c4035872924ca10f633e8b18830f13ec28081db030e07bc0f481b51791061e0ed84fd0a0231040f081d51809029605280e3018602c405191ad21ea061c1968445243e2db2196c0e30162054c2228b6c830f028c07180b1065a061c0a9844516a9061e05880a3235a0cb405280e3018600dc45990f5030e490461a432d814a038c45980b1014646b487a843d065a11145b2432d81c6030c01b80b109f613fc30e8abd065a1114801804f16c110f605280e3018600dc45980b1014646b487a8153030e10f430e87bd201910f621e8c84830f13ec27f839d06ce12d448340a581c622cc05880a3235a43d427e91d723c602948ea8187187207bc21e8c850eda11bc89b8b86887b07bc0718153018600dc27d8501009e19ec34d80ff24c609ac0dc8bde830f038c05880a3235a478c05291d502a6475c0618037116643d42668c3703de061c641804f0cf61a6c88a838182ee2e120c3c0e3016213f43b6846f226e2e12052c0b1088a028e07185df0b9e10f422680a5163a055c62a92210146))) (q (q (ReplayFast.packedGroup 6 0x16c25584670bfe1f6c220805d27361ffa02ec40700b612ac01a87db08ce17fc23282fd088217ec01f80432736217c1a287ac80b71f6c220859508ce179c2ff82ab006a08943c08f4b0bf6101c02d805c844b3d8c31f82e90ff1017602e862d044a169c1d9902f1042213c10587cf1f9d089626c805c806b123c02e82ab08ce17ec2ff85e70ba611043ed85950c06101c2658041008a419416f863f0f121e1c3c0878b20361b343848f4b0d6200d4255844b08fe188c9778336806b00d43ce87ff10be1eb486781a7013a41c42a3854902be08940929186891f084c23385d30ba2172c203801f00f2123c2489065061612fc23b81730666090c7d3823c891f13741554467880e123c23382ab09ae218426ec05d159e215226bc4651115123e02080450836124422744678082011420e84ab08a1119633484068883101c020803f008a119c4194407880e1194419440789ba101c220886084f30abc12c8278880f135c155848f0a86119403a807b080e147c155854309ba01742ff8545213e1e047a58a8b1022429c32b881e8a8b010402288671092107484285228a3f017403b804300f2147c2a287e31092069c1f882c5065a3a522a2c05d213e1e243c3878120361b6c7a58a8b0faa0bbc2858811066e09648cc451f8ff6201c5458fb5213d123e2a184dd00ba0aac30184d70a3e2a2c41c87d50882212424784290bfe069c3fd451f8bd61e5498387090ef615143eb884b0836147a2a2d307083a110428f87e28a87137442e84d7055620ec02e844110de180c9b444dd90da0ed4155805d09ba150c23f84830a8a41d454545458082011442488350bee37722a1c05d05562104291cf591ed22a2a28fc7970f2a406c38485eb00820114867861f08fe113c276c5ff0bee201a26ed08f09ad136640f86571021135e02e865310e60164335448f8c06010402285e9213e1e1c3c087091f86187c3bd847f089e104420e841b1e8a212a232c05d0ca61194335446f8b4e45ba233c4b5089613a41f0446580ee010401f804500f617dc25b844b08a20f8420d911880bb01744484441883a010402285f708cd0d160d3928881cf0884745405d8cce01dc0208043008a01ec332888b08ca110420d849b0896017442c884710ca4d0c3a1878b20ee21dc7b284b880bb199444585e90882106c232804301ce20ec41a8839203220b47b2805c81cf199444585e90882106c232804301ce213442e834520323d9441740e78cca222c23280e70882104402285e90086017428d85891f56218222dc4830c0e188a220c0e700ee0104022807b089e422424d40e788ca199444585e70bf642241a2805d10b2211c43b80e710c90d16426885d107621ac073c41326bd0176844805d10be20f4427838122d9017631584f320ee1e1c3c0878b0e561c247e18677088220d441c84830c0e104c3bd90f9093e116c26886230ee2151c29e8345023e039c02e44418b161104430446588ca01dc03d93590935119e258845088cb0104022841d0a46172c2274441a2da215221ec74b0ade4dda217ce2704ea39221fdc5e308a10f762e585d708a10e9e7168e790a0639c21cec12b1b890e062c585930fb10dbe2f4916a866f204442382af0ff50cb640d8807055e225a123c5930dd109062f5851e80b701040228491089501662fa92c88033015402885850afa091a006c0d325d1002e1ce931c80130164006800b0012001c02d827502b200648ae4201873241020dbc07f010646f405340ff885e11042f240b5a6c62482030c5750481005600a80b524de0f6490b806101fd065e00283510bbe173c22440ff984602fc5a340b5816a018619e8060816b01840b191fb165e030460c4061802a028c0308baf019a43745cd4061802a028c9308bb6802b03fc00a80c501762cbc05181631735005607f80bb01460dbc00a880b066e2dc459389b5172d00561b780ff0176028c00a8465066e2c9a00ac36f065a02d410081b7032e028c030806500c600141c0833717662e5c9908bad0686115c1b980f50e260054907438186de028c19b8b7086df0cb405a8201036e065c051880b06de0cf45ce84fd17662efc990861d14450dbe405833d0ead06de2ea85df036e11e2196c32d01fd080607f8201065b031c0518baf018a0cf460c42018756080405c840c840303fc0518201065a13ac26f8bb6865b031c05184ed175d080607f80c7014617542ef820108f211dc07184dd175d080607f80a304020cb41c0836f16e213945c543819766139464c436f8996031405d80a300c2019400284ef164e2e6c5d680b508ca0d0c22b932106e61c2c3978488865b03fc06380a3175e324426b8c92840313f427f8384836f0e7c8dd40ff81461a7457b40a3818602f40518aed02f62c7a051d0dd0145038e27e84ff21fd02d61d6820081631b2408640a38192032c3fa89991832023c8f68c22800b02c407180b5000a0cb44cc40058162001421b879f0162001421b91ef194a0dbc0518b1d01fe038c89b838f036d0dbe0588005086e02d46118575087e1e9c2c080a307ca02941c089a1194902960ed81ed03d202920dbc0e30162001421f8437014646941ee86a70f4e03fc1e284fd06de06dc07291150d3e470c346845524921db458941b7816200141d381b71916119c5c641b7a35e05dc5c140a38ca202c436380e301fe) (ReplayFast.packedGroup 6 0x199425982130bea085c2cb87bd250e1f12259c6dd0b2e0bdc8b182170bea09ac332823f0c660b7413384b3252a4a6c1af88950066025492e8529047a1f164bf891f05da29bc04e8d011a3633dc11689bc896702b487384b28f87367c0ab8cc48f770abc30486228dbb1b743328acc8dbb1eec368866505ee19a48b182ab158229bc48f82ed021e1b7438d87c19eea2a3a3decfd503a11eee3328a2a8f67199448f46d18cca25fa226d27b08991afe2d090ba88a70a248c44011817e1b5436886bf0d22114c00880ae8f6300dc0628fea8ac7159c2b192f08f5b419c32c465185ea1942100c1ed040102c60ef91270d2602bc00780110161196e14f81128cb31e6432c87990cb6169c3078a0a88c3118426447a78bee113a296c52d1ee51e960c9819101111e8e31792e68f43041401681b28f3f107c1a7479d806e00f46988d130c3a34ba3c6c5990c72161c10c903f00651d5e2f887568edb16443b64771874a10221e5c59507951db601b803d07951d5e01d803905ca4bd2220c03b009a467c220475383ae0764043803106fd006e00d8f5a8ea3006c95e4675803619d23a5c01b25651cbe00d92d28e43006c7a1471580364a92200c01b080104ce00d81328e27006c92b470f80363fea375c01b0dd51c0600d90728dd3006c878442580361092128c01b04a10ef600d83bc883f006c20f46c980363e12363c01b1f0d00ce00d80328113006c04445fd8b5217f22ddc21f0b751a860ef81eb1d551a7611087848d37088410e8cf08d1b252c4af82eb113d1a2e2ef931100091a1e31a92e2821b0484086467d878a1c82068c0d301a113662c984d88ca3097c60144a9897612a2312c5eb26e117f630692788be717c498145ef8be61d4a2f3c593103917062be937e859b13f416645bb83ba43ba050c11d014101162ff8044801b08ec0064009844600222b8c0bb269d15a62ff908c8ac317fc83f42918bfe0a4214bc5ff052d155e2608ab28a9318bc86245478b96496207cc03d2445028607280f880270f1c381868b0142001c009801e8a8b17fc909451b825a04ac31145179c360fac70f44dd9ef63f5c2a944d984160ba42dd42958bfe0a52232c4651a6e0e34699446587160e5c69a41ff803648c2077c12702a607fc077444183ca08b49234429806e02ec33844078c72097c8b943b386da43e21c0c08100fe156219bc3ab22590cb61c883991e4909de01c8037197509d6118822f1d7108ce6bd8d71045a3612087c259055e13b203dc02b005e054203cc5ff04c60a5a02cc123021d011617c8f7080873574718822f1c7501067278d5d07d6393201fc01b00a6405a01ac29f240d007e01e83c70722415a00dc01b003e095c1969106803f204c020803f006a0ba400f4035803e010413b803e803f0104119803f1ed61e047a080450f0e1c2402182ad00f200d400f81d10bde407c304851b0c41011601a87f1203e205a020c041007e41dc1194041803601ec40788290c1200d43f380591056010c1568079003e074401f82330bde13cc31585ff008201143c487870eb61c243b8928d0822292c957853b210a1892021c07b104a006c0218041051e0b7c01f823309b209d401a87ed0602204a13ad373059108ce03d882508ca00fc00d85ff04661f6419b87d10fa61f8413a827785d61e9213ad01f1fe63d42119c275007e0ba42328813203e1e3c3c682330c7d09d601f801b008601142c485fd070108ce01f85e9055501ee1d9801a80ef08242b44075995e054c6a2403f89ba222a00dc01b008620cc01f80751eca21ca03ac4dd1116200c21481a70fb500fe203801b10660aac01a801f00f214ec22088730a2e01da00dc841006a1fb43ed840700360fc4333886c803701d401a807904aa01ec1e28409003602dc401803f04ea08cc10f8545196909d62ca820900ea00d403c82550b5601ec1e28409100613740208043183636e47448c1704ee09d47df87890c7e222a2a2c035008200fc00f8043199233c46828273045e246a119c4dd1116164440185f10c5616ac03a807b078a1024203801b006a02dc0218bd91ad240dc3c48781257e1d84119882506363a7a2a1c58507c5147e1398e248a37016401a87f30a7614f495787e88a2f074495744ed8be6433226ec665080d136601a820d04161f32203c059112108960e08fb280ef14f443e405d8c5e15c202dcdb71a06054c71f40598556017420380591026136417b887300b601e403b82c5007e010c40187db034e0abc747822119d5016e03a803500f209542328fdd0f2a1c2403b82c50c06200c3ed82af00b501761d9822500b9136632b882480bb0ecc23285a90fc2205c414805d25f9101e203888a89af09d41398d0e891f17fc7b8446784b643f202dc5eb0086016c74385030c41119601a87ec8883010c0228516880f0aac2f48407206e1e047a58a8b1081101e3ed80350086101c3f688331eca21cc2f785c107662092203c593006a204c30787ed10060c1c2d485f125f10ece02080430bfe0bd47b84337808601142cc851a865b17fc19892e0844b209432b881280bb0b9c3dd405b807e010c0228e931a26087c76340358fb6119c01a84ed0bf6119443d81a70bfe11043e1809d00ee00fc0218079058a0cb4675403588ce17ec2ff87db08ca110401f8043006a0bf402d88db10460d143fc405b880e)) (q (ReplayFast.packedGroup 6 0x189a4d0ccd502a6365213ac275046506860f981a0933b3a0c6a081571e2126664ce89991b4926766e9815702aa332a4ccd2ab19c9264e18d818090eb398c6d4815919d1047643a811c905f18d4079882e8c530e841c1442d885a0f82313c13d2085070e09081c28b6b189c2da86289323054c65c498ba45a06024c2cf1d1de60a7c71049799c0e3b8c1528ea892bf3a6c78585031dfd1e7e3cf803292b30e541c78f2292a302bc11782311d6d10be2178d971b3609bc6ce480d901a368240cc1272401147e6cc851f1c75203672782731c591fde027804d009235b23abc819101a1d5c3fb494b875e3fa2493c039007a00dc663487390e6249a435c04f10d525260f581e51b55047608e8d8f0242366a497c04f009638620ebc1db03ae217244fc891113d24a6026804b1bd521ce0648872924f21cc06680c519c1246e01c803b006e32f2485d07d241625d2483c0051606302c61487f3178d0cb61c5832c8d17173c3454905920a3ba470982a11d6d24164828e09053a37e2482c29f054a3aaa433c29f054a3ab21fdc5d307f50df61be92ce819f13fc810408f819e023c433487d809621f247dc5590aa207f49664885807a032c44248818096220246ac6190db2235243ac12510e923567d0847c916707940f58e26912307b40f281eb112e3a5a43bc89110ed227e445889783b6460442e489187220e6476a488b83ce07bc7464885872240321abc03b0a060e541ab442988521a4488048838a3a2872440c04f009a37da43ec04d009235423ebc7d71c5510be217827104e638a243dc87b1b9207a46d5487b83ce07bc6d7485590aa11e204fc1ef013d0e7640e839c823b049c092811d1bd921e61c8835490ef3b741ca8ed290e721cc06180cb1a0921ce66b80c71c8102ee4398d5b0176335a060c87710f2031c0608caa90f3338405d8d6290ef030c06580bd19690d8676e83611dad21d6095811f1b2121ce06180bd195d21c61d7849a90df0d8c0444189824a0622436c21f12e921ae0248d528fe3087c3f84869817e03146554867a18202da344c5010aea1784863829486c3013c1b0409f873647f2003c689000e027a432c22d0462350a430c5750b020f8a08cc0e90262115408c485f809a01246ac485d90ba217c0f681df1d5d217e42e8ea103c63b2242ec1e103de07ac753485983323e7a05ac0b511b921560bb84728beb17d42cb929f207921062d985869077186c23c47e995163f7450442a7854e20ec17b9163231a12c433489db155229844b69287080a29f404e82ed07e23472153c2f7107a458c2fa86690b2e19941e482ab0fd245041539065252a4a74133835f00e21ef2153c5a1054e2104427c3b5109741d48a84841940e0c1c4d142a79fb61e543c986df1f8e1eb425185c7076a273450389a3055e070415347e985ee21041e4916310961fa4427484184262102427c6590e86213685684a290970f24424c2ab108f180c83c484185ee4634258883d22c617d42cb84fb0c7216bc94a858724ba0f0a41ec30d042d20ee15582f7231a12c447e83c90c0620ec97788e690770bdc8b188e1076a41d2058c22f0161004e1c880128e77120c39d93429073195c155474786b600ca2dcc593041218ac1db85ab10721d1c3a087891bbe16e485f48398b8616dc7d5483584be236a419cfcb11a920c62a883a31f421c5a396c5a30e5920be26292f6905b0e94207482b9f962312140c28108d91f06209904b268507fe3e08a8a827f04fc06e81fe90533d047a5825d0606456a412c20b05d249fa3acc7591fb9208e20d8493089d208630e924a903f066c0d9481d825204b40978d9a812f025404b8242903700e4886481781b60e949194813875a1032408c08326011f4e30a88d28fa31f443e941a183420752226c085020a11323e9c7d312a105160c88144901f44c40a8480780aa07dc044443d887a1e4c7f848038b5224b23f1c0f30bca41a40a8469b8d361f8a3ffc15902ae369a3e1d17701cf039c10e82231a15039e0738cf2868b295c53d89d1068a2562341c68319ba395c0ac8d9e8d071a0c0aa87c28ff70fc447347f9860e22c23facd231baa054c73047f384461fc628189748fdb020404382548fd326941838a0a8fcf435452147e39d36087c68e405d85ce01723f0c5790ae627b23e9c929060e24f23e8c7d10fa51f6e01e803b006e33ba3ecc7d9148e286c18089b08fb31f644ce830713f91f66182830313210a9e30782a68faf39bc2818e648fab489c915815080bb082c2ca805c8a9b140c1ca854c8fa72524180892e8fa30c141818926887b3d7c7e3843c8f831e6433b8f5c8e3b0b8c2334683a716372a2d2cfa11bb512ce2f2844906a200121e4c669096619944f987d105ee0c340a78665214e3e6c1038ab7158226f448f897f0b4a2b4c2038aa308261f3c1e445a58b2a0ed431784f50b4a1a0c38e87c08fa30bdc332916314dd1f3e1f88a8e8f9b169496f44b3861a12ca3e2c26b055e1b743e28d1119b20a940aa8cd1231233023e2c15902ae366c7259189054a37b236eccf502ae38c2259c665112a0bdc10b86dd0b2e17d4135929506be46342188665047e18cc25985e504ce1ef60a5803289670bdc10b86dd0b2e17d4135929b096649cc28a8773252a0d7c332823f0c66149492e8147006514a66ea82731d3912ce36e82f722c6) (ReplayFast.packedGroup 6 0x34fc3278d2288170abc2f942f9916e19ac5238a9505f24a9c4d6814f08162aa2523c8b70cd625bc4ef82f7054e20f48b1928721b606e49448a64948b096c2f6856d8c6215b2259c5d50965258e55e8abf155217a485489631529278654a8abf14862aa420984a10e861bc44b749af89ea41424b8c563081525ae2648b2a92c7104c8aa4953839a44fa294c5291dcd253699b87ff8c9e1fd63fa87ff19ce0554666486590ca054c49842cd987e2d246138b8d01620b3205fcd831dce38447678eb5016302fc058494189623cfa0e4c1c904790a661ae82991d2e0794764493595722af2308c61106da1f02495c5cf0bbe4534002429983da0a62430c00506a22182376c6ed1d9512ce2e785e10bbe12ca376cd1b1dc63be46e586ed1d31243e0fd81b28d4317847d8829689af330c26b8cec8d3b07ac34e442983ca07ac350921b1d2902ce78e8e9f1df6349c3f98f12800310a4059800119bd0ea61d48806921b3f7c335438b9e623bd479781eb009e0e2c82048d9845a077c12540a9815200a493948cb809e01246b048af853e0432451c9531146232c457890912de3c3c17689df061a17e2457cabd1e7e23644868f0e9147228c46589531e1e053c457490d9d022cd40ab80eb1cb234fa47bc091148d228e465895311463c3a476c5f11605232e54b8953116f2c3c55e48af915e24d485389af05e625ac4b18973128217f449548af921a243c47688f7119622dc85385fd115d24d64f082f105e624d2451c8a312e20bcc175894c92e325c41738a44952f053c2644a1983b208ca4d7caab152e2b0c50c89af0bfb0c1c2fe48a3921a49444514b4d86720a4245bc8b705de228a4f0c971121a0bb44f0495392a62ce45a6866a970f048c0978dec96bf2d7c7218d651ca237bc0588e3497072e0c6c64b8586723bda4a9c95309912e0e6c484cd1acd23762eb844891833bdc79e861d1e710b8646e88c105c222aa5c0c8db123a0ba44534b69810a2da24a9c66b16fa053c5a68b3d12a64cac5b54953967a4a1c4a94b7d829e2c525bac08505892cd674081551bcd254e50482ab0fce2cd424182e7099a25a44ab81ff12a52dae987894f05da2722463c60d0c1e231a5b4c07d08192d961d6912896c7020499e4b5f96be032405e8d7896bf390c05f8d64813f04bc04f4b35966a055c73d41af835e0a4256bc59315ad2d6e1748aa6916b0ba417788b4924b2374492892096ab3c7c78c84cd1cd92d4e30191490c412d368b184049683087c7144b3f82fa40ea59ecf0d1cbe13347834b3996723a022a6c1e90a992ce679b84cd1e712cd69438d3c93873f247aa498d9386119c4c64b2f800a0d5c07c8bd6962b2c541554b2ba05a4cda591d081151526864d08df0962b236c99188cc932326446b34b1399fa36cc0a98e36924b4d8c49247fb8ff62382587cac11486195c50b45ef855e17ba46cc90f1196195c46c4a739db63b041168f1a8f9f1f3c5374931926208b41188cac926329cc659486590ca36c41178d4a8ddb09cc10f8930834f1bb436d81a70ddd142e3ca86db0f2e069e80d81a70a164d0413e4b058b262c0e105915e95e700141ca838919192bbe52089ab203e284a53dca7b1c7d2bb67e48f6d0c812b5e2c5897487cb15f42b983e5086e0fa2569cf6f0ae12b3638a921486e70d0c1c48372958f1c2c1b9429983d207bc42e82991d0d295635a8ad6943717a483045dd88c64c6422f40ff846215c2063c5dd01fd004e06380128483181412045dd8ba617724acd09914a9222e0a38a1a873b04941ce462f8c5e4b1232dc11f0cb507760ee910487730e644ac435d83d6222a19bc3b906b9080627483368037014400d401f818e007a066c0cd04011cbe30d872e8e4317fc3904ab3a1ee40b2078c181254203c40194aa79152227432b889a954b186496540ef81de39a2544c5cb25a9225e297875281df37646938ee901de3a7a448c89711212a1631c82d50ea2179253dccdd043e38aa53bc29f053a37f2539c22f19f117762ee85e10c4d29c62fd9142916722cc71281e71c7503ee09280fa94af04ac08f8e0a802300441244a55a2260764130829094a719243354a49984a308c07f4a4781d60542518c3af0e2e1542275c0dd09d63cca4e8c9d11d0528be0a98cea90d3054c67f40bb90d202ea50ec8ef1c81286e0a58265006527f650e8e6890d30324434442d8ae64a1213aced904ea02fc6c4427594363b62119c275046627f4768442b885a10e4215843710c21792216c68b0859287e73b8de102a634e250ecd2702a63762507ca1d141e32fc0ab8db4943b38f466b81591b31286e70e8ef11d7e3624058c1210161283e0a981551a01150e2bc85428b833d942e0825293a337a40a98d408b03160472245c1a436170243ac9d110e926464c88d4e8b0334240a98dbc87bf15d42c083de8f3f15d42c083e68e8f0ef43a3879e941339dc78381571a7127f611a8ea493eb129c25c49f38e263e324f7c6070c12181450749ed842e00ca058c2a1016126c6190866290d7012c435495184c20a52477cd0502a636e244fc08d12a1224644f88911d0e07a4764471191de2d2a371c015238200147f580f913621b8c6328bd7186a2e0c139871093d336840ac8ce093a3333c69281531bad27060aa8157199126d6043912e936300145b08b55025603e2313c0ff050a))))) (q (q (q (ReplayFast.packedGroup 6 0x69c0868149250e101496c83ed89620e2c1a28f30871712c479f816714110d16258833522f2287a13ec10d0cca0aac4ae84cb04fa132408681a70906091420282b50792294417185c507e23cdc3278f08856b169c52682b4848b257426584c9021a458c25b82f7066a3ce404cc59b048a3ccc4b580eb0132054215ac4830a46298213ec14f055604344ae84cb0292069c241827d14de1c644bf427d8c0e2574241810d099605240d385a70caa148c13e87950e12275c4fb4149896210742fb8149089a0ad403e8245020a3f7a15ac59b0962103481692c684fb181c2f6895d0906069c2d386550f2a1c2430f853b13ae1e4c7af8523021a12c420e85f709960b8c12d8467068a0fb4202928704fa26d41c58fbb231a0ccc19082b48717096c17185230bda25542858a66856b486c40f913f131909f630385ed12ba120c0d385a70caa1e543848623056a0ab436d810d096210742fb90631fbe417407b827d07160fd479f438b80760ccc19a887307163b7a1fac4b102ce2cf21f6d16320762cfc199817b059e081c10585af12590d1630382e308ce096c2f684830b4e19543ca87090c460ad430f853b0f263d7c36d8523096217dc2658345080a4a1c1f685971f76463428981a524360ccc19a8fa104fa00e407b894d0b02287c0bb888101990fb62418a670c4a0fb21a2d033059e082c968426d89061eea0d3c10d0cca274c4ae84cb034e1274264810d0556181c2f6834507ea09b42b68a3887eb181c209849d147627e41718a44868b0f2417b9163250e09b42f98a59013a256a0d3c9d3021a17dc1a2895d09960fd425b916305be0cd41fb81a709923ce4740824522f240b478b41a7883a40cc15585ed1472256c541825b0416069c16743f789060aaa1fac10d068a257415586070996101453e84b1250e2a3c1fa89ad14650fd6421883f14722dac4ad871d013a348469c8333066a0cc41fc83f71a12339497281eb13050dbe6f28e7b02a634f21a2c10d054e0c3417b821722c606e4943814f0689043608689d5021a27c408689fb0c760dbc1fa841526861cfc39582ab076627aa20ac9db055617a42418faf26ae27321fac3150db213144ed93430e7e1d0c384878b20ee0aac4f285e920321dec8a989cc86df04344e942418ef60dbc3bb855f265104360868aa113f6043453a8241214a0fce3c08fc321550906549814f147a0bc49ab8a5f0b2223b44b2410d93f6280408683f30482293c84d89cf055509061fa8ab50c76132c2628ad105560db42d1848304822b2c819840514da0fc433e86291e590fd618a93310db10fce31d83f326861cfc395870907ea2b441d982aa87eb0aac2f690f926da1dea1f9c14f1569043631d89fb1402297408690a50f021e1c7e193430e12296a086d0a50f0e1e2c33b87090e561b6c3c4875b0be20c5426286d90556181c2418faf099e134431187bb12f60fcc1fa818505660db47d9845908ba013420a810d0d561d5c7f54a5d8c7642943c08fc326861e1c384814f14b717c415584830f76284a500ca8d0be218ec85287870e122802523c53b06d24b3c5254a058bd24d1238cc3f10e323dd2500c2ab09061eec50549fba62618ea4fcd1b314fd272684d89c91312271c80f8ff321bd24ce29d89328a93104c2a449d78bda1eea316c62d0b5208247e8426d8c1a104c83587750c5a120c2f6826c93070614820497193f22902136c62304da25c22b6c4130ad9259e3278d388adb096c2b6476f8ede259a476c25b11d925a611885808adb15b48d940ab81564d1c05649619b8e394c0a98d1892bb258c334863a92af343c6e08e4885a70b4c695463b92c6199c31d4933a06a4aa23b7c2f105e624ca3afc5930edd18ee25e814f13ae1d7c4fd82f312ae257431d897f1eaa25924aecfcb130625a24abc2f312ae257456789608ebf1d7c4fdc9fb15411d7e15590df0f023f0c3af8aed26862a8a3afca750ebe2a3a4ebc9d7156a0bcc4b649d794022a4a4c1d16d0bd2260a4b3c9d705da259a4abca7905e6255a2d7c5af04852806155896d156a2adc53e86070bd2164c23749fb951a4d5456c44a5a3123e0c03e92d680bb0ed402e82e7094927e632b8a12897b258c33484bc939f181c52344a58b6e12922e2c60714ba298c52389ce8b7b17a430f456b860a15aa252c5c30b7a171425249ad94b6195c50244bd92c6199c25e4981a6ca0aaa4bdd03b14d115ae1818994897b12f45518a3d1072284225ec963135a12f456c8a4f0cae0c0c54892fb0f263d7c97f8980897b12f452884bd05d6097430a82ab0bd2280455b90df0f023f0c3c3862b082615aa25ec61513f60aac2f48f551472290481784bd0f2619cc81b897a905320a44fc4a47882629149a14a018bd212f481d8a6f0b22457c105897e93f709741758829060627e62ae9384935b28a451589ad13f240bc3c98fc70ce64d0c4fd84bd2076280484f89f6935b183417582ab0bd23d5450585a722de164450984bd2076281a4b1c90905f3258c33282f892e726b42af84a292c725cc0a7896293c341bc3808560935b18fc3c08fc3094612842b785c722bd25ce4f08abf14860bac17c84c52076430c55e85e90c7e1e249968abb1502299427a85a3255a25ba252c56d09490be648488b705f20f2445b82f91532053c556841312e62b0c2508abd0e8617a43c593948be7) (q (ReplayFast.packedGroup 6 0x6e419a832b067a0cec0b081632692023c33586330132106c8b186ed0fb20c941f4838a864b4d4419281d90c361f8a205c7c3126d02fe04c80d10676058423a935102c64d2404784e70cd6191c3258633066a0cf420d9163089e24ac3f1800b0a8e2dac05f43e989a6432a1accf97069e161416e435783de078c36e8956824f3944093812b1b45055665b81551ac90b8e1c883991e550b4e92592c307263ca2159c38d07263c8a13dd1131f4a3eda137c39307363ca2134c3e91cb905560a98d4c825305546ce81291cb9068602680491ad5055609681251ba1034604c84bf02aa059c13784b907ea1a6420281a1250e03420d0c099097e09bc20d84b90c9618cc202869902aa0fd40bb816702fa10ec2368f8301d60cfc0418269107a052c40890650bb2215438a81a1120a271a134c40507ea4d444e3890510163e9c97b425b95160aaa059c0b30d361f4212bc08f0cd50556137928702ee05ec0b3817d013212fc13784b90c8e101434c808f01820d6419c825708c210ec249843710d6047434180d108160a9c41e81b924e210bc0aa887512ae135c0f781531b9a36b41e3835684af026425f826f09721a64323817d02ce05ec0bb835906721014060841b0c9618cc22a846701ee3e0c0758445010a020c037811b04b60b1c1e482a7107a052c94781b924e22044019822b20ca084c1a082570bb2215438a834b0342161c43e859f04d2241405983090dee1be43548695022635549a78cd284d30aac30186550f2a1e4c36d86af04d20bb43e2894284d317b413d815f0566007c780861d1e05096e04c808f08360ce40bb817d097e01ec12d84fd0baa0dfc42a425ba6a209a420d84050fc64bdc23486010c36167c7d387730e2e06cc12d890505a60b8c176893c85a7257c7828eb311063c2a12dc2ab05a61f9c5b5865504b6195c3c98fc71ebe0b3c2b7820b094624fa233c099097e05f40b3817b02ee0d6419c84050182106c22a811d0d06034422782ab08160a9c41e81b9001610bc0aa891b10d60fa42858957072e0acc340440b811e0b4c15586030672026422a93510fce0b8c233927308150d66202808f01320cfc07082ad08da034415582d30bda180c1ac847f0926125431186c90eea08f47a58a8b216e19521acc08f080a0cfc23680d105a60aac04c841b0c6624ac22785130abe0a9c41e81470296002c019885510760d642ec8555208e21d435f8935056a42b4425455fa6a21f8c269861b230a08f2068c0d1138227a21c5cee51c1e3b341c58d8089a70aac16984d30fcd148e30d85b289a7180c17184670cae2652137c099097e023c2698099097e023c8b1866a82ab10bc0aa8157198209bc65e451380e201bc162450b899a0fa2269c64f0cd510e66bf8e0d01623ac2125c24b11b2069e1188d6a81a3373c06881a68817255c21784d702a6364c6a48ad30cb50fa66e881531a3d0e2e0588eb285a71f3c56040d182a63472047c08f0132422433280d1029e27c44e482aa81a302640478665211226244e989f113b616e449b40cf93320b4c4c8833312d1023e332808f029e0bf404c84c7011e40ec9438099098e422418a92eb1f06033c3fa408f8132106c06784c7062a4a8430c908925d6199498f80d1011e0cc41998f8307d20264263838b0926106c30c86630af6422431a807b26a21f8c1bf81d90bf62a242a8811702e6075c0a8808b012226442c082332395023e04c84c7062a4a8484492eb263e18647c1838b133202440478181202a045c0a8883d0e8e4a1a068c0990836033c26383152542199498f90890c32034417e83e9950a17ec15583e9081610e49548a29159625f412c85ee887342943c08fc32156284c558874f155d102e5058a87151a1d3c54143e9937626544d9892d04b2102a068c6670cca12e404c841b0c32131c18a86630afe033c950908925d64c7c1f4883d028e052c16e87471f06174c7d0844f1372405406892d687d3026420d8619098e0c54331857b263e033c844863507d20cfc03d87e30872376c3f6837e87d3199c33284b90132106c30c84c7062a198c2bd908925d618d416290f7224a1f8c816844307d1121e8c4843b08ed10a67288dc502a6345a20ac3970d010fe610b935087eb432c4ef40cf8656058419a833d0676064c04c84c721124bac30c86630afe15cc93b80cf042e0b740ec85d30bc611dc46a847d074219d4518871707db06e410240cf8132186426386630afa49dc31a841b242a11dc1d0837f019e10e4927807a8717106c2d2844a868b3a8c6b942b5a62e298213ece6f0fae399c719851d1589069e73b864f1cb505261cf925a821b3fd4855409984fa0aac08684cb0292069c3329163096e132417b83350662026459c8b69224a3a0446083ad0ab644a47b287a11e2d069e08681a70292199415a84cb0992132c2028f370c9e3c241a2838b09a61d247a58a8b14e90e2e0ab81551a7602ac6f14345879227641718a3e829309f40a482aa84fb043433482f88293132c0d3810d029209f415ad0e314e909f6265810d0292101425892870bee069c1c583ed066a0cc41998321068a12142438b55143e3b7c83191890852417449789671cee3bc470e87b10d56196a0d3c1a70555091610586312571069e086866512ba120c13e81a707ea091415a87cf056a1cec4ee43f592ba120c13e895d0996) (ReplayFast.packedGroup 6 0x44c7048df90612384a03ac79d05550006047866b01a2000403a40418662010207fc83d036501d693e809880bf063435b867f009a012c6f98dff1bf61874804404380be49141cb8eef1c2e196c78a4001803e0fa418680bf00020cfc020c83d121d00061f4830d0132007c05f808f0cd6132c270817304f621cc06892a10ea218e4163845506620b5409380750fee04a442e814504ee3e540d1867f1fd61a4c37b87351cfa03fc246861d1aba010c0208000828b21743fb812710e6063435986b70d721a440a2867f073211941b0889f0739051601c8037199904d6493867f065a0acc1dc8f34825302642339111037607f42ac850f104501d609380e1013204544398455144e11ac42e8443124e01d442f8f9500d61ca42448e7c81ff34b471c83091ca901d6221892701c2289c42e812710e6063435b809908aa142c43b88650abd007e1f4830d011e19ac0688099003e0ccc0a3807523123d3408280f18bb2020c03e904704a901d61f4830d003e0ccc0a3883d067202fc06892a1011e19ac2708099029600cc03a8475028a0ddc128933880eb0264068808f0cd613841f4830d003e0ccc41e8147017e052c07892a10066109419c807503b60d5c43a80ff06b23d5c42a40ff80661c541bb877281e307cc11b81d505ba1c547cb4075817e007c19981730182026406883e9061a4a8441e814b084a0ce4047866b09c2049c48d84cb08aa03c47cb88550fee411c30d87ed0ee621d403a90951f2a09a4410895681e302fc00f833302e6030404c83e9061a051c41e80d12542052c0198339011e19ac27081271236132c22a871506ee1dcc43a807510be3e54340909504d101d6093891b031a1adc84a826912ae0684933401f87d202fc068830d0132023c33584e109961154439801f231211b47c18f4d08ea111404280830236186c3ed8559112212941c5802d04560d040ea807512523e5403586810df639cc7178e7f0a060d5203ac7db031a1adc399855f10ee19fc244804b1c09007e1f4814b017e034418692a10132023c33584e1003e0cc487b883d00ea060437485d9208e02da03ac3e9017e0344186808f0cd6138400f833101321a0c507891b10e604540b98135058a076c101807510be3e5484a812919b62d041254075811e034405f866b09c20fa400f81350662283c0b9830d10ca026408a82c503b621cc265855f212a04a200fc14b028e0c349508751013218e419f82d705aa49f4093891b10e6132c04c8455022a05cc07080751166007c07883a91f2a068c221854708d61b54465868108520554735823101fd068e71d8d5b1c8611cc024924a81e3068c1a580f10692161c1ed81c8803f22cc0b98127123621cc265809908aa134c00f841b089e151c20a85cb0bf61b5439288550f060e9c07f81cb0a3e390c239873683970ffc1278a7b013a08c465540ff85560934239401f89a605cc26584550346217c078806b06821ca42448e7319c6007c73a407582e6038404c8115024e246c43992a1099611540c686b30d6e1ae434882d300ea110c23583c303920ea407f81db10de0a6207fc12710e6151c02f839908ca27f41b080ff073907260d1834b01e2161c1af859c80eb05cc070811509960f6c1e7858706960ea403a835d10f614a4434407582e6038408a83a9024e21cc0c686b71236072403a80490cfe0e6447741c982e6038408a83a9078a21cc48d92a108aa08a426b8387011207240e585b2873b05541ce92671b150e661cc83971e75135e093818d0d721c9c1ff85128453049c0c686b90dae4a840788425068e215430d822903b10d2e950823d034603c421283470a462152169c4cb024e21cc0c686b702e6026448d8455096a106c22785cb0bf621542ce834b0f060a6420a854700be21dc17189fd0abe08c40aa84d705a5151e39985470cfd157e0c686b90dae09322a3c489009205521a5c23d034603c438a834b108114a60f2894903d628ba289c127230e01240aa8d7d09ae4022184c22d053a0c22285c7330cfe122402680491add134e2698e75072639c2269c397072239ca1d3c3a7101a134c4f342e3872e0b8a26bc1550c3a362a269ce750c3a39e2239ce430c3a391a20ac12708520e740248681082a0e4c776439d9962351c0a98d5c824f0e7440e812688cf186c20d847287d302641f481171cb202fc17e83e9231203443fa4461883617ec3f1442f8c360dfa1f4c08f0cd6138406883e901310fd60968b86805b00c4016837f010a04121f4c47500f60e2e7a6861b24fa0dfc176c0851f0502fe05f808f09ce19ac19a80e7a2c6439a05fc08f09ce19ac3238335032602649a4838b011e139c33580bf054e058419a80d10132458c0738437001611d2073c09901a2058419a80bf107a051c0a5840b011e139c335916308360cf415381b90792058c9a4864706560cec0c187a7104611fc47d83e9085e1e9410281d91f6e167c17683f501ce24d44c289c481cf451c073893885db0bb4155914712dd10be21788010ffa2c8c402442f85da1f7a205c61b15990fa69a4883d054e06e4294840a817f4d2404784e70cd6191c19a8193013202fc1c5c41b22c6447c416844e864b134c1fa40bf811e0344273833b065619ac0b180bf067a08f490d9349066a458c5b58f090a520fd205fcb6b26a2023c273866b0c96191c05f8437252a))) (q (ReplayFast.packedGroup 6 0xd440bd80750972007472c8860808313ec27e8551000a0d448f380150baa178428089b5036a0754344843b23b62edc6008a5718d62e2c5248c3d17c60a84220401f806613ec27e855100020bec280840516d2449407183c5036a0754198866b098e044417c817b23b6470400a8005003e07ca019c335000200cc14282f505f60b7c2ff817b01d605f41018635098a131c020935102a20be402d83330cbe197404b92f70bca16242088433086a0f841f7912503a208cc4d584a10e863f0c3c587490c86133c4d48483137d016e01980eb00020bd410184c502a2131c17c935102ee18d40be817b051a0a1414482fb0bfe27d4199865f0cba025c20292f70c4e179403a859d20b210d428c4033840600cc00082f50083131431a80010bfe19740d1403386620ccc10183150cba197c00082fb0352131425c83c5098e0be431a822905ea17fc135817b02ee01ec9a8882f01e602ec121811d07ae0f6c2cc8151124e022c125887d00b60a0c0da829b26f610ac0ed8385008204d47f586930d3e03340778a1d0066069c08d80d1243244f404f8dc281df21f408e80bb024e0722066c0bb13fa34a426681f880b7249c05d82f505f60b7c2ff82950bc6113c23f89b5245e434415592cf10ba27bc02d927521be1e1c3c0878b0e123f0c7a086770b7a2bbc26790ab215d016e493805b01de34b413e88650199092e0e8824b03b2021c1be424ba226254482c423783de07840f38e848453080c00082f50afe15e4114420380020bec33541a982fa05ec0bb833303520cc44b041a9932234ac2c08231040607ac00781a8845317fc32e882e840716040f58d2b0176093436a86a9115e2682008c0bd04620042055d163015507e66af8fff1cd105668ee8af7174205645a741f381f22cbc64641d3810a021c16241cf8cc20cfa0e5c0850f4107263f59040813302641a241bb8836485433a8476824f08c4116812681a3034472141a79a1a36fc0a98e46834703cc72c41a184062dd42ad40bf8c1202fa0c2c17d05b9010e0b2814b042e0b742ec8042828b05144bc8e0d05423ac20c0c41b090d05564f68150828b25e414f829d1be903fe29781d280eb09d407f80748253219c53b8e0a819f106c23a80cf08ee4c34224412790ca356208dcd7501f235da07fcedf170613347118ec301623bd2016c6030c1e00b2078c41b08f102fe3028a24813308b40d3408f9dc610e476540339c0203e4701401f87ea06145af4001811e026400084c3003e00cc19989410cd500ce0008099017e1df42bb801f011e00cc19a8f490cd500ce0008099017e007c04780f10066026400080bf22f2130c5649287266d00ce3be83c10b0a130c2118941121a17dc1909189094a418c23a80331f4103c600f825681a336ec0a98d06817f007c000808f096219aa00fc0990952000600f93490001010e23a80570dd1000600f81670086000400f808f017e0cd4335918d06560264068841b0926458c7a485f70af211441b3800b242a176416e807a8087026400080bf011e010a068c161003d033e2e585d108ed02fe0ca801e806711d402b861b039e1ba2016c60b1445007e00f802d1f062da40168f83013245e48c48001097e125c23a8ff7071500b6016801f00024a8c4cc402d803e00b40198b691f0500ce047802d0cd60bdc9a886490c66026400f92a3000200cc8d185dd266d00ce047802d0cd602643248001212100b6190801f0002026425f84e9254202fc8c48f4d01d644c423a85cb0c363fdc0168032817f026400f84e90002424433482fd05ae0ccc04c801f2546174425f84e90b9611dc0b988550b9e1734000833112c20c84695844b0bf6002c7d08347079a0f4c2d785871f2244e44e8836f019e2c4c30e829d132d007e0688001017e45e400f8998817f03c406880bf0002023c04c801f133246247c1866b010a106c8c691630bee20442248367001601ec23c85d920c903c605f8001003e03444cc8a09011e19ac236833f22c60c44186832481a303448bc80d1003e02fc000808f013219ac31986490c9a0bdc20d844909663e0c075807b26a20214041806f03664a641b384610c364a5a068c01f017e0004047809901a2294c8d1866b0c660bdc20d933708c61f8a068c0bf0002023c04c804395aa19aa00fc0bf011e19ac02180bf011e19ac31980010132447419082f70c92485c72c88f7003e0344345845e81a3000404c808f017e19ac2138fde817f026425f8001092213c203acd671c6e37c472980b11c890006000808f200d000600080bf00ea034407f83290c9e03c43fa918901d6203a078c001017e01d406880ff06524a843278099107a052c21287ff1f0603c424340ff80ea000405f80d101fe11b44a640ff80ea02fc00080d101fe10ec4a640ff817e0004327833f02ea026407f80d108ea01ec03a87f51f06106c042842f090d03fe03a80010c9e02fc068830d028e0cfc824894c80eb00043278043a2c64a1a00fc181022e3962000c08f003e0002020c2e304de3cd41ca8f26803f19ac25a928680030fa400f8001066607e407f4001803e0fa418682c7011e19ac27084cb017e034404c845510e6010490d800123123d3430d8f83088a0214041811b0ab2217403a804312523e5433886810d86394471a8e6b0612390a021c85d031a1acc35c86a50d86017c0218877120a) (q (ReplayFast.packedGroup 6 0x46c14880ab0246202c10180cd06462c840ab801280eb0ce4004405f8012005c00d80748013001c03f801709f60cec0048f8f15fe06f40b082cc8013017c03f8009002e47bc073825680ff002432780bb24c247bc00b801b000a0d442ba8501014a431c043807f096e103a052c4fb014902ee05991ef000e005c00d91d906462efc02f8c5d0176055c8c98b20816710ec003405f8c9e002600b801b0baa15ec004832b0cc619aa004c00700be0024145833f062a006c33540098012017c8f7801704ad017e003805f051a1d540418f8280bf001c8f7801708760cc408d8009035206f4002803d19522f9461f8c9b04ee18742a64009a326001e003833d000e005c27d800901ae47bc02f80a5920e09340e44009866a001e00380a5018200240ac8fb10d420ce45ac84fb09fa22e445d88bf1132088429e80b2818348fc49540a5a1ba001a03ac5d50af6422c33540098666001e002803d09f647bc019807502b206a402f80c1120e07240fc897500120e54052850315f62d4412781250da6001c8df400983f22f9c5b68b2121da079400481250d1e206a03ad1ef0066017c8f780750bc200cc7c68b59002e0a4c6544075806647bc02f80330bc20a5c55940338036005c32785d50af626c4335401781a2005c03a91ef01be3ec42f082910065037e19c801681a301d400b85e101a20002059cbe704462c8204fc0df07561c3a03ac333002d00ce45e91b91011005e0b38033002e47bc03a92610c9e199411f809f02fa0cfa04fc00509f613f4156828b0182241c0e481f912ea14fc04f8be7164214140ab8b53115101d600d8017006647bc327843b000a0d443328075016602ec000893b232606f41358fa310c231348158a6481672efc4cd8b9c80eb15ec00283510b06178427d828b064e030416e80bb232606f44838075048602cc26688b6817700148dc8c29192a32748f189cb025a1ebc442403382ce00ca04fc4fb09fa25d418b89768067005c21d80330036027c8f78033002e006c27d84fd055a0a2c05d80e324c2061c48389cb039207e44ba80e1115622a4452904f20ed038627d890703920304051807502ae27d40968b21078a2cba060c00506a213ec0ea40bb803602ec43089f48177464c00b40338036005c00f800506a213ec27e8551237230a45df89cb06623104095803323ce038c57940338146001401e803302ee2e3a019c04b1fd9005e019864f02ce005a019c4fb09fa1544019805f8bc213ec280805f0371005e00b801b013e005c8f781a70067178414b8001237230a462e8be721da087444c4017925646bc8f78af30036007c002803d09fa0cc408e817702fa0f1400a8033238202ec7b991db20ae03e400b8c3510322d8205dd1c1006600545798005007a044459786e3177d027e0e7866a8037138c270801a80bf069c7c6401b8cd2139c0d185e100be09bc04f84d51256462400d80c118b202ec06891890bc213ec28080e105224dec13440e18346006c06084cb000a00f41a884fb0516221c8f091ef1216326c8ed92ba8177006c8c484cb00ea02ec19c80e0817709ac2f084fb0a020a449bd80ba81c3132c002835109f60a2c443863b23de115448591db025a075a068cfb1169902ee08d8005007a0d4403a893b1f462c9c5df80490a81004e0028c9500262c8204fc5d50bbe13f427f84d508ee24ac0de8385232a027c07788e4813f135427f84fd0bbe175423b892b00be09bc1c29195017600540d184cb00ea47bc04f8fb1067224ec405823703ad027e27f84fd0bbe175423b8385000a0d441d88075232a470428080bb002a00f427d80d1127603840dc826b013e32a2070c5e1019a0a443b740d1837a03840d1800506a213ec145813b1f26242c36481db01a109a68dc8ca8819b2184002835109f631341108a6680bf132c27d84fd09aa09bc495805f08a6462414681bd018209a42a8918308aa0334405901c819b046c0d18275019a09de00284fb00922d145988705165103360d18005007a033213ac005007a32745a580490d0109a60de80c1051a114c08d81a30996001401e835109f604448f7890b031a1adc33f87030092471c5ed8b450e0a2d2a0ebc005007a0d44340804d04d211c202fc92b09aa068c2658005007a17542bd85df0b0613f428084ff002a02ec23b8331064247bc19981bd04860e140eb81d9232a017c5dd426fa32624aa134d0971809091e174824684af3164126c00509f632a458f87f317c9092e27d917512e908a66118c01045e2d1a110c005179a140c62e4203840607bc0f18bec840731040f08c0483f308741108afa83e70a340dc41d5972641f491289748247001427d81228393001427d8b09179a1fc462e41a981462e6c0628af6834f00141a885750a0207ec86341118222455c0f28bc88177263c05d411b82361f745d941a3800a0e441c98c8e826b0eac8954127800a0d44075843b07be4642008c21f0021048e5c98ba115ee1fcc5df411d8c9e27d203ac0751765046e097812d173904468ab8c0681df1f945a440d1a3c2001401e80a3019b1a0464d40bb9766048c5b840759632055c628405b899612fc25e401f866a007a020c07300e24e0a019c033173a04845b84033823e04ac5bc401f82ee0ccc00082f505f600cc2bd858309fa140400f866b098e0c5426282f9066201040bd82bb000a) (ReplayFast.packedGroup 6 0x5c2004071802e1c4a037c0170e1d01b600b86ea80b7005c3804057802e3fba02ac01704a1014e00b83bc80a3005c20f4025802e0222010c6350c32033200cd1b309460ed452f4017802e19940124017802e1ee442b888f108a006444a860d138640bc4318793102a053c33988272296097417583030ab900660288057045200644228053037a005c02a8a6b01c621fc40a8ebd054a07046c3831d0fdd0066010801900b6005c54b40218032209c44a8839102900663dc8001098a01bc036807100e61f5417a87b90002198432e806d00de01c426280730faa0384332801904aa0084053825f030a01fc02a805104661fba03fc5850af2016c11489f508620f8a02dc7b90047000403f805b02fa13542fc4017802e12fc111401780460084012855702a2009400b805100a6131c4c940258556225442288151516195c3c988271f8e053c8558862802f059c00b80250aae19aa012c0170f7201bc036800100e201cc0b287d505ea3e6c23d866a802f06043dc800100460084012805300e201cc17d89410816156403787b900da0004038807302ca1f542fc843b086e005a114c2290cd208a43dc807f045208b427792a0845b01b4039840d09961ee40368023004201cc1868151097a12b4204422980da01cc20640e390ae08a44224019863200643f080e284530db443f422389220602110c6130f9908764ac814484230004466420f85d64c948a542078002236a101c5990e2d08067908ec5045a3b820fdc4c3128107e6174915e83e7172c46e41f1850a02ca0f1c001123d075e0cc923883ab09ac00041cf875a201a0e4caa71159070e1a39108837b145c6ab41b98f5a19642df85c70e86128c2b785670de506a6181860f05a1069e1fb8abe83471fb49b04075a13601d20cbc62b0ebd061e17784ec8303014c812415f876e164c12287810bcd056e00484f082b30bac7b3820b02af1bc4167874326e905562f184331f1904de34b8570824f231c3e988f4824726cc18b89b680eb01d4170411d87a60f3405d411b8bd245a2088c609055100263348008812b025492f4005800a410a07cc00513c1031e00280c681e7001497b40ef800a1e32076c0050d0d039e002925c81c700147f340e1800a158206fc00501e50346002846a819b001486940c1800a03b205fc00508d102ee0028586816700142f240a584ba234a004c4b50cce0022019c59111c1002625580330cce12ac00480a515b2260452740a580c20aac2f480a501570bac04d40a5946a1644023406180c20aaa04dd0df0f023f0c4b940098002002422284d50135028e04e83ca81370bd494387f480ff132c25f863a80eb22d444e82e51131017e10b87bc8013199c2558009006723f447080331239002615584ab0996000431d85ff003a377407b8009156a29b456c8a29076a195c527830d080e429c8378ad11376081c4be83070b2a1d8a004c4bf055612ac004806100be29bc5038657146901864b88ab680bf17a481b878b0d621e047a08fc30f0e1c243c4871b0b22132c3b6804705d63d143b4815f02b6106420b820f0422026c2df851b031a1acc33688931f96210a023ca511f9628e2004c005055617a420d80010bfe18e41868407214e41bc17a804104be002410385790b0a0d3c1bb846b21661c5c99c8fad067e1e243c3878b055a1c24358862125a20bcc0af809d14c229a43178a5880830c3417a814b02a900ce48f8fcd11cd007e2e985d90302377200bc2f504be123c7c681fb064e41bc10b8579218d00568268773067d004e2d388e68013180c05f4007a5b615942b140058012004c00391ef194a005c19e8015000e308c00291b8802b005c0038060800b00141ca8017000e00f42ea857b09f613f433592a906760cac19a8c3d18d6198c62a91af02da0bc400a8b8b2382070a00bc007176e005c00985db000e12cc54f84550082015c5798053002a01540238007000a00f45c58c011912329408f81e30686147400dcac70ce1005e003800506a21a2c00b91930f3d005e004801300360eac10091a1000e2c7400280090d1604f400b8ca5072a2edc051803d09f61404611801f051630f4095875503e23004026869d03e6315200fc007000a0d447bf824a8037001c004868b000e324409e8017176e001465091af1912006c0028343000e3244652839501460d4c37a872307fa0fac0bd8b4680370f1c0938b1c802f001c5db80a3000a00f427d84fd247e47141d791f11846155440381db03fa30f4600812b009a005c3c2904122ea08ac8ef8228802f001c0028389072232240718c908027002400384db194100260cb8007800e01b40098033003e006c25b8017266a002200dc007002600cc00b801a803f001c009801f0067010402b80530baa177c27d84fd0eba2a7c8ca885b10a2214c29e8ca8803f005c00384fb09fa1f1c3df87b50f6e006c2f490770c0a14f423f9166802f004c003806f00da01c403985830bc2007c0c280168037141c020805700a613ec27e87ab0f7e1ed43db853d026d00260288057008213ec27e87bf0f6a1edc00487a8802f129c3ea401389c6001c028805709aa177c2ea875d0082014c27d84fd09c2465442d885110a620dc004c53d0e21001e004833d006647bc00480171f62001c9308256800f002402f8fb1006647bc0598007002e006c2f091d900ea)))) (q (q (ReplayFast.packedGroup 6 0x1a9438580e916f6012c02b84f909ee13d4072866d0116018c035807d00a22ccc604808d160e036401a8c2b013e01bc62583a118920fac1b8403581d22dec0f381e1006a2f2c5f788591885018e08d8b9f0df61a8c38386c101d22dec03180c90186032c6048b071896025c04f80a1185609ac629806707b202a45e5407d81d22dec025805700d60144604807d02f2310a03ec0d301d22dec90380e5115e0a946158bef04761b1c8898c5b03d22f2a028cae303d6077c0f681e518562fbc62d8bcb250606642a2852d04fe0144059400f82362e7c37d86a301d22dec02b800f16ae039407e81d501f5003e27a80e916f61bfc3858125189200f437d811b173e1a9434887070dfa012c02b810b00fa04ec615805f18b6044c03581e703c207ac5e58bef1812066429780ff047208ac11d8c43166622bc00780ae824b115c1b94113818640b4583410b82362e7c37a87310d6a042c583809118a647b408980cb1895044e048847f173e015c8f6800918961334092410b9f0609ac2ff8c5318ae046c23f800901d22dec02580570df600f45cf80c300d61bfc37a87310d6a1a4427c84f702f62ccc2b8808d0cda049408d8b9f099a312c11580e916f61bfc253847f001210cc37a87310d4a1c2c38386e500ae13d408583730916044c62481bf05622fbc61590070ea60a047be410b81d22dec57184550216120c26482b90cba30ac14080b2824b12240c5845505f1047e0748b7b09ea0e4c1c883950712313c6258c5b1892050406e81cf027e289c5f78c2b03ba2f2a08dc16718ad03a60bb8c5681cf10dc629401b89ee13d41c6801a814b025c0c440a3868e44e428692390a5e067c81480ba812f054c583926118a5020e82e8c4880cf13e427982730359017e27a84f30c3a07bc1cd854a80af015c5cf811f16f604945ab80e9025a313c03384f709ea13cc8c1910b08aa10fc624870d1889015e19d8c2b02422dec0b68c5680ab106c23b847d09260dfa022c617007f0c3c07c402d8bd200fc02a877b0a76011401640558bd21ddc7e3867300aa240c843849e80ab053c46f87770ce6427c4718775007e17a4315860708aa40cc48984f3014a172201fc4131206053c46f84830c0e00fc2de87771ebe19cc26c88ac807f14ec01f80458b22162c4719035122500fe2098903029e237c2e385e9115a082c0fc402d8bd23eb430384830f0e1cac22c85e91f5a181c241811b0f0e1c2431181ef0f1619dc39587cb0f920e3c241860709a23fe485184ce803f051c02f400b89ca0022003c42104ce02ca002c007014600142a882f722c619a41e48665083600b4155800b003e17ac18691410b4214f47f88b530f2e1e543ad87090eca148430f836908fe00fc02290650bb22152022d01b09e6268c4ca892d0b1a142414e87a304363bf201fc4f30eb2250c503858f076a18b200fd141142614f43ac89ab254e006600088fc80170aac00280a3155e0bdc8b18669079219948a08a670b42213a002c2f70bee18cc003841b0c3602cc1338005001645fc1bd832900bd002e00286330bee001c20d861b0166099c13282f701460c3402f837b10aa124c24a90d100aa074429b40058c6617dc003841b0c3602cc133840705ee028c8b18005064e0684824800b03ea49b41bd805e801743dc0e9841b247600fc6ee800b1075001617b80a3000e00147a486330bee106c30d80b30032007c1bd8150803f099420382d905b60cfc0b185af03a249b45b192b521a2015c0b3801e80330bdc003841b0c360064186833f02c2059c23e40198146001c002861b080e18cc00c80450bee106c05982650a62149c1f640458c6617dc003841b0c3602cc133826501ce1cba00cc30b0426254a002c6330bee106c30d80b304ce099420382f722c615cc2bc864b089a0064041800507f6002c8be830b12a5006630d855b216214cc0e887150616025a003c665000e000409382f722c60f2447e80131f8a0062003c5f705ee18cc022800702a9011612f80a30cd20bdc33285f906560c9c4518291136a20f40da40078cd2258c05182f722c60f2400380a305ee20f40229163214e097c9be86690cca0c34120404584be0bdc7c682c1008909068c18405056a13244d58a73067a4ce2003d0a70c02006439f87430e561e6432c86550b520aac4d98995134e17ac2418413000e0a8c7f040a385ee458c2fb83c90c66463415390a70482090c12281550bae180400c87410e7e1d0c38d872b0f32196432a82ff0b52200c155906f1346269c45881470b0a028c87c90c90081055612f80b301f20c9c0aa424384860916153840708360c340a3906f008216141af85f5069d090e3348962848319a4554896d05ee458c53088fd04821e5c38d8f7514f909061e482ab054e429c3f489aa846f08dc3328a4e846f08dc51e83130b620aac51c8a4107e6427a11bc2ab0482199c11b42418cce2814521423f87e2154c38f84ce846f28dc84f878b0cee0f1424184cb0fce133a116c405076108a685f88a6844717b43019392837b135427184e709c2056a0c2c25d059106062f48240802f005c328415b802e056a004c0170011017e00b805e813f005c04f4041802e010209fc017027d05f600b87a481f3005c07c4165802e27ca0a8c017111503be00b874681c7005c07740cd802e261a044c0170e9501fe00b872080e7) (q (ReplayFast.packedGroup 6 0x2be401d80c915b613e4279918904d606b435e867b01462c441c68068807b13e427986c50d7a4624135828d035a2be201cc1eb09f213d40e381c5053a08bc585817f15d500360958037018601ac0068039026201b401e8be915c2078400d8067182900f609581eb088a030c01b8bff15d2006c0338c868037013408c801a807311145c4400d80be003401c803d06662dda01ec05f16e600340284039826201b401c813109f213cc7c1844504d606b435e86d31842087c85c403980be11145f0400d83ce01f45b9813100d9000e0088039000611145ff400380220c8402f8003001a030c01b812100b201b41d4807d01aa01bc0258063007a10fc5ee404b818600dc090804b09f213cc10f81ab0d761af435286b50da619ec124808b00ae020c57280a28117022c118843f1685022e21f8c688107012c09086bd0cf61ad435d86a5007a015c631406f80be01f4061803702422b8421f80a3183a00f460a405980be0034001833300b201f4037844515d2028a03ec1e703d62f12037c0c3006e048401e8c1500a22f5202cc13d00b1015e09080570cb5018e56f80a317a9003601c8003066a04845ca805f1722079c006833317310036031813d17622b7401b80c50019018e56e8037075202e4041800d807a028c5d5400380720eb457e81f700062bd406e81390049000e034803915fa017c57c81e7007604840318b01063e2c2c14f8003017a0034575406395b60484064803d01462c4202fc28d2611000e27b84f500be2c441c6803d08ae000c07a405f95b6028a01cc1210096078415080390d0a1b84359806300be0cd457a80c9057a0adc135843f162e444457c803b00de19c202fc2a1075a01f402f808301ba04e401281fd09ea10fc9a48bdd04d616ea041c43f1761017e01c80370d0a0784090804b018a19c437082a1007a020c02f84850579017e045890926922eac02f8bb8811700e434286e105420784090923c810700e434286e105420784090923d000101f601b80390d0a0784090804b018a19c435986e105420af415b826b087e0164037c48500020dd2031c333088a308202bc4810319004658680110666304201cc1e100dd004601c801116fe012c9108c31025607ac062803700c604f463a803d18de040c02b81d717ea0a8403786850dc21acc33882bd090a00040c7406f89f213d43a64057818a07ac27c84f317a2087c02b81aa80c707ac06284f909e63e0c135828d17a2087c0d680578d7a1b4c1274011a44230c40f5813102ea3e0c62f826b051a05cc5e880111675013e007803500160ccc0278b0d1822015c63a8c1115ce031c2e5917909e60a345e8851910d9015e58680c5006e31fc1cd806f174e0cbc618812f00ae018c0248169167501be63f806f066230c2037c12d07362c340628037055a015c031804902e62cea027c0350016013c2228b1a80d310fc58b404f801e002c0278065888a488461d404f801e0ccc005804f00ca01ac23f8335006e2e640628b6f009601a2032c0c300d604bc1568037088a0194651405f897e4172027c04f00be10fc979405f825e4624135828d06ba01bc02f861d0e721b9c15f406f977a05b4653404f806e030c222806b009e328a035c43f00b3111464b404f8256016464f804f0386321a034cbbd176204bc02c4067a312111c14280d12305018e618806316fd019661d8b8900c7012c02cc39b00af07bc8d8805e8017002c5ae405189f213cc10f81ab0d7a1b4c85c403d8096115c00d400b96ce10dc1e8800b080900e619a8ba6806b00d49308c78806b036c1ea80ac801f003c02b80510016314a007c0e916f600f45ab80e500ae313c03180590d4e13dc27c80e916f600f45ab80e5006a012c337800f188a01441d28817160e02346298b3307a2495201ac00f188a00e401a405180a2313c02bc00f01ce3112028c057173e003c6228051006b00d45ab4051801e31140748b7b00a2315c0748b7b01ca00e40078c45009613e427b87670d4e19bc0458c53246e2c1c046817b1665015e62583970196133401e8b5708fe015c22a80e916f603940c18f9d18a6002417c405781d22dec3b386ad00ae1ca42444063801e31140748b7b00a3115422b8082807b003c6228035888a314a007c4f709e6003c01a8c4f07260d5201ac00f09ee13cc1aa803d18960eac0288b9f0282037401281db006a2d5c1ca8389023e316c62486c5027e289c35e8c2b00ce2f2a028c03d1896014426f8c5280a3314c0288b0701d22dec01a8b5701ca44d452a4051807a04d4625403d89ee13cc0078878806b00d462d84f309ee003c1ca8354806b13cc27b800f06aa0ebc09e84f909e601a403283910712312c624806d181200d45cf811f01ba1b140128a270d7a2f2c0d681ab04d6087c0db8b06806b0ebc02b80351666035401e86850d6606342658812806b04f40368c09075e03a45bd8035019a201c61580b117dd00d627c84f501b62c1c01a8bef045e04dc0e24035a21e00c491c400f8e0e1bfc37a86cb0d221ad408d8b9f001e0e1c034806507260e441ca8389189e312c62d8c49006a30240528b57007a035406d8b33160e15c4115822f112e2fba01ec0e916f613e427a813d019a201c615874d17dd00d6007839518b60e446258393189e314c26f918e801f003c627803516ae10ec6294035807a1bec0078c4f0dfe) (ReplayFast.packedGroup 6 0x21e0028a2881070014565407f800a2a3203ec005137501ee0028ad880f300145274075800a2ad2037c00515a101b6002888c80d700145364069800a25f2033c005097100561d6801480cb001425c8491001101761db8f630f121e0433c819680b343a486f8944808b17ec02240058cd2001202ac0c1245202ca022cf65207e0112027d36715b1010e24886670976053c01584ad001201940ad8b15077e02242bb800100fe17fc83191ab0ee206c41c09352807b162c488403b800a19aa01cc14310e100b62ff81f08027001401684b8800b004c0008004802700e401e82fb0556458c0098657140e0aac01e8657000a0bec4a182e7013a00ec83d8a128077458c25892b08027004c00282fb22c61f9c0214013807a0aac00988471471004e01e865300c100160028013007622f2009c00526ba004c45888db007a16a41558603060a08347de87931ebe40e2009c013000b0014470401380aa084c185804e800b004c2cb805505ee45840024055807a194c58a4013807200f4155801311ce244446d8a8b09e61e5c95688a6807b1ecc01e8665079218cc3688595013a2944173820b00aa192c3278059156e4e6402e80010d9e167c11380f3034a03ac03c40598962015601e83c5250e1b441e4866514a20b9c01e809d1a420bec0004043896225049438167080a282201ec66514de078c01dc2fb22c500c63fd89088057059c01581950cd60cd48b1802b0062000419d8335032a064458a803900be051c0a7810509720162015c03100be00041958335032a0cf40c984c721121b6433288b1007600ac05b803d029e085c25c8a18807b247401985f100ea18fc3c08f4125da236a01dc32b02c200ec1958aa50afe131c19a816101ae010c27583e48057186419584c70db2058401580548077186426386d926ae01ec02a403186760cac19a8161067a064c01884c721121b64332861926b6015401580b712b200ec01a821c807700f44ca8099011d00c6033833503f6001419a806703f601ac8b1863306760cac0b08195067a060c1558b0f006201a4030803b22e6098c037816f00da073411e406d810601b451a81ff147101be30d841b081611dc23f806f00fa020e5158a5114de25fc4de830102b901f6591806d147101be10a89528077019c0ca9141066a458c035833b06560584030803b1ee601bc7f887931f8e2132037ca2b14a225fc173814480db15ac0dc403b80ce0cd419d803100d2021c2ff832b067a0a3c8a7803b040a0764036912102c6462a036c41b02c210ec0b384768077154447d8445231900c60c98335067605840c88031229e059c0dd403180ce00c42bb85970c9606d43be9350806305840be803b1ee6019c0ca914109260aac587806b066a458c31985ff06760cac0c18f4922c201840368031005209840d881650aa211140378475029201f44bf895b03fe255203ec083120a28ac03e89fe81071f3c3f3807d85ce10f2037c0bf045901b60b0817d0076124c0da83630bea059c23a406b80ce00e458a406984c206ba033c1950cd50196004877e80c714ec0c0405f800222f202ccf0f1bce09c477b4057837a19aa024d03506ca16641298b6507cd011690d8048805b12bc47e804500ae0164031805f115a12d448489230bd242fc3c4875b214e22c4469802d11ea101c48c8fa90a7640d467d404580b20b1c031883500be00848538045116201943a087430eb61e2c03388f3119e245c11288e880cf17a41144065a36623c2031c05f117a229c1558f630f0e1b6c17788cd021e01440d28f651221017e25b891c80b312dc48e88db114e082c1748f6702ad015e02c84af00ae226c46485931055015e02c84af0c1e015c450906d1151015e3078059095e164c02b88b10ff23f743c98673217e16dc2f48f5311fe0edc474405780b2164c02b84af00be018c47f85e9214e3eb445e878705de0abc12c86db00a2061c0d28f6511f1018e02c85931f9623a4307906d00b1017e41988d680b312dc49084af1202211c4754057896e0b1c05a82c7096e015c02c805f05d21a3202fc30304ba183c4144059918a015e25784b700ae2324163803d15d9015e2d382c7104a2a9a024c539251614d201ec03d009100d601a8b8080a317b413c404f85960012003c639000d013617589728097014c071404991862344174889a807b00f41758946807b24f41798a028077106c2498379107500e60a78004801f04a40074037924a2d6c9214035806a0bac173897c806b253c1798a4e803712d41b282530b3245ec03940118922033a007ceb9025238541508eea801b014c960400b8286126a001c035001e002c027801100ca0044001800d00360cd45b7401b875a13d4279813100da006c5cc80dd0266073c8c481fd17d209ac0b58169178a446c60682351659006e01c8171018a00dc0f583ad09ea13cc01d801b051a07f42889269033a066c09989e30062111c21a8add22b202cc292811c803704c45c88adf01ba073c033843f17822f545ee812f003500ee0f58445075a13e427981ad0d761a1401d8bff03ee04cc5da403b83d613e427a81c7038a0a74117803b02d605fc592403b974605a459b403982620eb427a84f315ea037409981cf231207f457e826b02d605a457c8931223500360068af1026201b4580812b03d600f401c8afd07520354575804900be))) (q (q (ReplayFast.packedGroup 6 0x17a400288cd140e27fc5058995135e2882012c4c32076053c0028a2b119a281c4ff82eb21ae1e047a5825b1415003e0078a12803b00147b590d7155e001c530401b8c82001200bc005134a28144d1400f829e00dc00784cb0979003e108814f13fe001401b82eb083a28442ff8637142e250c00d8a0b003a02cc00b8a07095e05340078450802f005c002401b942e084400d8943000a053c01b89ff05d610745088637005a282c00ec601000a00745159357002e281a00ec5a70ed5006e002814f006e27fc1758a110036022c787401b942e00142578a071416005e50282aa8027276c17888fc801b001401e88bd11e2239c2f888fd22da0012003c00d000e005c7b2903503fa0d9400984b507ba112c24c894b00e61702009d035000e006c00e83bb1eca00341b280131296112a009c0010025007600d8f65206a07f400381b300520d942fd859904060e041d6834c8037005c003801c801b005c0038f65206a07f4006801b0ab2007601d86170b5a011200dcf65206a07f400381ca801b3d9481a81fd000e005c0e584b51eca40d40fe83650ab200340f9813d0f41003625a8f65206a07f40d9802906ca01142e0842d0806029a003c007001a00d425a84af0026005c81a853b000a006c5548a4302b225ba00dc005055617a486f87870f021c247e1877b1526013451e400d9eca06c481a81fd06ca16640068a71089610841d7805304a60f9c06d802509322da2006cf65036217ec080810300a6006c02440078c72005c81a8599001a153c003852b1f12149c070805b0175001e00b903506ca17ec17a804b005e009c0038101003a05941ee84b50071012e7b281b1029603ba006cf65036240d40fe83650ab2252c1d683a30019005e7b2903503fa0d942cc85fb002e012c0d884070ab2252c41883ad001b007407780910019012e00b841b1eca40d40fe83650bf60154227804b0c360bb42ac404b86ca106c2fd8055089e462431c9035208a001c05980f1010a099410185270095015631c841b1eca40d40fe85fb1296186c82f80b2802f3f8c01d90351eca17ec1b2801700aa4c7c4a540558836416c22780570c6a186402a4017802e3f8c7b2903503fa0d942fd855910460a1c010803a802f3f8c98f803a800b023c035806700f6001403f861900d201d40009089010e005c03e8079013a083402c406780ce194c01d406b80d201d4043830d062a01e40d4807a80cf199c03d82ab014601ac17f808f0cce01ec0338001010e4a44183807c80d7021c333807b00e21e4c7e387950e121b7c3cb875b000a12fc155806900ea1e440358fe308361244041806d011a429c203807d251a01ba036d09d0222041c0504069811e0004034807b029e028c15540698c6e001421185ff0986053c30c908901da01e405780df00fa02740a682610ef21bbc3ad80690b5a1cba034c07d010e00140378fb90382088475d836922890016043806d00f6001418d800b01f201a2036c08900da01d404985fd00f9024e00290a700d101b60a7800480d30004047400580d20014155406980f2022418a8667012e024c36c84c5055602a403a807f0c2a026403693430f821cec39f87451f860da41b5872b0e121e3c3a492cf1fc2134429d81090b6a0a7c15890a30c7a01a2049c07f0112199c04b806f0152024c9ab823f00d5024e04480a900de01fc03a80ad0826027c396408b898a00ea040c1f3089603840824071a1b20aaa033c2df010e023c00082f500d21e6c03c406385d22c1202cc10d260901464ae803791e20164454805111b600dc46d805900a2248c3cd88ce80b3014446d80a5039200dc2c9891f0bd2181c32b846f11890146473866712124c9c02889150556120c502862511c224449ab903500c623f2028c3150cce242499386d9098a0aac47e8607090606049b687c08067023c15585e916fa053c46d88e7037a242418a84af0066238401884051f5a2814633878111e21d842d888b0803f170c2df8fd0801f098c1308071068e03ba005c6670c32258c007800b1286014424188cf01160bcc02c87811f86007c0a78a14803f120c9a18a0c801f002c02886171442053c50986111415002e2ec830f016a014430b86190c02053c32e80b700020bd48378217003e051c10c800b00ce03bc1ad838301020e7c049854280170c3c2ec86010c2e014405a814f0cba02dc000906f0b0a0bd400f90a712b218642eb800f0676002c1618b39012a262a007c6190ad2460c00740b780263c8405b906505ba22c49998ec504020a745c240b785be0bd445e82590be219042a488fc8017408c00540b580a2185c0a7806f015201fc308807480a318644b286170c322a7405c80b5055602dc87587870db61e243ad86cd05e60c3c30c85d70b9628444d3820904424a347d48369153614ec05e81a500a23d1c4ea8a5f05ea0cdc00f40bd8a2a15e48378000817302dc8538000816f186447840b58c324cba058c4131bbe1cfc395818121f20ecc5234065895612d4265895d032a0192057c07904ba021a056c09700ea01ac044807f09ba01ba027c23714690016002804e80af001402b4037800a00da054c005034d02960028924814700149b340a1800a4aa204fc005126500d60028034813b001493a4099800a222204bc005157d023e002891c811b00144f8408b800a28b2044c0051541) (ReplayFast.packedGroup 5 0x3600188e6801300240018a388013002c0078005055617a40558b148007000c003866712fe212400740038006001c00285930012169c00682ab249a0bcc458400d8b4e00142c982ab249a0bcc17482ef11b6429c02f40098cce00144de8a2b055617a40048a51214e078a004c00504ba018a001c0030012001a005c667000d0026265866712ba247c15582090b5600142c9800f076e18ac545801f0e79000e00386670922106c25f85ab0056056c00482ab0022045408b80130016001415585e90cce12442d58593001e0edc2ff909120b62c5401a80f706a2000c322800c802708ac007849d061a0204005825f05ea01041fc809526fa0d6c0d1823280170004002891f00be23341838222800f003c002800700764224009800b0002017c45388b100ba239a009c005055617a498f801d2112004c4ad8a0b14724cfc4d24013800a0aac2f49089001e004c49689b702be267a009c01d001e001400980350c7e1e243c08f41203e01dc4a74013801e00142dc8942801b003c0238004800f00ec4b18007006e0aac00680050bd2003c009809a801b003c002800d1479004e155800f000a0bac009800d816228e2003c03b0016258c155800f093a000447888e7001a1cec0038030802700141798964801f004c007802126ae00ea007c0210032258c010803b000a009400982ab0bd2006426283150db200dc01a801b0f121e1c38d875b0e12005c0278027001e29d47ba8964801f001415585e900361e047a0800f140a3d3c4ad4027801e09740028013055617a400c8a5f14b225544bd845b048e0a747d94017800a0074155800f0052005c013820f146900a6002801d0032003c51e820f134d009e002801d0556003c00b8a05041e28e2012c14f0025007600290b3000a001c56b4013804200ec0108aa900322a4c155800f000a17a4009801d0f0e1c2413689db001629043bd853b08b61e047a0872b0f121d6c241860912da082c0c2829f053a29f422e8fb306d24b3c558400b801600fa009c005004e2904005830f01f2004a010c025099600640104025829e132c00c80508043257447e4019804a0084007800500522adc307896d0b26006420390a711fa1afc4d582f305560c1c50d401980420062014c0250042106c30c80e1003100960108a41004a009e00282eb11f90096010801d0f023d0447e802114820014175802521122bba012c0610043003c021803b098240ec0a786192182010c98f8405004a081c4cf87e7149600840e08fb91d81009600282ab0bd20c548b284c10c32430412e8063125a00141068301201600ca007c00f14260094261903b029e0014844931f0556)) (q (ReplayFast.packedGroup 1 0x19484881010836112400282ab0bd245cc0058023001e12741868195214e0bd40ad80412546007400a835f1f5a26743c0936b0245002e0058003151d) (ReplayFast.packedGroup 0 0x10006282a000c00d0002001c265895d092217fc004863904be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24465 : (runProg 6 (evenMask 217) (s24465,get4 s24465 0) p24465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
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
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h79 h86 h91 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24465 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4288,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),(R (R Z5428 u91 91) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2067,(R Z6434 u46 46),Z2067,Z2067⟩,⟨Z2999,Z7230,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z170 68),(R Z4697 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1317,(R (R (R Z5734 u56 56) u103 103) u120 120),Z1317,Z1317⟩,⟨Z2247,Z6622,Z2247,Z2247⟩,⟨Z3355,(R (R Z7483 u46 46) u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z476 106),(R Z4881 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1564,Z5981,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6819,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,Z7743,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z5190 u86 86) u124 124),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1815,Z6202,Z1815,Z1815⟩,⟨(R u117 Z2747 117),Z6995,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4386,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1090,(R (R (R Z5499 u56 56) u91 91) u120 120),Z1090,Z1090⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6477 u46 46),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3074 u64 64),Z7281,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z250,(R (R Z4760 u78 78) u86 86),Z250,Z250⟩,⟨Z1349,(R (R Z5812 u56 56) u120 120),Z1349,Z1349⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R Z6690 u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3418,Z7567,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4901 u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6022,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2635,(R Z6844 u46 46),Z2635,Z2635⟩,⟨Z3684,(R (R Z7791 u46 46) u47 47),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z851 65),Z5234,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),Z6310,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),Z7076,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4538 u56 56) u103 103) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1178,(R (R Z5562 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u106 Z2178 106),Z6526,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7428,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4797 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1431 96),(R (R Z5849 u56 56) u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2439,Z6737,Z2439,Z2439⟩,⟨Z3495,(R Z7620 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5095 u86 86) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1659,Z6078,Z1659,Z1659⟩,⟨Z2670,(R Z6879 u46 46),Z2670,Z2670⟩,Z3738⟩,⟨⟨Z935,Z5312,Z935,Z935⟩,⟨(R u117 Z1917 117),Z6349,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2922 57),Z7118,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4634 u56 56) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1270 121),(R (R Z5683 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6570,Z2220,Z2220⟩,⟨(R u128 Z3247 128),(R Z7450 u47 47),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z384,(R (R (R Z4845 u56 56) u78 78) u120 120),Z384,Z384⟩,⟨Z1505,Z5906,Z1505,Z1505⟩,⟨(R u128 Z2492 128),Z6787,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3581,(R (R Z7682 u46 46) u47 47),Z3581,Z3581⟩⟩,⟨⟨(R u79 (R u77 Z732 77) 79),(R (R Z5147 u86 86) u103 103),(R u79 (R u77 Z732 77) 79),(R u79 (R u77 Z732 77) 79)⟩,⟨(R u106 Z1749 106),Z6142,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2725 53),Z6939,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3801⟩,⟨⟨(R u4 Z978 4),Z5401,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z6385 u46 46),Z1972,Z1972⟩,⟨(R u121 Z2943 121),(R Z7159 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4178 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4310,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R (R Z5456 u91 91) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6453,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3003 57),Z7242,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4713 u56 56) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1326,(R (R Z5744 u103 103) u124 124),Z1326,Z1326⟩,⟨(R Z2264 u42 42),(R Z6638 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩,⟨⟨Z503,(R (R (R Z4885 u56 56) u78 78) u120 120),Z503,Z503⟩,⟨(R (R Z1574 u15 15) u32 32),Z5990,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2582,(R Z6825 u46 46),Z2582,Z2582⟩,⟨Z3641,(R Z7756 u47 47),Z3641,Z3641⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5204 u56 56) u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1822 4),(R Z6217 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R Z7023 u46 46),Z2753,Z2753⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4410 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,(R (R (R Z5504 u56 56) u91 91) u120 120),Z1102,Z1102⟩,⟨(R u121 Z2126 121),Z6486,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3078 u64 64),Z7401,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4765 u78 78) u86 86) u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1364,(R (R Z5819 u56 56) u120 120),Z1364,Z1364⟩,⟨Z2342,(R Z6702 u47 47),Z2342,Z2342⟩,⟨Z3425,Z7578,Z3425,Z3425⟩⟩,⟨⟨(R u4 Z561 4),(R Z5059 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6046,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2646,Z6851,Z2646,Z2646⟩,⟨Z3696,Z7806,Z3696,Z3696⟩⟩,⟨⟨Z885,Z5283,Z885,Z885⟩,⟨(R u68 Z1860 68),Z6318,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),Z7080,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4546 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1203 u32 32),Z5576,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2183 106),Z6541,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u128 Z3197 128),Z7434,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4805 u78 78) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1469,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1469,Z1469⟩,⟨(R Z2448 u103 103),Z6742,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3503,Z7641,Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u77 Z638 77) 79),(R (R Z5101 u86 86) u91 91),(R u79 (R u77 Z638 77) 79),(R u79 (R u77 Z638 77) 79)⟩,⟨(R u65 Z1692 65),(R Z6090 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,Z6891,Z2681,Z2681⟩,Z3758⟩,⟨⟨Z944,(R (R Z5336 u56 56) u120 120),Z944,Z944⟩,⟨(R Z1948 u46 46),Z6358,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2929 57),Z7126,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4649,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1282 u91 91),(R (R Z5698 u56 56) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2226,Z6581,Z2226,Z2226⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7455,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1509,(R Z5938 u46 46),Z1509,Z1509⟩,⟨(R u128 Z2497 128),Z6791,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3589,Z7699,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z736 79),(R Z5164 u86 86),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1765,(R Z6154 u46 46),Z1765,Z1765⟩,⟨(R u53 Z2729 53),Z6953,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3809⟩,⟨⟨(R u4 Z986 4),Z5407,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,Z6401,Z1976,Z1976⟩,⟨(R u57 Z2947 57),(R Z7168 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4326 u91 91) u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),(R (R (R Z5477 u56 56) u91 91) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2083,Z6461,Z2083,Z2083⟩,⟨(R u57 Z3013 57),(R Z7254 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4718 u56 56) u120 120),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1336,(R (R Z5750 u103 103) u124 124),Z1336,Z1336⟩,⟨(R u106 Z2269 106),(R Z6658 u46 46),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3382,Z7513,Z3382,Z3382⟩⟩,⟨⟨Z517,(R (R (R Z4890 u56 56) u78 78) u120 120),Z517,Z517⟩,⟨(R u96 (R u79 Z1587 79) 96),Z6001,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2602,Z6830,Z2602,Z2602⟩,⟨Z3647,(R Z7764 u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5215 u91 91),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1831 4),Z6293,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),Z7042,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4489,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,(R Z5508 u91 91),Z1137,Z1137⟩,⟨(R u106 Z2167 106),Z6501,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7412,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4780 u56 56) u78 78) u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1403,(R (R Z5828 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u106 Z2380 106),Z6720,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3456,Z7588,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z574 68),(R Z5076 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6058,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2658,Z6861,Z2658,Z2658⟩,⟨Z3726,(R Z7833 u46 46),Z3726,Z3726⟩⟩,⟨⟨Z899,Z5297,Z899,Z899⟩,⟨Z1865,Z6329,Z1865,Z1865⟩,⟨(R u117 Z2847 117),Z7098,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4600,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1213 96),(R (R Z5583 u56 56) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2187 106),Z6550,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3209,Z7439,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4811 u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1473 u13 13),(R (R Z5864 u56 56) u120 120),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6753,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3545,(R Z7656 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z5114 u86 86),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R (R Z2713 u120 120) u124 124),Z6904,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3778⟩,⟨⟨(R Z964 u91 91),(R Z5365 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1961,Z6369,Z1961,Z1961⟩,⟨(R u121 Z2933 121),Z7132,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4130 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4676,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,(R Z5719 u103 103),Z1300,Z1300⟩,⟨Z2235,Z6602,Z2235,Z2235⟩,⟨Z3321,Z7462,Z3321,Z3321⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z4872 u56 56) u78 78) u120 120),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1519,Z5961,Z1519,Z1519⟩,⟨Z2502,Z6800,Z2502,Z2502⟩,⟨Z3595,(R Z7719 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z741 79),(R Z5176 u86 86),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1788,Z6174,Z1788,Z1788⟩,⟨(R u53 Z2736 53),(R Z6967 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3837⟩,⟨⟨(R u68 Z999 68),(R (R Z5413 u56 56) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2032,Z6410,Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R Z7198 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4361 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R Z5492 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2102 57),Z6470,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3037 121),Z7272,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4752 u78 78) u86 86),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1340,Z5801,Z1340,Z1340⟩,⟨(R u106 Z2281 106),(R Z6674 u46 46),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3412,Z7522,Z3412,Z3412⟩⟩,⟨⟨(R Z543 u91 91),(R Z4897 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1594,Z6010,Z1594,Z1594⟩,⟨Z2610,(R Z6835 u46 46),Z2610,Z2610⟩,⟨Z3672,(R Z7783 u46 46),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z840 65),(R Z5220 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z6301,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),Z7070,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4522 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1160,(R (R (R Z5538 u56 56) u103 103) u120 120),Z1160,Z1160⟩,⟨(R u106 Z2174 106),Z6514,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7421,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z334,(R Z4793 u78 78),Z334,Z334⟩,⟨(R Z1417 u32 32),(R (R Z5839 u56 56) u120 120),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2398 u78 78),(R Z6727 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3472,(R Z7601 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5085 u86 86) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6066,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2665,(R Z6870 u46 46),Z2665,Z2665⟩,⟨Z3732,(R (R Z7843 u46 46) u47 47),Z3732,Z3732⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z5307 u56 56) u120 120) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1903 117),(R Z6337 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2917 57),Z7112,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R Z4036 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4610 u124 124),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5659 u56 56) u103 103) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u47 47),(R Z6558 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7445,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4819 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u77 Z1485 77),(R (R Z5871 u56 56) u120 120),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2485,Z6782,Z2485,Z2485⟩,⟨Z3550,(R Z7674 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z669,(R (R Z5140 u86 86) u103 103),Z669,Z669⟩,⟨(R u106 Z1740 106),Z6130,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6933,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3787⟩,⟨⟨(R Z969 u91 91),Z5389,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1965,Z6377,Z1965,Z1965⟩,⟨(R u121 Z2938 121),Z7139,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4683 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1310,(R Z5723 u103 103),Z1310,Z1310⟩,⟨Z2239,(R Z6613 u46 46),Z2239,Z2239⟩,⟨Z3341,Z7477,Z3341,Z3341⟩⟩,⟨⟨Z461,(R Z4877 u78 78),Z461,Z461⟩,⟨Z1533,Z5973,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6809,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3610,Z7733,Z3610,Z3610⟩⟩,⟨⟨(R u79 (R u77 Z745 77) 79),(R Z5186 u86 86),(R u79 (R u77 Z745 77) 79),(R u79 (R u77 Z745 77) 79)⟩,⟨Z1799,Z6190,Z1799,Z1799⟩,⟨(R u117 Z2741 117),Z6977,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3860⟩,⟨⟨(R u68 Z1008 68),(R (R Z5420 u91 91) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2045,Z6422,Z2045,Z2045⟩,⟨(R u121 Z2979 121),Z7221,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4298 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1016 68),(R Z5429 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2071,(R Z6438 u47 47),Z2071,Z2071⟩,⟨(R u57 Z3000 57),Z7231,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4699 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1319,(R (R (R Z5739 u56 56) u103 103) u120 120),Z1319,Z1319⟩,⟨Z2248,Z6630,Z2248,Z2248⟩,⟨Z3357,(R Z7484 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u106 Z482 106),(R Z4882 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1566,Z5982,Z1566,Z1566⟩,⟨Z2576,Z6820,Z2576,Z2576⟩,⟨Z3635,Z7746,Z3635,Z3635⟩⟩,⟨⟨Z758,(R (R Z5191 u86 86) u124 124),Z758,Z758⟩,⟨(R Z1816 u103 103),Z6206,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2748 117),(R Z6998 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4398,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,(R (R Z5500 u91 91) u124 124),Z1093,Z1093⟩,⟨(R u121 Z2121 121),(R Z6478 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3075 u64 64),(R Z7283 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z251,(R (R Z4761 u78 78) u86 86),Z251,Z251⟩,⟨Z1353,(R (R Z5813 u56 56) u120 120),Z1353,Z1353⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R Z6693 u46 46),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3420,Z7568,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4902 u78 78) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1637 96),Z6030,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2639,(R Z6845 u47 47),Z2639,Z2639⟩,⟨Z3690,Z7797,Z3690,Z3690⟩⟩,⟨⟨Z859,(R (R Z5254 u56 56) u120 120),Z859,Z859⟩,⟨(R u68 Z1854 68),Z6313,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),Z7077,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z3958 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4539 u56 56) u103 103) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1179,(R (R Z5568 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u106 Z2179 106),Z6533,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7429,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4799 u78 78) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1432 96),Z5852,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u79 Z2440 79),Z6738,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3498,(R Z7623 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z5098 u56 56) u86 86) u91 91) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),Z6081,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,Z6888,Z2674,Z2674⟩,Z3739⟩,⟨⟨Z938,(R Z5315 u91 91),Z938,Z938⟩,⟨(R Z1919 u103 103),Z6350,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2926 57),Z7121,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4636 u56 56) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1271 121),Z5686,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z6573,Z2221,Z2221⟩,⟨Z3263,Z7451,Z3263,Z3263⟩⟩,⟨⟨Z387,(R Z4848 u78 78),Z387,Z387⟩,⟨Z1506,Z5914,Z1506,Z1506⟩,⟨(R u128 Z2494 128),Z6788,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3585,Z7688,Z3585,Z3585⟩⟩,⟨⟨(R u79 (R u77 Z733 77) 79),(R Z5158 u86 86),(R u79 (R u77 Z733 77) 79),(R u79 (R u77 Z733 77) 79)⟩,⟨(R u106 Z1752 106),Z6146,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2726 53),Z6940,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3803⟩,⟨⟨(R u4 Z980 4),Z5403,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,(R Z6386 u46 46),Z1973,Z1973⟩,⟨(R u121 Z2944 121),(R Z7160 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4182 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4311,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z5460 u56 56) u91 91) u103 103) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6454,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7244 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z175,(R (R Z4714 u56 56) u120 120),Z175,Z175⟩,⟨Z1328,(R (R (R (R Z5747 u56 56) u103 103) u120 120) u124 124),Z1328,Z1328⟩,⟨(R Z2266 u42 42),(R Z6642 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3375,(R Z7509 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z509,(R (R Z4886 u78 78) u124 124),Z509,Z509⟩,⟨(R u96 Z1581 96),Z5993,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2585,(R Z6826 u47 47),Z2585,Z2585⟩,⟨Z3642,Z7757,Z3642,Z3642⟩⟩,⟨⟨(R Z780 u15 15),Z5207,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1825 4),(R Z6218 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),Z7025,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4418,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R (R Z5505 u56 56) u91 91) u120 120),Z1129,Z1129⟩,⟨(R u106 Z2163 106),Z6493,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7402,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4766 u78 78) u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1367,Z5821,Z1367,Z1367⟩,⟨(R u106 Z2375 106),Z6716,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3427,Z7582,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z563 4),(R Z5066 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6050,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2647,(R Z6852 u46 46),Z2647,Z2647⟩,⟨Z3719,Z7810,Z3719,Z3719⟩⟩,⟨⟨Z887,(R (R Z5288 u56 56) u120 120),Z887,Z887⟩,⟨(R u68 Z1862 68),Z6321,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),Z7084,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4590,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1205 u56 56),(R (R Z5577 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2184 106),Z6545,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u128 Z3198 128),Z7435,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4806 u78 78) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1470 u13 13),(R (R Z5858 u56 56) u120 120),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2454,(R Z6744 u46 46),Z2454,Z2454⟩,⟨Z3505,Z7643,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u77 Z639 77) 79),(R (R Z5104 u86 86) u103 103),(R u79 (R u77 Z639 77) 79),(R u79 (R u77 Z639 77) 79)⟩,⟨(R u65 Z1698 65),Z6094,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2690,Z6892,Z2690,Z2690⟩,Z3759⟩,⟨⟨Z947,Z5339,Z947,Z947⟩,⟨(R Z1949 u46 46),Z6361,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2930 121),Z7128,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4650,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1288,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1288,Z1288⟩,⟨Z2230,(R Z6586 u46 46),Z2230,Z2230⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7456,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4857 u78 78) u103 103),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1510,Z5953,Z1510,Z1510⟩,⟨Z2498,Z6795,Z2498,Z2498⟩,⟨Z3591,(R Z7701 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z737 79),(R Z5165 u86 86),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1770,(R Z6158 u47 47),Z1770,Z1770⟩,⟨(R u53 Z2731 53),Z6961,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3823⟩,⟨⟨(R u4 Z987 4),(R (R Z5408 u56 56) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,Z6402,Z1984,Z1984⟩,⟨(R u57 Z2948 57),Z7189,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4237 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4354 u56 56) u91 91) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5484 u56 56) u91 91) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2095 57),Z6462,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3014 57),Z7259,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4719 u56 56) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1337,(R (R Z5792 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u106 Z2270 106),(R Z6662 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3385,Z7514,Z3385,Z3385⟩⟩,⟨⟨(R Z518 u15 15),(R Z4893 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1588 96),Z6002,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2607,Z6831,Z2607,Z2607⟩,⟨Z3649,Z7770,Z3649,Z3649⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5216 u91 91),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1833 4),Z6294,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),Z7043,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4498 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1143,(R Z5521 u103 103),Z1143,Z1143⟩,⟨(R u106 Z2169 106),Z6502,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7414,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z304,(R Z4783 u78 78),Z304,Z304⟩,⟨Z1409,(R (R (R Z5832 u56 56) u120 120) u124 124),Z1409,Z1409⟩,⟨Z2382,Z6722,Z2382,Z2382⟩,⟨Z3469,Z7591,Z3469,Z3469⟩⟩,⟨⟨(R u68 Z577 68),(R Z5079 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6061,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2660,Z6863,Z2660,Z2660⟩,⟨Z3727,(R Z7834 u47 47),Z3727,Z3727⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5299 u56 56) u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1874 53),Z6330,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7103 u46 46),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4604,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1216 96),(R Z5585 u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2188 106),(R Z6553 u46 46),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3211,(R Z7440 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4812 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u77 Z1476 77),(R (R Z5865 u56 56) u120 120),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6758,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3546,Z7661,Z3546,Z3546⟩⟩,⟨⟨Z663,(R Z5129 u86 86),Z663,Z663⟩,⟨(R Z1734 u42 42),Z6118,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6910,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3780⟩,⟨⟨Z966,(R (R (R Z5369 u56 56) u103 103) u120 120),Z966,Z966⟩,⟨Z1962,Z6370,Z1962,Z1962⟩,⟨(R u121 Z2934 121),(R Z7133 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4678 u56 56) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,(R Z5720 u103 103),Z1302,Z1302⟩,⟨Z2236,Z6606,Z2236,Z2236⟩,⟨Z3331,Z7463,Z3331,Z3331⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4873 u78 78) u124 124),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1520,Z5962,Z1520,Z1520⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6803 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3596,Z7721,Z3596,Z3596⟩⟩,⟨⟨(R u79 (R u77 Z742 77) 79),(R Z5177 u86 86),(R u79 (R u77 Z742 77) 79),(R u79 (R u77 Z742 77) 79)⟩,⟨Z1789,Z6177,Z1789,Z1789⟩,⟨(R u117 Z2737 117),Z6972,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3854⟩,⟨⟨(R u68 Z1002 68),(R (R Z5414 u56 56) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2035,Z6414,Z2035,Z2035⟩,⟨(R u57 Z2955 57),Z7216,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4362 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1081,(R Z5493 u91 91),Z1081,Z1081⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6471,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3039 121),(R Z7275 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z243,(R (R (R Z4753 u78 78) u86 86) u91 91),Z243,Z243⟩,⟨Z1344,(R (R Z5803 u56 56) u120 120),Z1344,Z1344⟩,⟨(R Z2293 u124 124),(R Z6678 u47 47),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3413,Z7525,Z3413,Z3413⟩⟩,⟨⟨Z546,(R (R (R (R Z4898 u56 56) u78 78) u120 120) u124 124),Z546,Z546⟩,⟨(R u79 Z1595 79),(R Z6013 u46 46),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2611,Z6839,Z2611,Z2611⟩,⟨Z3675,(R Z7784 u47 47),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),(R Z5221 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),Z6302,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),Z7071,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4526 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,(R Z5541 u103 103),Z1161,Z1161⟩,⟨(R u106 Z2175 106),(R Z6517 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3176,Z7423,Z3176,Z3176⟩⟩,⟨⟨(R u4 Z335 4),(R Z4794 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1418,(R (R Z5843 u56 56) u120 120),Z1418,Z1418⟩,⟨Z2428,Z6733,Z2428,Z2428⟩,⟨Z3488,(R Z7602 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z586 68),(R Z5087 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6069,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2666,(R Z6871 u47 47),Z2666,Z2666⟩,⟨Z3733,(R Z7846 u47 47),Z3733,Z3733⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5308 u56 56) u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1905 117),(R Z6338 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2918 57),Z7113,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4038 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4612 u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 Z1242 57),(R (R Z5660 u103 103) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u47 47),Z6561,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7447,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u77 Z1490 77),Z5874,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u128 Z2486 128),Z6783,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3566,(R Z7675 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R (R (R Z5144 u56 56) u86 86) u103 103) u120 120),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u106 Z1743 106),Z6134,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6934,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3789⟩,⟨⟨Z970,(R (R Z5393 u56 56) u120 120),Z970,Z970⟩,⟨Z1967,Z6378,Z1967,Z1967⟩,⟨(R u121 Z2939 121),Z7140,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R (R Z4174 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4686,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1311,(R Z5726 u103 103),Z1311,Z1311⟩,⟨Z2240,(R Z6614 u46 46),Z2240,Z2240⟩,⟨Z3351,(R Z7479 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z462 u42 42),(R Z4878 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1539 96),Z5974,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6812,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,Z7735,Z3613,Z3613⟩⟩,⟨⟨(R u79 (R u77 Z746 77) 79),(R (R (R (R Z5187 u56 56) u86 86) u120 120) u124 124),(R u79 (R u77 Z746 77) 79),(R u79 (R u77 Z746 77) 79)⟩,⟨Z1805,Z6193,Z1805,Z1805⟩,⟨(R u117 Z2742 117),(R Z6978 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3861⟩,⟨⟨(R u68 Z1010 68),(R Z5423 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2052,Z6426,Z2052,Z2052⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7222,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R Z4270 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4304 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1018,(R (R Z5443 u91 91) u103 103),Z1018,Z1018⟩,⟨(R (R Z2077 u103 103) u120 120),Z6442,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z3001 57),Z7233,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z172 68),Z4706,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1320,(R (R Z5740 u103 103) u124 124),Z1320,Z1320⟩,⟨Z2259,Z6634,Z2259,Z2259⟩,⟨Z3359,Z7499,Z3359,Z3359⟩⟩,⟨⟨(R Z487 u78 78),(R Z4883 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1568,Z5986,Z1568,Z1568⟩,⟨Z2580,Z6823,Z2580,Z2580⟩,⟨Z3637,Z7748,Z3637,Z3637⟩⟩,⟨⟨Z771,(R Z5192 u86 86),Z771,Z771⟩,⟨(R Z1817 u103 103),Z6210,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2751 117),(R Z7005 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4406 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1097,(R Z5502 u91 91),Z1097,Z1097⟩,⟨(R u121 Z2123 121),(R Z6480 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3076,Z7399,Z3076,Z3076⟩⟩,⟨⟨Z254,(R (R Z4763 u78 78) u86 86),Z254,Z254⟩,⟨Z1358,Z5817,Z1358,Z1358⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6694 u46 46),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3422,(R Z7574 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z557 4),(R Z4903 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1638 96),Z6041,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2644,Z6846,Z2644,Z2644⟩,⟨Z3691,Z7801,Z3691,Z3691⟩⟩,⟨⟨Z864,(R (R (R Z5264 u56 56) u103 103) u120 120),Z864,Z864⟩,⟨(R u68 Z1857 68),Z6314,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),(R Z7078 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z3978 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4540 u56 56) u103 103) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1180,Z5570,Z1180,Z1180⟩,⟨(R u106 Z2180 106),Z6537,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3183 u46 46),(R Z7430 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5853 u56 56) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u79 Z2443 79),Z6739,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3500,(R (R Z7627 u46 46) u47 47),Z3500,Z3500⟩⟩,⟨⟨Z595,(R (R (R Z5099 u86 86) u91 91) u124 124),Z595,Z595⟩,⟨(R u1 Z1672 1),Z6082,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2675,Z6889,Z2675,Z2675⟩,Z3741⟩,⟨⟨Z940,(R Z5320 u91 91),Z940,Z940⟩,⟨Z1924,Z6353,Z1924,Z1924⟩,⟨(R u57 Z2927 57),Z7123,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4638 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1279 121),(R (R Z5689 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6574,Z2222,Z2222⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7453,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4850 u78 78) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1507,Z5918,Z1507,Z1507⟩,⟨Z2495,(R Z6789 u46 46),Z2495,Z2495⟩,⟨Z3586,Z7691,Z3586,Z3586⟩⟩,⟨⟨(R u79 (R u77 Z734 77) 79),(R (R (R Z5161 u56 56) u86 86) u120 120),(R u79 (R u77 Z734 77) 79),(R u79 (R u77 Z734 77) 79)⟩,⟨(R u106 Z1755 106),Z6150,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2727 53),Z6941,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3806⟩,⟨⟨(R u4 Z982 4),(R (R Z5404 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,(R Z6390 u47 47),Z1974,Z1974⟩,⟨(R u121 Z2945 121),(R Z7163 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4193 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4313 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6457,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z3011 57),Z7248,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4715 u56 56) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1331,(R (R (R Z5748 u56 56) u103 103) u120 120),Z1331,Z1331⟩,⟨Z2267,Z6646,Z2267,Z2267⟩,⟨Z3376,Z7510,Z3376,Z3376⟩⟩,⟨⟨(R Z514 u15 15),(R Z4887 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5997,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2598,Z6827,Z2598,Z2598⟩,⟨Z3644,(R Z7759 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5210 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1827 4),(R Z6222 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z7027 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4470 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R (R Z5506 u91 91) u124 124),Z1134,Z1134⟩,⟨(R u106 Z2164 106),Z6494,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7405,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4767 u78 78) u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1394,Z5822,Z1394,Z1394⟩,⟨Z2376,Z6718,Z2376,Z2376⟩,⟨Z3430,(R Z7584 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5069 u56 56) u86 86) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1643 96),Z6053,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2648,Z6854,Z2648,Z2648⟩,⟨Z3721,(R Z7820 u47 47),Z3721,Z3721⟩⟩,⟨⟨Z888,(R (R Z5294 u56 56) u120 120),Z888,Z888⟩,⟨(R u68 Z1863 68),Z6322,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2843 117),Z7085,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4018 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4594,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5581 u56 56) u120 120) u124 124),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2185 106),Z6546,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u128 Z3199 128),Z7437,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1471 u13 13),(R (R Z5859 u56 56) u120 120),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2472,(R Z6745 u47 47),Z2472,Z2472⟩,⟨Z3531,Z7646,Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u77 Z640 77) 79),(R Z5108 u86 86),(R u79 (R u77 Z640 77) 79),(R u79 (R u77 Z640 77) 79)⟩,⟨(R u65 Z1700 65),Z6102,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u56 56),Z6896,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3762⟩,⟨⟨Z950,(R (R Z5359 u56 56) u120 120),Z950,Z950⟩,⟨Z1951,Z6362,Z1951,Z1951⟩,⟨(R u121 Z2931 121),Z7129,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4658 u56 56) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1289,(R (R Z5703 u56 56) u120 120),Z1289,Z1289⟩,⟨Z2232,Z6594,Z2232,Z2232⟩,⟨Z3317,(R Z7457 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R Z4869 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1517,Z5954,Z1517,Z1517⟩,⟨(R u128 Z2499 128),Z6796,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3593,Z7706,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z738 79),(R (R (R Z5168 u56 56) u86 86) u120 120),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1782,Z6162,Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z6964,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3830⟩,⟨⟨(R u4 Z989 4),Z5411,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1998 u47 47),Z6406,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2950 57),Z7191,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4238 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4356 u56 56) u91 91) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),(R (R Z5485 u91 91) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2099 57),Z6465,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3015 57),(R Z7261 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4720 u56 56) u120 120),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1338,(R (R Z5798 u56 56) u120 120),Z1338,Z1338⟩,⟨(R u106 Z2272 106),Z6666,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3386,Z7516,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4894 u56 56) u78 78) u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z6006,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2608,Z6833,Z2608,Z2608⟩,⟨Z3651,Z7771,Z3651,Z3651⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z5218 u56 56) u91 91) u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1834 4),Z6297,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),(R Z7049 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3883⟩⟩,⟨⟨⟨Z35,(R Z4518 u103 103),Z35,Z35⟩,⟨Z1146,(R (R Z5528 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u106 Z2171 106),Z6506,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7418,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4785 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1410,(R (R Z5833 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u106 Z2385 106),Z6725,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3470,(R Z7594 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z580 68),(R Z5081 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6062,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2661,Z6864,Z2661,Z2661⟩,⟨Z3729,Z7835,Z3729,Z3729⟩⟩,⟨⟨(R Z913 u86 86),Z5302,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1879 53),(R Z6333 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2914 57),Z7108,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4606 u56 56) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5586,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2189,(R Z6554 u46 46),Z2189,Z2189⟩,⟨(R (R Z3232 u47 47) u64 64),Z7442,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4815 u78 78) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u77 Z1479 77),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u128 Z2483 128),(R Z6760 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3547,Z7665,Z3547,Z3547⟩⟩,⟨⟨Z664,(R (R (R Z5134 u56 56) u86 86) u120 120),Z664,Z664⟩,⟨(R Z1736 u42 42),Z6126,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2715 u120 120),Z6911,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3784⟩,⟨⟨(R Z967 u91 91),(R (R Z5386 u56 56) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,Z6373,Z1963,Z1963⟩,⟨(R u121 Z2936 121),(R Z7134 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4146 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4681 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1305,(R (R (R Z5721 u56 56) u103 103) u120 120),Z1305,Z1305⟩,⟨Z2237,Z6609,Z2237,Z2237⟩,⟨Z3335,Z7474,Z3335,Z3335⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4875 u78 78),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u96 Z1527 96),Z5969,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6807,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3606,(R Z7723 u46 46),Z3606,Z3606⟩⟩,⟨⟨(R u79 (R u77 Z743 77) 79),(R (R (R Z5179 u56 56) u86 86) u120 120),(R u79 (R u77 Z743 77) 79),(R u79 (R u77 Z743 77) 79)⟩,⟨Z1790,Z6182,Z1790,Z1790⟩,⟨(R u117 Z2738 117),Z6974,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3858⟩,⟨⟨(R u68 Z1004 68),Z5417,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2039,Z6417,Z2039,Z2039⟩,⟨(R u121 Z2977 121),Z7217,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4368 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R Z5494 u91 91),Z1087,Z1087⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6473,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3072,(R Z7279 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z248,(R (R Z4754 u78 78) u86 86),Z248,Z248⟩,⟨Z1346,(R (R Z5807 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2295,Z6682,Z2295,Z2295⟩,⟨Z3415,(R Z7528 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4899 u56 56) u78 78) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u79 Z1599 79),(R Z6014 u46 46),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2623,Z6842,Z2623,Z2623⟩,⟨Z3677,Z7785,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),Z5228,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z6306,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7072,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3943⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4530 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1176,(R (R Z5555 u56 56) u120 120),Z1176,Z1176⟩,⟨(R u106 Z2176 106),(R Z6518 u46 46),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7424,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4795 u56 56) u78 78) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1419 u32 32),(R (R (R Z5847 u56 56) u120 120) u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u79 Z2431 79),Z6734,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3489,(R Z7615 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5088 u86 86) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6070,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2668,(R Z6874 u46 46),Z2668,Z2668⟩,⟨Z3735,(R (R Z7849 u46 46) u47 47),Z3735,Z3735⟩⟩,⟨⟨Z917,(R (R Z5309 u56 56) u120 120),Z917,Z917⟩,⟨(R u117 Z1907 117),Z6341,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2920 57),(R Z7114 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4039 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4622,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u57 Z1248 57),(R Z5662 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2214 u47 47),Z6562,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u128 Z3243 128),Z7448,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4824 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1495,Z5894,Z1495,Z1495⟩,⟨(R u128 Z2490 128),Z6784,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3568,Z7676,Z3568,Z3568⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R (R Z5145 u86 86) u103 103) u124 124),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1744,Z6137,Z1744,Z1744⟩,⟨(R u53 Z2721 53),Z6935,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3799⟩,⟨⟨(R u4 Z973 4),Z5396,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,Z6381,Z1968,Z1968⟩,⟨(R u121 Z2941 121),(R Z7141 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R (R Z4175 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4694 u56 56) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1313,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1313,Z1313⟩,⟨Z2241,(R Z6618 u47 47),Z2241,Z2241⟩,⟨Z3352,(R Z7480 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4879 u56 56) u78 78) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5977,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6814 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,Z7739,Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u77 Z747 77) 79),(R (R (R Z5188 u56 56) u86 86) u120 120),(R u79 (R u77 Z747 77) 79),(R u79 (R u77 Z747 77) 79)⟩,⟨(R Z1813 u103 103),Z6194,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2744 117),Z6986,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3866⟩,⟨⟨(R u68 Z1012 68),(R Z5424 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2053 u56 56),Z6430,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2981 121),(R Z7223 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4272 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4306,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R (R Z5450 u56 56) u91 91) u120 120),Z1023,Z1023⟩,⟨(R Z2078 u103 103),Z6450,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z3002 57),Z7238,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z173 68),Z4708,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1322,(R (R (R Z5743 u56 56) u103 103) u120 120),Z1322,Z1322⟩,⟨Z2261,(R Z6637 u46 46),Z2261,Z2261⟩,⟨Z3372,Z7501,Z3372,Z3372⟩⟩,⟨⟨Z493,(R Z4884 u78 78),Z493,Z493⟩,⟨Z1571,Z5989,Z1571,Z1571⟩,⟨Z2581,Z6824,Z2581,Z2581⟩,⟨Z3639,(R Z7755 u46 46),Z3639,Z3639⟩⟩,⟨⟨Z773,(R Z5193 u91 91),Z773,Z773⟩,⟨Z1818,Z6214,Z1818,Z1818⟩,⟨(R u117 Z2752 117),(R Z7006 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4408 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R (R (R (R Z5503 u56 56) u91 91) u120 120) u124 124),Z1101,Z1101⟩,⟨(R u121 Z2125 121),(R Z6482 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3077 u64 64),Z7400,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R (R Z4764 u56 56) u78 78) u86 86) u120 120),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1363,Z5818,Z1363,Z1363⟩,⟨(R u77 Z2325 77),(R Z6701 u47 47),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3424,Z7576,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5058 u86 86) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6042,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2645,Z6850,Z2645,Z2645⟩,⟨Z3692,Z7803,Z3692,Z3692⟩⟩,⟨⟨Z882,(R (R Z5281 u56 56) u120 120),Z882,Z882⟩,⟨(R u68 Z1859 68),Z6317,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z7079 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4542 u103 103) u124 124),Z88,Z88⟩,⟨Z1181,Z5571,Z1181,Z1181⟩,⟨(R u106 Z2182 106),Z6538,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u128 Z3196 128),Z7432,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4804 u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z5856,Z1447,Z1447⟩,⟨(R u79 Z2446 79),Z6740,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3501,Z7635,Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u77 Z637 77) 79),(R (R Z5100 u86 86) u91 91),(R u79 (R u77 Z637 77) 79),(R u79 (R u77 Z637 77) 79)⟩,⟨(R u65 Z1689 65),(R Z6086 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,Z6890,Z2680,Z2680⟩,Z3756⟩,⟨⟨Z941,(R (R (R Z5323 u56 56) u91 91) u120 120),Z941,Z941⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z7124 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4642,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1280 121),(R (R Z5694 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6577,Z2224,Z2224⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7454,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z4855 u56 56) u78 78) u103 103) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1508,Z5922,Z1508,Z1508⟩,⟨(R u128 Z2496 128),(R Z6790 u47 47),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3587,(R Z7694 u47 47),Z3587,Z3587⟩⟩,⟨⟨(R u79 (R u77 Z735 77) 79),(R Z5163 u86 86),(R u79 (R u77 Z735 77) 79),(R u79 (R u77 Z735 77) 79)⟩,⟨Z1761,(R Z6153 u46 46),Z1761,Z1761⟩,⟨(R u53 Z2728 53),(R Z6942 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3808⟩,⟨⟨(R u4 Z984 4),(R Z5405 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z6394,Z1975,Z1975⟩,⟨Z2946,(R (R Z7167 u46 46) u47 47),Z2946,Z2946⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4314 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R Z5476 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2082 u120 120),Z6458,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3012 57),Z7251,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4716 u56 56) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1335,(R (R (R Z5749 u56 56) u103 103) u120 120),Z1335,Z1335⟩,⟨(R Z2268 u42 42),Z6654,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3378,Z7512,Z3378,Z3378⟩⟩,⟨⟨(R Z515 u15 15),(R Z4888 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1583 96),Z5998,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2601,Z6829,Z2601,Z2601⟩,⟨Z3645,(R (R Z7763 u46 46) u47 47),Z3645,Z3645⟩⟩,⟨⟨(R Z784 u32 32),(R Z5214 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1828 4),Z6226,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),Z7038,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4486,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R (R Z5507 u91 91) u124 124),Z1135,Z1135⟩,⟨(R u106 Z2166 106),Z6498,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7406,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4777 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1398,(R (R Z5824 u56 56) u120 120),Z1398,Z1398⟩,⟨(R u106 Z2379 106),Z6719,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3452,Z7586,Z3452,Z3452⟩⟩,⟨⟨(R u4 Z566 4),(R Z5072 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1644 96),Z6054,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2649,Z6858,Z2649,Z2649⟩,⟨Z3725,(R Z7823 u46 46),Z3725,Z3725⟩⟩,⟨⟨Z892,Z5296,Z892,Z892⟩,⟨(R u68 Z1864 68),Z6326,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2845 117),Z7093,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4598,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5582 u56 56) u120 120),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2186 106),Z6549,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u128 Z3200 128),Z7438,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1472 u13 13),(R (R (R Z5863 u56 56) u120 120) u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6746,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3533,(R Z7649 u47 47),Z3533,Z3533⟩⟩,⟨⟨(R u79 (R u77 Z641 77) 79),(R (R (R Z5111 u56 56) u86 86) u120 120),(R u79 (R u77 Z641 77) 79),(R u79 (R u77 Z641 77) 79)⟩,⟨Z1706,Z6110,Z1706,Z1706⟩,⟨Z2695,(R Z6897 u46 46),Z2695,Z2695⟩,Z3763⟩,⟨⟨Z956,Z5362,Z956,Z956⟩,⟨Z1955,Z6366,Z1955,Z1955⟩,⟨(R u121 Z2932 121),Z7131,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4666,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1299,(R (R Z5704 u56 56) u120 120),Z1299,Z1299⟩,⟨Z2233,Z6601,Z2233,Z2233⟩,⟨Z3319,Z7459,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),(R Z4871 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1518,Z5958,Z1518,Z1518⟩,⟨(R u128 Z2500 128),Z6798,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3594,Z7707,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z5174 u56 56) u86 86) u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1787,Z6173,Z1787,Z1787⟩,⟨(R u53 Z2735 53),Z6966,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3833⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,Z6409,Z2030,Z2030⟩,⟨(R u57 Z2951 57),Z7197,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4240 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4358 u91 91) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5490 u56 56) u91 91) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2100 57),Z6469,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3036 121),Z7267,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4722 u124 124),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1339,Z5800,Z1339,Z1339⟩,⟨Z2275,(R Z6673 u46 46),Z2275,Z2275⟩,⟨Z3388,Z7520,Z3388,Z3388⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4895 u78 78) u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u79 Z1593 79),Z6009,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2609,Z6834,Z2609,Z2609⟩,⟨Z3671,(R Z7779 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5219 u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z6298,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),Z7068,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4520 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1156,(R Z5535 u103 103),Z1156,Z1156⟩,⟨(R u106 Z2173 106),Z6510,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7419 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4792 u78 78),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1415 u32 32),(R (R Z5834 u56 56) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2391 106),Z6726,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3471,Z7599,Z3471,Z3471⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5084 u56 56) u86 86) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),Z6065,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2663,Z6869,Z2663,Z2663⟩,⟨Z3730,(R (R Z7837 u46 46) u47 47),Z3730,Z3730⟩⟩,⟨⟨Z914,(R (R Z5303 u56 56) u120 120),Z914,Z914⟩,⟨(R u53 Z1885 53),(R Z6334 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2916 57),Z7109,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4608 u56 56) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R Z5655 u103 103),Z1235,Z1235⟩,⟨Z2198,(R Z6557 u47 47),Z2198,Z2198⟩,⟨(R Z3233 u64 64),Z7444,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4818 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u77 Z1481 77),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2484,Z6781,Z2484,Z2484⟩,⟨Z3548,Z7667,Z3548,Z3548⟩⟩,⟨⟨Z666,(R (R Z5139 u86 86) u103 103),Z666,Z666⟩,⟨(R Z1738 u42 42),Z6129,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2716 u124 124),(R Z6914 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3786⟩,⟨⟨(R Z968 u91 91),Z5388,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1964,Z6374,Z1964,Z1964⟩,⟨(R u121 Z2937 121),Z7135,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4158 u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4682 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1308,(R (R Z5722 u103 103) u124 124),Z1308,Z1308⟩,⟨Z2238,Z6610,Z2238,Z2238⟩,⟨Z3337,(R Z7475 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z440,(R Z4876 u78 78),Z440,Z440⟩,⟨(R u96 Z1530 96),Z5970,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6808,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3609,(R (R Z7727 u46 46) u47 47),Z3609,Z3609⟩⟩,⟨⟨(R u79 (R u77 Z744 77) 79),(R (R (R Z5183 u56 56) u86 86) u120 120),(R u79 (R u77 Z744 77) 79),(R u79 (R u77 Z744 77) 79)⟩,⟨Z1793,Z6185,Z1793,Z1793⟩,⟨(R u117 Z2740 117),Z6975,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3859⟩,⟨⟨(R u68 Z1006 68),(R Z5419 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2041,Z6418,Z2041,Z2041⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7220,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4253 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4378 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R Z5498 u91 91),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6474,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3073 u64 64),(R Z7280 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z249,(R (R (R Z4757 u78 78) u86 86) u103 103),Z249,Z249⟩,⟨Z1347,(R (R (R Z5811 u56 56) u120 120) u124 124),Z1347,Z1347⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6689 u46 46) u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3417,Z7533,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4900 u56 56) u78 78) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1634 96),(R Z6018 u47 47),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2634,Z6843,Z2634,Z2634⟩,⟨Z3680,(R Z7787 u46 46),Z3680,Z3680⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5231 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),Z6309,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,Z7073,Z2806,Z2806⟩,Z3950⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4537 u56 56) u103 103) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1177,Z5558,Z1177,Z1177⟩,⟨(R u106 Z2177 106),(R Z6522 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3180 u64 64),Z7425,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4796 u78 78) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1420 u32 32),(R (R Z5848 u56 56) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u79 Z2434 79),Z6736,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3491,(R Z7619 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5094 u86 86) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1653 96),Z6074,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2669,(R (R Z6878 u46 46) u47 47),Z2669,Z2669⟩,Z3737⟩,⟨⟨Z922,(R Z5310 u124 124),Z922,Z922⟩,⟨(R u117 Z1914 117),Z6342,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2921 57),Z7116,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4626,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1268 121),(R (R Z5676 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,Z6569,Z2216,Z2216⟩,⟨(R u128 Z3245 128),(R Z7449 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4825 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1500,Z5898,Z1500,Z1500⟩,⟨Z2491,Z6786,Z2491,Z2491⟩,⟨Z3575,(R Z7678 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z5146 u86 86) u103 103),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u106 Z1746 106),Z6138,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2724 53),Z6937,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3800⟩,⟨⟨(R u4 Z976 4),(R (R Z5399 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨(R u121 Z2942 121),Z7143,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R (R Z4176 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4696 u56 56) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1316,(R Z5731 u103 103),Z1316,Z1316⟩,⟨Z2242,Z6621,Z2242,Z2242⟩,⟨Z3353,Z7481,Z3353,Z3353⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4880 u78 78) u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1553,Z5978,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6818,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3632,Z7742,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5189 u56 56) u86 86) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u103 103),Z6201,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2745 117),Z6992,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3868⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5427 u56 56) u91 91) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2056 u56 56),(R Z6433 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7225,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,Z4282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24465 ok24465)
