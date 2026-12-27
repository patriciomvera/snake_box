import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33656 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 7674674284960909033504) (lf 90117)) (node (lf 8412526040113757855876) (lf 1144027563506122780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 1144026463994839116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 855785093665849356) (lf 1958125) (lf 1958125))) (node (node (lf 1646745) (lf 3539327) (lf 990896382632755236) (lf 1646745)) (node (lf 130304812916909) (lf 10604183582) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 1022395190134030348) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507191877809) (lf 7969714093854136991758) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850316) (lf 12080685108) (lf 972881985465417784) (lf 7674638256168252850316)) (node (lf 417827) (lf 1135001672419835948) (lf 417827) (lf 417827)) (node (lf 972895731106496662) (lf 1044959918857977888) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543863466164312) (lf 6789122476433113088020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102265185779850) (lf 1144031962157006934) (lf 7674737355146901635140) (lf 102265185779850)) (node (lf 12819325107) (lf 131953475846196) (lf 12819325107) (lf 12819325107)) (node (lf 134705812644005) (lf 124809066037336) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 720658410059857942) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3342687) (lf 990896382364319776) (lf 1204359)) (node (lf 3288670247) (lf 126451891093532) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 9298194954321929224270) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 972881982512627724) (lf 8389501029) (lf 8389501029))) (node (node (lf 42334217805837) (lf 918821194462494750) (lf 140750240399398) (lf 42334217805837)) (node (lf 11142328842871013457958) (lf 1134993975838441502) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 936862535504150670) (lf 140752723214348) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9445818463007429755056) (lf 7305703364793423233038) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182836931263069331460) (lf 1080966174076698682) (lf 1153035866164822072) (lf 10182836931263069331460)) (node (lf 101716973740197) (lf 7896125293534955274286) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728715) (lf 1044959919260631078) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 855780696156143636) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805829783) (lf 963857187447488540) (lf 8560280150977884684358) (lf 10805829783)) (node (lf 105015844126878) (lf 9298077849736501100602) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407277777095) (lf 5534689831825006821388) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244321) (lf 1153022669743390742) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3539307) (lf 8117504229121800667168) (lf 1220741)) (node (lf 12416589993) (lf 7895990176750040891422) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 15436021862) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 8117540246923703418892) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723237347941498886) (lf 783720902088310828) (lf 140750106263600) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 7527109346167288709164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 1022413882368851988) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 1044938477173276686) (lf 2023603) (lf 2023603))) (node (node (lf 963853893275631750) (lf 113258758340686) (lf 972886383780364358) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 8855401021365870575662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832836817) (lf 1022424879901212728) (lf 14832836817) (lf 14832836817)) (node (lf 141304358953151) (lf 990895282047385620) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2214830097) (lf 1080959575597105180) (lf 1153049062720471132) (lf 2214830097)) (node (lf 14161600707) (lf 8855401027962940342330) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 855766401967898636) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244337) (lf 8117504223624242528278) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598041) (lf 3473785) (lf 6789194542823244169252) (lf 598041)) (node (lf 12550758539) (lf 837756400163045406) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 1144031961552978006) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 6124994650483552600078) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 837765197128482862) (lf 1153035865627951152) (lf 2214731789)) (node (lf 97318524526761) (lf 117659287601196) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106587207) (lf 1022431474689376278) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 990869989656068110) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 983047) (lf 107764890976324) (lf 12416393367)) (node (lf 8120639513) (lf 9372080992216517935150) (lf 8120639513) (lf 8120639513)) (node (lf 827491) (lf 1022431477776384068) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 8560226080294565445652) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 1135009369000722460) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834057990211) (lf 125358016593996) (lf 47834057990211) (lf 47834057990211)) (node (lf 1080992019110461608) (lf 1153009474932572172) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 855775199403229216) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 8560118000500578123808) (lf 155659)) (node (lf 88859811084653856798556166) (lf 16107044892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 131955220676686) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 828739303558807564) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 98959536390151) (lf 6789194543922755797030) (lf 1006739467)) (node (lf 130303739076749) (lf 963857189729648670) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 1022407284762116108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419347153) (lf 1153009475066789902) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220755) (lf 98964972961844) (lf 140750240546872) (lf 1220755)) (node (lf 12148170899) (lf 9371756733043346669614) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 124807187562532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543862660726840) (lf 7969714097152671875092) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 51129237020685) (lf 1135032459349426276) (lf 7969930296323065118788) (lf 51129237020685)) (node (lf 139100906021045) (lf 963869284357554228) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497435301) (lf 140752723869788) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326229) (lf 1153012774138593302) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7305793446681575456800) (lf 1335435)) (node (lf 3825541157) (lf 1144046255204073500) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 125358687682646) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 140750240186380) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835723) (lf 963857187447488517) (lf 855785096081768496) (lf 112711552835723)) (node (lf 97318524510375) (lf 95669054717996) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071970524325265550) (lf 1022413881966198798) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 1153018271159943182) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 1135009369739460666) (lf 8560280143281303289912) (lf 810731505810817156)) (node (lf 103916265447589) (lf 7896134300734210031662) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810637) (lf 124807321878576) (lf 1810637) (lf 1810637)) (node (lf 1153060609204256988) (lf 1153018271562596372) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 105014166282391) (lf 86869471903772) (lf 8560262142076933308496) (lf 105014166282391)) (node (lf 139650795946142) (lf 8412643141396086767674) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608413863) (lf 6789068428839538032652) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 990895282181603350) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3441009) (lf 972865486751203360) (lf 188423)) (node (lf 3154485291) (lf 9297942726354516951070) (lf 3154485291) (lf 3154485291)) (node (lf 51132458688525) (lf 138554572243056) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 1153042460281896972) (lf 7584210991) (lf 7584210991))) (node (node (lf 113810124955787) (lf 918828891043889196) (lf 1044939578966605872) (lf 113810124955787)) (node (lf 1450033) (lf 8855274919476792344620) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 1022425976996937748) (lf 132505178579089) (lf 132505178579089)) (node (lf 1108019663920054450) (lf 990896381156360206) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1677910037) (lf 14362386518) (lf 990906279848018000) (lf 1677910037)) (node (lf 1396180759429398550) (lf 8486529190285791756334) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 14832771233) (lf 1044959920468590648) (lf 14832771233) (lf 14832771233)) (node (lf 140754603131070) (lf 936853186030469140) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 88521290481808) (lf 918833285130780700) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953832472922519257092) (lf 1026922977675739194) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227529) (lf 8117243009348296425484) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359031) (lf 972859989193064470) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187975) (lf 3391869) (lf 8560081973902582349860) (lf 1187975)) (node (lf 11068532859376786292772) (lf 9371864810638310735902) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 9298194966416557129828) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040714415) (lf 855766402102116366) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436088337) (lf 11678048302) (lf 140749300285488) (lf 5436088337)) (node (lf 132503030833321) (lf 11543707692) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 140752723296278) (lf 48934106488855) (lf 48934106488855)) (node (lf 991351) (lf 140747018584078) (lf 991351) (lf 991351))) (node (node (lf 14563877013) (lf 16912449543) (lf 990906279982235728) (lf 14563877013)) (node (lf 101716906541208) (lf 7896044232040197341236) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859779) (lf 1044959921273897028) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 990873288190951444) (lf 3260681) (lf 3260681))) (node (node (lf 99517145063587) (lf 963882476215304220) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821732469624815622) (lf 138552156323916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992018976014504) (lf 855775198061051916) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522881) (lf 6789194540624220913696) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 936852087324147744) (lf 548883)) (node (lf 127005338427555) (lf 1080981565829988380) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 8412679181188222074958) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 882808890453426188) (lf 1859755) (lf 1859755))) (node (node (lf 13624254603) (lf 1105948) (lf 7231952430489609371686) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 8855464062964560855070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 124807187365900) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314353) (lf 846767998940528654) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013723795) (lf 918836587491065914) (lf 7674737348549831868472) (lf 12013723795)) (node (lf 1482805) (lf 7896044228741662457902) (lf 1482805) (lf 1482805)) (node (lf 1549287205854838808) (lf 140752723410980) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007675) (lf 6493992585651732906004) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 1144040758250029158) (lf 8560262135479863541828) (lf 1302559)) (node (lf 138551150198964) (lf 1144013269855305780) (lf 138551150198964) (lf 138551150198964)) (node (lf 8707908163813707907236) (lf 5903597691702104670220) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277079) (lf 1153018271696814102) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3424615) (lf 882793494203629600) (lf 1597603)) (node (lf 7046897705) (lf 6420241643651337650206) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 138552827412566) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 7674737324360576057356) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 1035914784774340638) (lf 828759094768107568) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 9297942734051098345516) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 1022425976594284558) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 7674674275065304383502) (lf 811059) (lf 811059))) (node (node (lf 2080563219) (lf 112159112495180) (lf 107764891746372) (lf 2080563219)) (node (lf 134702591025301) (lf 117659421818926) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825364418639) (lf 936845487771353136) (lf 69825364418639) (lf 69825364418639)) (node (lf 1139544861982818492) (lf 8117396136133673811988) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12819095695) (lf 918828887084204060) (lf 1153042464845299792) (lf 12819095695)) (node (lf 21475229728) (lf 117660227125306) (lf 21475229728) (lf 21475229728)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309863) (lf 936853186164686870) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3359091) (lf 8560280130087163756576) (lf 1237127)) (node (lf 3959775243) (lf 8855247890182446678046) (lf 3959775243) (lf 3959775243)) (node (lf 51132458639373) (lf 139654889193596) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 5903624714399380570126) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 1026915281966759980) (lf 8560172052492199690288) (lf 7600842263877932630150)) (node (lf 3288719377) (lf 8855355984270085161004) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1044959918052671508) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 7674728318260832927758) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797333) (lf 15301640199) (lf 118759873036376) (lf 2214797333)) (node (lf 466997) (lf 8855473078959908634670) (lf 466997) (lf 466997)) (node (lf 17248755873) (lf 124807724630084) (lf 17248755873) (lf 17248755873)) (node (lf 17249067261) (lf 1044939577087557652) (lf 17249067261) (lf 17249067261))) (node (node (lf 11476967587) (lf 98964099989532) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 1135009369001230394) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 6789122472035066576908) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 140747555454998) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1187973) (lf 3506557) (lf 7674674287159932289060) (lf 1187973)) (node (lf 103915728511147) (lf 8855364983772758523934) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 1135032458745413732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992432) (lf 8559964868217642598414) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 95666438078510) (lf 936852088934760504) (lf 11879456911)) (node (lf 8855234388183685070992) (lf 963864886311043116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441748167) (lf 124807187529760) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 846759203250028564) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 17046757502) (lf 118760007254104) (lf 7969822190145161576596)) (node (lf 1414197357163462698) (lf 112162266251316) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 57731139018789) (lf 124807858077766) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244301) (lf 6051252714582900473878) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 112158239719452) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151171) (lf 9298122895628379537484) (lf 118211393151171) (lf 118211393151171)) (node (lf 893003) (lf 855780695619272716) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 7674638256163890004000) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1044938478381236256) (lf 1204357)) (node (lf 1035923583082487942) (lf 125352379449372) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 9298122896727891165262) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 103363489021964) (lf 7584194661) (lf 7584194661))) (node (node (lf 1400971) (lf 131950321729564) (lf 1044938478783889446) (lf 1400971)) (node (lf 1433647) (lf 9298194927933650157598) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 1022431474018287628) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107210014896) (lf 1153012773601722382) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220629) (lf 12483338298) (lf 1153030368606601272) (lf 1220629)) (node (lf 64324987297813) (lf 9297996778346138517550) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384921) (lf 1022424878693253158) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065756252) (lf 846767999343181844) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 52228882882575) (lf 1144052852877934716) (lf 1153035867104346182) (lf 52228882882575)) (node (lf 105015911243935) (lf 7896125300132025040954) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 7305550241306580729868) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408159) (lf 7969822184643240591382) (lf 3408159) (lf 3408159)))) (node (node (node (lf 172037) (lf 3342697) (lf 891800693458386976) (lf 172037)) (node (lf 15637749927) (lf 8855211861385427648542) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 15301804132) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 8117504218126684389388) (lf 16980484301) (lf 16980484301))) (node (node (lf 25840603766799) (lf 1134993976442454046) (lf 936852088397889584) (lf 25840603766799)) (node (lf 105015105872015) (lf 98967589650476) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595533) (lf 1044959917650018318) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007251) (lf 1153022669206519822) (lf 2007251) (lf 2007251))) (node (node (lf 118208171548823) (lf 13825531982) (lf 17181425852) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 11677925422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1576312102153994270) (lf 140752723509296) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 1720444884832141406) (lf 104466222317588) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 2214846493) (lf 918829986595848220) (lf 990910671586295896) (lf 2214846493)) (node (lf 13356277955) (lf 12483231802) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 140750240268310) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598023) (lf 3375481) (lf 1153049058693939232) (lf 598023)) (node (lf 11611234443) (lf 102265185058846) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 9371981935014948159574) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114734831) (lf 7969660050658608447502) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 94566926450732) (lf 1153030368069730352) (lf 1140973581)) (node (lf 7583703085) (lf 113261241024556) (lf 7583703085) (lf 7583703085)) (node (lf 1728707) (lf 124807187447830) (lf 1728707) (lf 1728707)) (node (lf 16980549861) (lf 1153030365788028942) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 16107044871) (lf 140752253845596) (lf 5972959257)) (node (lf 8120639529) (lf 9298239972726016966702) (lf 8120639529) (lf 8120639529)) (node (lf 140752254075040) (lf 17181728956) (lf 140752254075040) (lf 140752254075040)) (node (lf 3195139) (lf 891794096388620308) (lf 3195139) (lf 3195139))) (node (node (lf 12013887651) (lf 963872580610506780) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 7896134317226884448332) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404841) (lf 7674566187574735667212) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 7674584212968361459744) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253521) (lf 3408255) (lf 104466222448676) (lf 1253521)) (node (lf 103915460059277) (lf 117658348077086) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 1144040757646000230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363561) (lf 846764700405596174) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14026940557) (lf 1144009971924451374) (lf 1044938479991849016) (lf 14026940557)) (node (lf 1466419) (lf 9298194935630231552044) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1022431475360464928) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 8117243013746342936596) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302667) (lf 117656804851798) (lf 140752253861980) (lf 1302667)) (node (lf 105016045559979) (lf 927840487338524724) (lf 105016045559979) (lf 105016045559979)) (node (lf 134706081112293) (lf 124808529166416) (lf 134706081112293) (lf 134706081112293)) (node (lf 3211535) (lf 855771900197208086) (lf 3211535) (lf 3211535))) (node (node (lf 6641602578041397330052) (lf 963883575726948380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 8855473095452583051340) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 8117360102938608271372) (lf 909355) (lf 909355)) (node (lf 3342663) (lf 8560081971703559094304) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 7969822190140798730272) (lf 155653)) (node (lf 1368103) (lf 14362001436) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 7231952416195958210572) (lf 1941731) (lf 1941731))) (node (node (lf 1646761) (lf 95666437472263) (lf 7674728330355460833316) (lf 1646761)) (node (lf 130304007577741) (lf 138549069316126) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 1022398488668962828) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419347177) (lf 8117288046444081840142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 12080021511) (lf 990896383974932536) (lf 1204243)) (node (lf 3959840787) (lf 1144008871808794668) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068054) (lf 140752723378208) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164280) (lf 846764700808249364) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143888187405) (lf 1080989263820882020) (lf 891820484667686980) (lf 18143888187405)) (node (lf 12819325099) (lf 12080578612) (lf 12819325099) (lf 12819325099)) (node (lf 128108474179749) (lf 1044959922616074328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 8560009908611962896406) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3514795) (lf 104464342827040) (lf 1335431)) (node (lf 3825541159) (lf 1135033558256893980) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 9371981930616901648462) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 990896381022142476) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 927828393717252126) (lf 936839988267057190) (lf 80999653353768227677749252)) (node (lf 11142328842871013457934) (lf 1144001175227400222) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8781587041621250719886) (lf 1022398488803180558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 7674638246268285353998) (lf 974965) (lf 974965))) (node (node (lf 99516071190675) (lf 102263507845178) (lf 972878680890736696) (lf 99516071190675)) (node (lf 101716973740181) (lf 8855355985369596788782) (lf 101716973740181) (lf 101716973740181)) (node (lf 14765670602) (lf 140752723427366) (lf 14765670602) (lf 14765670602)) (node (lf 141304224653501) (lf 7674638249566820237332) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805829775) (lf 1026907583170199580) (lf 1153042464174211142) (lf 10805829775)) (node (lf 139650796044462) (lf 9371864826031473524794) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277089) (lf 104466222333974) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3285391) (lf 936836689732173856) (lf 1351813)) (node (lf 15637815465) (lf 8486285987109820284958) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 138553901154406) (lf 1663115) (lf 1663115)) (node (lf 7584211047) (lf 1153040261258608652) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723245044590043142) (lf 810742499852582956) (lf 936853187909517360) (lf 81605370723245044590043142)) (node (lf 8781505959783715651726) (lf 7600896322462261133356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579145) (lf 124807187431444) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859795) (lf 140750105985038) (lf 1859795) (lf 1859795))) (node (node (lf 963857191877664902) (lf 1135020364855738446) (lf 990900782289879110) (lf 963857191877664902)) (node (lf 3825623079) (lf 963865985822670894) (lf 3825623079) (lf 3825623079)) (node (lf 17248788697) (lf 1022425979412856888) (lf 17248788697) (lf 17248788697)) (node (lf 141304358887615) (lf 103364025892884) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625473221738958618640) (lf 95665565057052) (lf 140753058463838) (lf 10625473221738958618640)) (node (lf 14161633475) (lf 963872582892437562) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 7305586270103599759372) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309873) (lf 8560226081394077073430) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3187075) (lf 846773497975144484) (lf 598057)) (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 9372081014206750490710) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 6493929531958414721038) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 918829990421299246) (lf 1153040263674527792) (lf 3288473613)) (node (lf 132503030849709) (lf 125355869110316) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106587159) (lf 1022435872735952918) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 8560280120191559106574) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877015) (lf 1106040) (lf 140750643249220) (lf 14563877015)) (node (lf 101716906541208) (lf 7527109350565335220276) (lf 101716906541208) (lf 101716906541208)) (node (lf 843875) (lf 1022435875822960708) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 1153035863748902932) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 1144016568389681180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 126457528238156) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855486620552901755048) (lf 6789140486433576091660) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 7674593220167616217120) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3424599) (lf 1153022670414479392) (lf 286731)) (node (lf 96218610196643) (lf 983068) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047028807) (lf 13825409102) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 8560117989505461846028) (lf 1958091) (lf 1958091))) (node (node (lf 9597722763) (lf 229381) (lf 8560081975002093977638) (lf 9597722763)) (node (lf 130304812884109) (lf 9298122870339612098590) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364581849158054887438) (lf 1022408384273760268) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419347121) (lf 7674584203072756809742) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013707411) (lf 1135006071070359604) (lf 7674728341350577111096) (lf 12013707411)) (node (lf 12550824099) (lf 7527109347266800336942) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1022424878559035428) (lf 1777753) (lf 1777753)) (node (lf 13872496542763149099064) (lf 720657310548230164) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1279072873855819796) (lf 126452763656294) (lf 936856480941473860) (lf 1279072873855819796)) (node (lf 139100906021037) (lf 9371972909123995729972) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705543946405) (lf 127558583386206) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162391) (lf 846773497035620374) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3539301) (lf 7674728328156437577760) (lf 1597579)) (node (lf 7046766629) (lf 138546787581980) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 126458199326806) (lf 15638143177) (lf 15638143177)) (node (lf 16175177957) (lf 7969876222341210996748) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552868493) (lf 963857190736281630) (lf 7231952435987167510576) (lf 112711552868493)) (node (lf 105015240155307) (lf 7895990184446622285868) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 1022418280012775438) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 846777894545326094) (lf 974947) (lf 974947))) (node (node (lf 98966046916740) (lf 13691297868) (lf 1153042463234687032) (lf 98966046916740)) (node (lf 103916265447573) (lf 8486430111093989425198) (lf 103916265447573) (lf 103916265447573)) (node (lf 2072797) (lf 1022424879364341808) (lf 2072797) (lf 2072797)) (node (lf 1153060609204256956) (lf 846777894947979284) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 105014166282383) (lf 1134993975837704220) (lf 1153040265822011472) (lf 105014166282383)) (node (lf 3825606689) (lf 927843785873408058) (lf 3825606689) (lf 3825606689)) (node (lf 131407143297191) (lf 846758103201513484) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 103364160110614) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3457393) (lf 8560262115688654241824) (lf 319495)) (node (lf 3959791659) (lf 9371729702649489375262) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140421) (lf 139654083887216) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735143) (lf 140746884366348) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198828687) (lf 11543085061) (lf 140750240481328) (lf 113811198828687)) (node (lf 3288719405) (lf 9297996777246626889772) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 1022431474555158548) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 104463134867470) (lf 2007157) (lf 2007157))) (node (node (lf 2214797335) (lf 14362001415) (lf 1044949475376562256) (lf 2214797335)) (node (lf 1396180759429300246) (lf 8855464071760653877294) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 17248788641) (lf 140749837197368) (lf 17248788641) (lf 17248788641)) (node (lf 140754603065534) (lf 972881983049498644) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 1335331) (lf 12080021532) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 9298185936127558189114) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227497) (lf 675616916227932172) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408183) (lf 990874387702579222) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253511) (lf 3416479) (lf 1153018272636338212) (lf 1253511)) (node (lf 11068532859376786292748) (lf 113260301500446) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793800333) (lf 9371981942711529554020) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 7305586271203111387150) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 1153049059767681072) (lf 5436219409)) (node (lf 132503030833297) (lf 138550008840236) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470487) (lf 1022408385615937568) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800679) (lf 1153049057485979662) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 17046683653) (lf 114361960742992) (lf 12416458905)) (node (lf 12416516248) (lf 8412553066105004310580) (lf 12416516248) (lf 12416516248)) (node (lf 1859747) (lf 140752723673156) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 1153042460818767892) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499043) (lf 1026932871938015260) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 139651667968076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 7674593209172499939340) (lf 909421) (lf 909421)) (node (lf 3547567) (lf 846773497706709024) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 972880884343177248) (lf 548899)) (node (lf 783718705347707014) (lf 117655797940252) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 8486466157483194499150) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 936852085981970444) (lf 1663147) (lf 1663147))) (node (node (lf 1171595) (lf 117656804573212) (lf 8560118003799113007142) (lf 1171595)) (node (lf 8707709976289488486540) (lf 1026907584512950302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300559) (lf 124807321583628) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 7305658328797149446158) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161207443) (lf 918836583665713159) (lf 7969885253729721565240) (lf 14161207443)) (node (lf 31339638579237) (lf 8412553062806469427246) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691900403601495359512) (lf 1022418281623388198) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 6789140490831622602772) (lf 2072701) (lf 2072701))) (node (node (lf 18144022421519) (lf 1135039056419192944) (lf 8560280149878373056580) (lf 18144022421519)) (node (lf 138551150198956) (lf 9372080995515052818484) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003056068993060733092) (lf 6493893502061884063756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326231) (lf 846777895082197014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 8560172043696106668064) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 6641602572536254922782) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 139652339056726) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 8117459182130410602508) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 1080950780913909790) (lf 8560118009296671146032) (lf 918828891447050372)) (node (lf 105015240155279) (lf 9371729710346070769708) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540187664) (lf 936826794463068174) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395718072385586) (lf 8117396132835138928654) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 1135019265209892940) (lf 114361961513040) (lf 5838725143)) (node (lf 103915996881045) (lf 125356003328046) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641437727) (lf 1022435874480783408) (lf 52232641437727) (lf 52232641437727)) (node (lf 2089087) (lf 828743701605318676) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 11543085084) (lf 1044949469739335760) (lf 105014031999119)) (node (lf 175925618933792) (lf 125356808634426) (lf 175925618933792) (lf 175925618933792)) (node (lf 8781695141208057757862) (lf 7674512144379207122956) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375405) (lf 990896381693231126) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3424627) (lf 1153042461624074272) (lf 1368199)) (node (lf 11745468587) (lf 810734802398773278) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 9298185951520720978006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 846758103335731214) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574581174406) (lf 1035922481221517356) (lf 1153029268558086192) (lf 7600842271574581174406)) (node (lf 7583703087) (lf 918828890037256236) (lf 7583703087) (lf 7583703087)) (node (lf 1761491) (lf 140752723279892) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 8117450176030667472910) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 15436128358) (lf 140751985410136) (lf 3825410069)) (node (lf 3825639465) (lf 1035923579860729902) (lf 3825639465) (lf 3825639465)) (node (lf 17248690337) (lf 124808529936464) (lf 17248690337) (lf 17248690337)) (node (lf 17249067249) (lf 140750240251924) (lf 17249067249) (lf 17249067249))) (node (node (lf 12013838499) (lf 918836583665713180) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 1144016568390189114) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807456308923179341512744) (lf 846764700271378444) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 1153049058022850582) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3539325) (lf 8117396144929766834212) (lf 1253509)) (node (lf 97318390292621) (lf 927828392710619166) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1144039658134372452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225344864161882050265136) (lf 1153003977508569102) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14026940559) (lf 1135002772535476270) (lf 972880885953790008) (lf 14026940559)) (node (lf 1080961229026328720) (lf 9298122878036193493036) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748119) (lf 124807321747488) (lf 119311441748119) (lf 119311441748119)) (node (lf 974951) (lf 855766402504769556) (lf 974951) (lf 974951))) (node (node (lf 12550660243) (lf 1026938371710943318) (lf 140751985426520) (lf 12550660243)) (node (lf 172631513325618) (lf 918833288083767348) (lf 172631513325618) (lf 172631513325618)) (node (lf 107598678076773038304280644) (lf 1044959921408114758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260685) (lf 6493974572352735019030) (lf 3260685) (lf 3260685))) (node (node (lf 125905692598437) (lf 1135019264605519900) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486173379) (lf 8486529206778466173004) (lf 127007486173379) (lf 127007486173379)) (node (lf 892971) (lf 7231916387398939181068) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 7969786161343779700768) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 140750106132512) (lf 1335429)) (node (lf 1035923583015338118) (lf 1135032458745249820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 9371909873022863589454) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1044938477039058956) (lf 8389533805) (lf 8389533805))) (node (node (lf 1663115) (lf 8053293061) (lf 140750106181670) (lf 1663115)) (node (lf 26941189349415) (lf 9371981904228622581790) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 1022435872064864268) (lf 113813078204559) (lf 113813078204559)) (node (lf 8892402629997261095088) (lf 6789194530728616263694) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83417800140907063963435012) (lf 12483354682) (lf 8117504242315940200504) (lf 83417800140907063963435012)) (node (lf 11363716797751741530148) (lf 9371783754641110941742) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311374549144) (lf 1022425978204897318) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065690716) (lf 855775198597922836) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1288047087694561294) (lf 837756396002066460) (lf 8117540278809540624454) (lf 1288047087694561294)) (node (lf 140200551866543) (lf 8412634134196832010298) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 7674485122781442850828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490079) (lf 8117396137233185439766) (lf 3490079) (lf 3490079)))) (node (node (node (lf 303109) (lf 3359083) (lf 8560181050895361425440) (lf 303109)) (node (lf 11879653541) (lf 774706005379743774) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 138553766936676) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 936825694615896076) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863667727) (lf 1134993976576671774) (lf 990895283926433840) (lf 43433863667727)) (node (lf 131404458746023) (lf 8855247897879028072492) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448521) (lf 140752723230734) (lf 14027448521) (lf 14027448521)) (node (lf 2007219) (lf 104466222268430) (lf 2007219) (lf 2007219))) (node (node (lf 118208171532435) (lf 963883575726948357) (lf 990899682778251332) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 138550143057966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1576329145188270110) (lf 124807187726392) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 1720444884832075870) (lf 882808890990297108) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 2214846489) (lf 11677319196) (lf 140751984640088) (lf 2214846489)) (node (lf 13624713411) (lf 138550948364346) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 1153002877862707212) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408175) (lf 8117459187627968741398) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204805) (lf 3408249) (lf 6789149506826970382372) (lf 204805)) (node (lf 11745452195) (lf 7896044219945569435678) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 9298239994716249522262) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194319) (lf 8117234003248553295886) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731791) (lf 1135001673023848492) (lf 8117504237917893689392) (lf 2214731791)) (node (lf 7583703081) (lf 7896134299634698403884) (lf 7583703081) (lf 7583703081)) (node (lf 1728659) (lf 124807321665558) (lf 1728659) (lf 1728659)) (node (lf 16980549813) (lf 1153035863346249742) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 16107233392) (lf 127555966140510) (lf 5973155865)) (node (lf 8120639513) (lf 9372026949020989390894) (lf 8120639513) (lf 8120639513)) (node (lf 140752254009504) (lf 124807724646468) (lf 140752254009504) (lf 140752254009504)) (node (lf 3416479) (lf 1153030366190682132) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 1026922976333217820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878649892996) (lf 8486430127586663841868) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789388489) (lf 8117288045344570212364) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 738678306127511584) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384593) (lf 3441023) (lf 1044938478649671716) (lf 1384593)) (node (lf 103915728511141) (lf 125354929586206) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 9372081023002843512934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 855771899660337166) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879587985) (lf 837768495663366196) (lf 140750106329144) (lf 11879587985)) (node (lf 434227) (lf 9371981911925203976236) (lf 434227) (lf 434227)) (node (lf 118211661586583) (lf 1022435873407041568) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 675621314274443284) (lf 16577781975) (lf 16577781975))) (node (node (lf 1532063) (lf 1135024762902249558) (lf 127556100358238) (lf 1532063)) (node (lf 12819341499) (lf 117659824472116) (lf 12819341499) (lf 12819341499)) (node (lf 130307766132933) (lf 1044959922079203408) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244303) (lf 7674566193072293806102) (lf 3244303) (lf 3244303))) (node (node (lf 8412490009117514285188) (lf 1080977167783411740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 1035940072535146572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 8560081960708442816524) (lf 811051) (lf 811051)) (node (lf 3457357) (lf 1153018272367902752) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 8117396142730743578656) (lf 155655)) (node (lf 3154452519) (lf 15301640220) (lf 3154452519) (lf 3154452519)) (node (lf 4899528773) (lf 117661569302606) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 7674674273965792755724) (lf 1941707) (lf 1941707))) (node (node (lf 7379454317793767374980) (lf 102263507337223) (lf 1153035864822644772) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 139648580960286) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 1022399588180606988) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057856721) (lf 720654012013346830) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 1026919680013271092) (lf 104465953439800) (lf 1543675923)) (node (lf 12550840499) (lf 7600869301964008489006) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 1022408385884373028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466033208) (lf 855771900062990356) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 51129505521685) (lf 125353252028516) (lf 8560181070686570725444) (lf 51129505521685)) (node (lf 855787295844221098) (lf 138550545711156) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 134706081079493) (lf 140752723837016) (lf 134706081079493) (lf 134706081079493)) (node (lf 3277077) (lf 1153009475603660822) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3391845) (lf 1044939577892864032) (lf 1597575)) (node (lf 7046766631) (lf 1144040757645852700) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 1135020364117508174) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 104463000649740) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 10603446279) (lf 140748629196838) (lf 81000833945388945089052676)) (node (lf 11142328842871013425166) (lf 7527055302971760164908) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1071971074416656526) (lf 1022405085873045518) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958563) (lf 792711606051405838) (lf 958563) (lf 958563))) (node (node (lf 810731505810817156) (lf 102263642062906) (lf 1153040264211398712) (lf 810731505810817156)) (node (lf 103915996995749) (lf 918829989548884014) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810525) (lf 1022418282294476848) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 8117360107336654782484) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12819112095) (lf 1035914782559158300) (lf 140750776680518) (lf 12819112095)) (node (lf 139650796044446) (lf 113262180548666) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178789) (lf 891816090379272214) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3375473) (lf 8560226086891635212320) (lf 1613957)) (node (lf 15637881001) (lf 8855220868584682405918) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 139653412798566) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 990868890144440332) (lf 8523751535) (lf 8523751535))) (node (node (lf 96217938927759) (lf 837764097616855084) (lf 990896383438061616) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 102266124582956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 124807321649172) (lf 16174948557) (lf 16174948557)) (node (lf 1859763) (lf 882809990099271694) (lf 1859763) (lf 1859763))) (node (node (lf 963857191810515078) (lf 1144027564110495822) (lf 108864268386374) (lf 963857191810515078)) (node (lf 3825524759) (lf 9298122879135705120814) (lf 3825524759) (lf 3825524759)) (node (lf 14832836769) (lf 1022431476971077688) (lf 14832836769) (lf 14832836769)) (node (lf 140754603131118) (lf 1044938477575929876) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 10805829785) (lf 1135002771930857500) (lf 10805829785) (lf 10805829785)) (node (lf 8338874188302428700867) (lf 9298122885732774887482) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 7674521151578461880332) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375413) (lf 1153035863883120662) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3219847) (lf 855780697229885476) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 7896125284738862252062) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8855473108646722584676) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 6789077437138304417806) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957261) (lf 927837189676056622) (lf 1153042462697816112) (lf 5435957261)) (node (lf 132503030849705) (lf 126455380754476) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 1022438071759241238) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 1153042460416114702) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 16912449541) (lf 108864402604102) (lf 10805780629)) (node (lf 12416614568) (lf 7600896326860307644468) (lf 12416614568) (lf 12416614568)) (node (lf 1876195) (lf 1022438074846249028) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 8117540251321749930004) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 927853678659469340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 131955086458956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 7674584201973245181964) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440961) (lf 8560036935707285307424) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3178841) (lf 104466222415904) (lf 548875)) (node (lf 127004935774371) (lf 16912449564) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436416069) (lf 138552290541646) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 1153022669072302092) (lf 1958059) (lf 1958059))) (node (node (lf 1155211) (lf 1089564) (lf 1153018272770555942) (lf 1155211)) (node (lf 6936768500368374268044) (lf 9371909846634584522782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 1022413881831981068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057660081) (lf 8117306060842591354894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 1144013270325116980) (lf 8117450199120411656248) (lf 14161191059)) (node (lf 12550824083) (lf 7600896323561772761134) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 936838889090973732) (lf 66526426882121) (lf 66526426882121)) (node (lf 1024123) (lf 8560009907512451268628) (lf 1024123) (lf 1024123))) (node (node (lf 1279072873855819788) (lf 1135033558861054054) (lf 8560226106682844512324) (lf 1279072873855819788)) (node (lf 139100905971885) (lf 9371981916323250487348) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229124) (lf 140753059471464) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 855780696290361366) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3359079) (lf 7969876233336327274528) (lf 1335443)) (node (lf 3825606697) (lf 139646433427484) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 131955757547606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980517101) (lf 8560172032700990390284) (lf 16980517101) (lf 16980517101))) (node (node (lf 774698310208405636) (lf 1026907583170199557) (lf 7674674293757002055728) (lf 774698310208405636)) (node (lf 97318524510351) (lf 8855220876281263800364) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 124807321600014) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 855785093800067086) (lf 974899) (lf 974899))) (node (node (lf 98966248267908) (lf 13691314252) (lf 140749837156408) (lf 98966248267908)) (node (lf 101716973625493) (lf 927837188803641390) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353229) (lf 936845486160740400) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609204125884) (lf 855785094202720276) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10671546511) (lf 810742494416699420) (lf 990906273539784784) (lf 10671546511)) (node (lf 21475295280) (lf 9298086856935755857978) (lf 21475295280) (lf 21475295280)) (node (lf 135805189808295) (lf 855765302456254476) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 1044938477710147606) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3482023) (lf 1153040262600785952) (lf 581639)) (node (lf 3959808043) (lf 6862999530218191224862) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 16912449656) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 1153049057351761932) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 11543814188) (lf 7674728336952530599984) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 9371783753541599313964) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 1022435872601735188) (lf 16174948497) (lf 16174948497)) (node (lf 8389599349) (lf 140750240202766) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410071) (lf 14362402902) (lf 140751448539216) (lf 3825410071)) (node (lf 1396180759026647062) (lf 1026916380605972526) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 17248755921) (lf 140752723574840) (lf 17248755921) (lf 17248755921)) (node (lf 140204243271870) (lf 990896381559013396) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2617548835) (lf 1026919677798285340) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 9371972912422530613306) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738633) (lf 1153003977374351372) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424567) (lf 1153042460952985622) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3441021) (lf 846777896021721124) (lf 1384583)) (node (lf 11068532857727317475340) (lf 7896134291938117009438) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 9298240002412830916708) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 7969669057857863204878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 1035923580733145134) (lf 104466222612536) (lf 9731956877)) (node (lf 797232803100295312) (lf 139649520484396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 1022413883174158368) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 5903633724897170210836) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 17046741118) (lf 140751448555600) (lf 14563942553)) (node (lf 101716906541208) (lf 8855274923874838855732) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876069) (lf 1022431477910601798) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 140747421237268) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565667) (lf 1035940071326973980) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393167559) (lf 8486466156383682871372) (lf 118211393167559) (lf 118211393167559)) (node (lf 893027) (lf 6789194529629104635916) (lf 893027) (lf 893027)) (node (lf 3227973) (lf 855780696961450016) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293529) (lf 990895282852692000) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1135024762163740700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 8855401038958056620110) (lf 7047094345) (lf 7047094345)) (node (lf 1071986468854513834) (lf 972880883000999948) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 11476787339) (lf 125353251864604) (lf 104466222465062) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 8855473070163815612446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967751) (lf 1022424876948422668) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419117745) (lf 7674593210272011567118) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1466515) (lf 918836587625283642) (lf 8117459206319666413624) (lf 1466515)) (node (lf 29140480991253) (lf 8855274920576303972398) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248486395928) (lf 124807187578918) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 14020088513050675347548) (lf 7231862348601457147924) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52229017165847) (lf 138547391594616) (lf 1153042464039993412) (lf 52229017165847)) (node (lf 1135011022429913260) (lf 7600977394952135344186) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074083391570215076) (lf 846754804666581004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490077) (lf 855785094336938006) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3539303) (lf 1153029267484344352) (lf 1089541)) (node (lf 11879653543) (lf 7527046288075924013086) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 126459138850916) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 891789698342109196) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401540) (lf 86870479274014) (lf 1153022671488221232) (lf 918828891648401540)) (node (lf 131403519221903) (lf 6862999537914772619308) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226405969936) (lf 1022431474152505358) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023669) (lf 828740403070435342) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 1135019265344110668) (lf 118760008024152) (lf 84023517438318590189256710)) (node (lf 134702322458773) (lf 126455514972206) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364418591) (lf 1022438073504071728) (lf 69825364418591) (lf 69825364418591)) (node (lf 14093884496544902529118) (lf 8560117993903508357140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 855771900802154638) (lf 1080958476085461020) (lf 140751447769168) (lf 855771900802154638)) (node (lf 1597507) (lf 126456320278586) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 7969660049559096819724) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391789) (lf 104463671738390) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3539315) (lf 1044923081460269088) (lf 1630343)) (node (lf 11611234467) (lf 7527109338470707314718) (lf 11611234467) (lf 11611234467)) (node (lf 100344827885064449117683724) (lf 1035945570093285462) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 855765302590472206) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842271574514024582) (lf 1080958476085460997) (lf 891809489551409200) (lf 7600842271574514024582)) (node (lf 3288703017) (lf 9298077842039919706156) (lf 3288703017) (lf 3288703017)) (node (lf 14430134467) (lf 1022405086409916438) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 882783598598979598) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 16107044869) (lf 120958896291932) (lf 5972893717)) (node (lf 8120639541) (lf 9298194936729743179822) (lf 8120639541) (lf 8120639541)) (node (lf 140752254075088) (lf 124809066807384) (lf 140752254075088) (lf 140752254075088)) (node (lf 17249050865) (lf 1153029266679037972) (lf 17249050865) (lf 17249050865))) (node (node (lf 11476983971) (lf 927843783054671900) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 9372080998813587701818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 855771899526119436) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391803) (lf 6493992592248802672672) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3359103) (lf 8560118002699601379364) (lf 1384581)) (node (lf 103915460059301) (lf 9298086841542593069086) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 9298240003512342544486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 6493974567954688507918) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 1135002772669693998) (lf 990895284463304760) (lf 10805715085)) (node (lf 1080961229026295952) (lf 9371972904725949218860) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415303) (lf 1022424878290599968) (lf 135804250415303) (lf 135804250415303)) (node (lf 974935) (lf 7674521155976508391444) (lf 974935) (lf 974935))) (node (node (lf 1302675) (lf 1026938371845161046) (lf 120959030509660) (lf 1302675)) (node (lf 172631513325610) (lf 113261777895476) (lf 172631513325610) (lf 172631513325610)) (node (lf 107598678076773038304280612) (lf 140752723689542) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293453) (lf 6789122477532624715798) (lf 3293453) (lf 3293453))) (node (node (lf 125906229469349) (lf 1144026463994478620) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 8855464088253328293964) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 7674638245168773726220) (lf 909411) (lf 909411)) (node (lf 3227975) (lf 8117360113933724549152) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 936853186835775520) (lf 1597573)) (node (lf 1384489) (lf 1144039658134208540) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 8855473096552094679118) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 140750105968652) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 8053293063) (lf 936853187238428710) (lf 1155085)) (node (lf 26941189349391) (lf 9298239963929923944478) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 124803965763596) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107209818288) (lf 846773496498749454) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182728842672787832836) (lf 1026922976333217797) (lf 936849883871707192) (lf 10182728842672787832836)) (node (lf 11363716797751741530132) (lf 7600977388355065577518) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810643) (lf 936839988602601510) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675347548) (lf 6789194534027151147028) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1288081172622204950) (lf 927828389891653660) (lf 8560262136579375169606) (lf 1288081172622204950)) (node (lf 140200551866527) (lf 8855355991966666555450) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 7969633027961332547596) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 828744801116946454) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3391851) (lf 1153030366995988512) (lf 565253)) (node (lf 12416524453) (lf 9371720695450234617886) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 139653278580836) (lf 1695947) (lf 1695947)) (node (lf 15906480301) (lf 8560226075896518934540) (lf 15906480301) (lf 15906480301))) (node (node (lf 81604190059559036492267526) (lf 1144001175697211422) (lf 103365904941104) (lf 81604190059559036492267526)) (node (lf 7010555477762724118670) (lf 810742498980167724) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948559) (lf 1022405086275698708) (lf 16174948559) (lf 16174948559)) (node (lf 2023651) (lf 990895281644732430) (lf 2023651) (lf 2023651))) (node (node (lf 711652314142883974) (lf 963883579015348302) (lf 1044942878306795588) (lf 711652314142883974)) (node (lf 9002839869819446395028) (lf 139649654702126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576329145188204574) (lf 104465953480760) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 14093884496544902529118) (lf 936852086518841364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214846481) (lf 963865983540641820) (lf 1153049062452035672) (lf 2214846481)) (node (lf 14161584323) (lf 139650460008506) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 5903633720499123699724) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440943) (lf 8560181045397803286550) (lf 3440943) (lf 3440943)))) (node (node (node (lf 204817) (lf 3424633) (lf 7674593222366639472676) (lf 204817)) (node (lf 12550791339) (lf 8412553054010376405022) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194287) (lf 666610816484802574) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 1135001673158066220) (lf 936845485825196080) (lf 3288473615)) (node (lf 7583703057) (lf 8855364991469339918380) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 1022424877619511318) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 972855591146553358) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893333) (lf 983045) (lf 17181409374) (lf 10268893333)) (node (lf 8120639541) (lf 1135002771931463726) (lf 8120639541) (lf 8120639541)) (node (lf 140751985574048) (lf 127558584090728) (lf 140751985574048) (lf 140751985574048)) (node (lf 3514795) (lf 8117504222524730900500) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 1080966172666970140) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 927853681478058060) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 720652912501719052) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 6494001599448057430048) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646737) (lf 3473791) (lf 140750106165284) (lf 1646737)) (node (lf 97318390243469) (lf 126454441230366) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1135039055815180400) (lf 1695823) (lf 1695823)) (node (lf 141303419363537) (lf 7305631307199385174030) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14027071633) (lf 918833288956182580) (lf 882809992917844024) (lf 14027071633)) (node (lf 3959857203) (lf 9298239971626505338924) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1022438072430329888) (lf 135804116066455) (lf 135804116066455)) (node (lf 139654554501334) (lf 1153003977911222292) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1532051) (lf 1144031961552699397) (lf 17181425758) (lf 1532051)) (node (lf 12685107379) (lf 125356405981236) (lf 12685107379) (lf 12685107379)) (node (lf 130307766132901) (lf 140752723771472) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260687) (lf 7969714098252183502870) (lf 3260687) (lf 3260687))) (node (node (lf 8412526037914533249156) (lf 113257751363612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 9298194953222417596492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 1153018271025725452) (lf 614443) (lf 614443)) (node (lf 3457359) (lf 846777895753285664) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548871) (lf 3260753) (lf 828750298675085344) (lf 548871)) (node (lf 6912598055) (lf 15435874332) (lf 6912598055) (lf 6912598055)) (node (lf 5436416071) (lf 126457662455886) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 8117396131735627300876) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 95666437472284) (lf 140748494979108) (lf 1138699)) (node (lf 130304812884133) (lf 8855401012569777553438) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 1022405085738827788) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057856689) (lf 8560009904213916385294) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659219) (lf 1080962875541815348) (lf 1044939579503476792) (lf 10134659219)) (node (lf 12148170915) (lf 98967723868206) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270018969750) (lf 1022418281489170468) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113643491687329514818043960) (lf 7674566191972782178324) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129505521677) (lf 125352379449351) (lf 1153030369411907652) (lf 51129505521677)) (node (lf 103916399665325) (lf 139650057355316) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081079461) (lf 1044959922884509788) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293461) (lf 7305658333195195957270) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3424613) (lf 140750240350240) (lf 1204363)) (node (lf 3288670245) (lf 1135039055815114780) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1144027563506466894) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 1044939576550686732) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 10604306462) (lf 846777896827027504) (lf 81000834017446539126980612)) (node (lf 11142328842320922066958) (lf 7600842279266732589100) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1071971074416623758) (lf 1022408384407977998) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958547) (lf 8560081961807954444302) (lf 958547) (lf 958547))) (node (node (lf 83572884127876) (lf 1135009369605242938) (lf 990893079400251448) (lf 83572884127876)) (node (lf 103915996995733) (lf 113261375242286) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725718491165) (lf 124807187660848) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104127525053) (lf 8560081965106489327636) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357582479) (lf 1080950779503951900) (lf 1153049061244076102) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 7896134307331279798330) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805324288167) (lf 6493920523659648335884) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195173) (lf 972880883672088598) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3408241) (lf 1153035864554209312) (lf 122887)) (node (lf 1400875) (lf 783713204634501150) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 16107110512) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 8560280119092047478796) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198713999) (lf 918828890909671468) (lf 104465416568880) (lf 113811198713999)) (node (lf 8781505959233624260750) (lf 7896044227642150830124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 1022424877485293588) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 936853185627815950) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 14362001413) (lf 140750777450566) (lf 1253401)) (node (lf 1396180759429398566) (lf 9371909855430677545006) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 17248788689) (lf 1022435875017654328) (lf 17248788689) (lf 17248788689)) (node (lf 1153061708850118846) (lf 140750106034196) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10805829777) (lf 837768490630152220) (lf 10805829777) (lf 10805829777)) (node (lf 1613893) (lf 9371909862027747311674) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7969669056758351577100) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 8117540252421261557782) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1106053) (lf 3375485) (lf 7674638258362913259556) (lf 1106053)) (node (lf 11068262641749675245580) (lf 918821193455861790) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 1035953266674679908) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 846759202847375374) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 11678031918) (lf 1044931877553291312) (lf 3288604689)) (node (lf 132503030849681) (lf 131952938975276) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775720983) (lf 124804636852246) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 1044913185855619086) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 16912523388) (lf 140750777466950) (lf 12416393365)) (node (lf 12416614552) (lf 102266661453876) (lf 12416614552) (lf 12416614552)) (node (lf 1892579) (lf 124807723860036) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 1153040261795479572) (lf 3227913) (lf 3227913))) (node (node (lf 95119098552483) (lf 13690830876) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217785703672605851654) (lf 13691191372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110232232) (lf 846767998806310924) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473729) (lf 1153012774809681952) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3211609) (lf 882808891795603488) (lf 286739)) (node (lf 127005338443943) (lf 17046683676) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 139651802185806) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 104466222252044) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 229383) (lf 855785095410679846) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 8486529181489698734110) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 1022418279878557708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419314385) (lf 1153011674090078222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237139) (lf 918836583665713157) (lf 1153029269094957112) (lf 1237139)) (node (lf 837768498751226002) (lf 102266258800686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426882073) (lf 1044959919126413348) (lf 66526426882073) (lf 66526426882073)) (node (lf 1040507) (lf 1153009475469443092) (lf 1040507) (lf 1040507))) (node (node (lf 1279072873654419468) (lf 1144040758115811430) (lf 1153035866970128452) (lf 1279072873654419468)) (node (lf 103916332548268) (lf 9372026952319524274228) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074085041039229092) (lf 5534662810227242549260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227927) (lf 792716004097916950) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3408231) (lf 8117450185926272122912) (lf 1597587)) (node (lf 7046832169) (lf 1144052852273938460) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 14362280022) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1153029266142167052) (lf 16175177933) (lf 16175177933))) (node (node (lf 918813498284261508) (lf 1026907585519583262) (lf 8117396151526836600880) (lf 918813498284261508)) (node (lf 105015240155303) (lf 783720901215895596) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434513) (lf 1022424877082640398) (lf 62127843434513) (lf 62127843434513)) (node (lf 811091) (lf 7305739393590442262542) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1026932874152804428) (lf 1153049060304551992) (lf 1237015)) (node (lf 134702591025317) (lf 9371873826633658515502) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353229) (lf 1022431476434206768) (lf 16980353229) (lf 16980353229)) (node (lf 1153060608667254972) (lf 7969822183543728963604) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12819095703) (lf 837764092583575580) (lf 8560280156475442823248) (lf 12819095703)) (node (lf 21475295264) (lf 9371873833230728282170) (lf 21475295264) (lf 21475295264)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 140750106050582) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3539313) (lf 990879885260718112) (lf 1171591)) (node (lf 3959775267) (lf 98966650126366) (lf 3959775267) (lf 3959775267)) (node (lf 51132727140365) (lf 17046683768) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 5534689832924518449166) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600770206283894702214) (lf 11543085063) (lf 8117450194722365145136) (lf 7600770206283894702214)) (node (lf 3288719401) (lf 112161729380396) (lf 3288719401) (lf 3288719401)) (node (lf 8855378520966094717072) (lf 124804502634516) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121131109) (lf 7305793436785970806798) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893719) (lf 15301910628) (lf 990910677894529112) (lf 5972893719)) (node (lf 1515577) (lf 9371972905825460846638) (lf 1515577) (lf 1515577)) (node (lf 14564335777) (lf 15235268796) (lf 14564335777) (lf 14564335777)) (node (lf 141304359002353) (lf 104463537520660) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11208532131) (lf 1035926877187244060) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 9372026955618059157562) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 6493974566855176880140) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473719) (lf 1044917583902130198) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646727) (lf 3473789) (lf 7231952429390097743908) (lf 1646727)) (node (lf 11068532859376786243596) (lf 8486430102297896402974) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306960629901) (lf 9372026978707803340900) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992464) (lf 8117243010447808053262) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715087) (lf 1080959577006932014) (lf 882808893406216248) (lf 10805715087)) (node (lf 1080961229026328744) (lf 8855401020266358947884) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038939215151126) (lf 1022418281220735008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040503) (lf 6789077440436839301140) (lf 1040503) (lf 1040503))) (node (node (lf 14564139161) (lf 17046683655) (lf 990910678028746840) (lf 14564139161)) (node (lf 1531963) (lf 9371783757939645825076) (lf 1531963) (lf 1531963)) (node (lf 64328477483045) (lf 1022435875957178438) (lf 64328477483045) (lf 64328477483045)) (node (lf 3195149) (lf 1153049057888632852) (lf 3195149) (lf 3195149))) (node (node (lf 125906229436579) (lf 1080976068271767580) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 963882478497087564) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007725) (lf 846773496364531724) (lf 1007725) (lf 1007725)) (node (lf 3260741) (lf 7305703374689027883040) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 103364831199264) (lf 1138821)) (node (lf 1035920284480454790) (lf 1080989262411497500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 963883578008715342) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 990895281510514700) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 131948911755269) (lf 891816091453014054) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 1035914783767707678) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 1022425976460066828) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107210014928) (lf 7969741115451901263886) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1728659) (lf 927843783054671877) (lf 891813887597920312) (lf 1728659)) (node (lf 31339638464533) (lf 837765196256067630) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 124807321796646) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756268) (lf 6494001592850987663380) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 52229017165839) (lf 138547525812344) (lf 1153049061109858372) (lf 52229017165839)) (node (lf 138551150149804) (lf 112162668904506) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892455) (lf 855762003921321996) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 7305739397988488773654) (lf 3359007) (lf 3359007)))) (node (node (node (lf 106501) (lf 3309929) (lf 7674737335355692335136) (lf 106501)) (node (lf 12416524455) (lf 94568603549726) (lf 12416524455) (lf 12416524455)) (node (lf 1679563) (lf 131956697071716) (lf 1679563) (lf 1679563)) (node (lf 15906676909) (lf 1153030365653811212) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 1134993975837704197) (lf 104466222546992) (lf 1171471)) (node (lf 105015105904783) (lf 7527082324569524437036) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448525) (lf 1022435872199081998) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 8560117990604973473806) (lf 2007267) (lf 2007267))) (node (node (lf 118207768879251) (lf 13825515598) (lf 12752224350) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 131953073193006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364353055) (lf 1044959919931719728) (lf 69825364353055) (lf 69825364353055)) (node (lf 1720444884832141422) (lf 1153022669609173012) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1318945) (lf 94566053412892) (lf 1153049061915164752) (lf 1318945)) (node (lf 4765294659) (lf 131953878499386) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 666609716973174796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 1044939577221775382) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204807) (lf 3252619) (lf 140748226543648) (lf 204807)) (node (lf 12550774955) (lf 7600896314765679738910) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 9298194958719975735382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 7674512145478718750734) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 1080958477495304236) (lf 8560181059691454447664) (lf 1187857)) (node (lf 3288702993) (lf 9371864818334892130348) (lf 3288702993) (lf 3288702993)) (node (lf 14430134419) (lf 1022408384944848918) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1153029266276384782) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 16107217008) (lf 1044956072446328924) (lf 3825475609)) (node (lf 991289) (lf 9371981913024715604014) (lf 991289) (lf 991289)) (node (lf 120960776274080) (lf 127558584074344) (lf 120960776274080) (lf 120960776274080)) (node (lf 141304291885296) (lf 8117459186528457113620) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12013854883) (lf 12482723868) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 113263388508236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 7231844329804901122060) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440955) (lf 6789140497428692369440) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646725) (lf 3383707) (lf 1153022670682914852) (lf 1646725)) (node (lf 95119232770189) (lf 9371873817837565493278) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1135033558257041510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312604388730732592) (lf 6789122473134578204686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456909) (lf 1144009971790233646) (lf 103366441812024) (lf 11879456909)) (node (lf 1080961228892078224) (lf 8855473077860397006892) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 1022425977802244128) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 7969669061156398088212) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550660235) (lf 1035945571099918422) (lf 1044956072580546652) (lf 12550660235)) (node (lf 1414197357163462698) (lf 7896134304032744914996) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 107598678076771388835266596) (lf 1022435876628267088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162383) (lf 846764700942467094) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 13825064988) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 1026932873280389196) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 7969786150348663422988) (lf 909387) (lf 909387)) (node (lf 3260743) (lf 792721501656055840) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 972881983854805024) (lf 1138823)) (node (lf 2751782949) (lf 1080990361923141660) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 1035941172046774350) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 936853185493598220) (lf 7584194605) (lf 7584194605))) (node (node (lf 42333143965709) (lf 783713205641134110) (lf 990896382766972966) (lf 42333143965709)) (node (lf 26941189316623) (lf 9372026940224896368670) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656582) (lf 1044959917515800588) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9445818464106941382832) (lf 855780695753490446) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182836929063844724740) (lf 1026922978548154426) (lf 8560226100085774745656) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 112161863598126) (lf 103916265447603) (lf 103916265447603)) (node (lf 1810635) (lf 1022435873809694758) (lf 1810635) (lf 1810635)) (node (lf 141304224719037) (lf 846773496901402644) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1288081172555022350) (lf 10603446300) (lf 990900775981645894) (lf 1288081172555022350)) (node (lf 140200551768223) (lf 918836586618650682) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 639588119208902668) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 8560117995003019984918) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3457387) (lf 7969930276531855818784) (lf 1155205)) (node (lf 15637749925) (lf 95668115193886) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 131956831289446) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007367613317292) (lf 1153035863212032012) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81605370651179753903570950) (lf 1144001175831429150) (lf 1044938479454978096) (lf 81605370651179753903570950)) (node (lf 8781505959783715651750) (lf 9371756731943835041836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 1022408384810631188) (lf 14027448465) (lf 14027448465)) (node (lf 2023635) (lf 103363623239694) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 113257751363591) (lf 140750643232836) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 8486466139891008454702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12913288357382309134366) (lf 124807321944120) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 141304358953199) (lf 972880883537870868) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214830105) (lf 1035923578652311580) (lf 140752253075548) (lf 2214830105)) (node (lf 13624729795) (lf 8412679170193105797178) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 846759202713157644) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457327) (lf 1153030366324899862) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598033) (lf 3449251) (lf 8560036937906308562980) (lf 598033)) (node (lf 12550758563) (lf 8855274911780210950174) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 1135024762164019286) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 1153002877996924942) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 810743599364210734) (lf 8560226095687728234544) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 927836089292013612) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721043) (lf 1022425977131155478) (lf 52232775721043) (lf 52232775721043)) (node (lf 138554908639412) (lf 1153040261392826382) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805780631) (lf 1089656) (lf 140753059151976) (lf 10805780631)) (node (lf 8120639529) (lf 1144009971320422446) (lf 8120639529) (lf 8120639529)) (node (lf 1153042465383121056) (lf 1022425980218163268) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3547567) (lf 936830092662407188) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 102262634922012) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630151028807) (lf 117661435084876) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080992019110461640) (lf 8560009903114404757516) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3350935) (lf 846768000148488224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384601) (lf 3506559) (lf 936853187104210980) (lf 1384601)) (node (lf 103915728511117) (lf 131951999451166) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784587) (lf 1144052852273938552) (lf 52232238784587) (lf 52232238784587)) (node (lf 141303419363505) (lf 7674566188674247294990) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14027202705) (lf 927840488210939956) (lf 936853188446388280) (lf 14027202705)) (node (lf 483379) (lf 9372026947921477763116) (lf 483379) (lf 483379)) (node (lf 1108004270019068102) (lf 124805307940896) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66527500640313) (lf 6493974571253223391252) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1532043) (lf 1144031961552699399) (lf 140753059168360) (lf 1532043)) (node (lf 12685107371) (lf 126455917625396) (lf 12685107371) (lf 12685107371)) (node (lf 134705812644037) (lf 1022438076188426328) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178773) (lf 8117288050842128351254) (lf 3178773) (lf 3178773))) (node (node (lf 8412526040113556504708) (lf 1135020364117164060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489772093574) (lf 1135019264605880396) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 846777894411108364) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490127) (lf 855785095008026656) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p33656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423a9a1c24d23891c663868718a3b309348ec534184e21852923c65b097a1a7239bc6570d311c5e38b92470e6d1ff642687fc9c4f3d44713818320494cfe439875f07594a4638692910e2d4cf627886c8998b3314649818319e54cee17e831aa673068c9105337a5be4cca99ac03f00860b8c1298290a64b0b2c992533385f60d441a353318f7e1f62429c85f09a2214a3dec64f0de6081c3de82a4a65f087c690532d8cb612f434b5091807e010c34c860d0521416e021804520b6424c2b89090a657195c2d85329a25e41dc2b8910ea64f47e43f0532584920a82414c84d10514c8e325859a8ecf215c3b38064a5f312cc97c8064a603019498081e2a643209c42f886ca63f0abc10a531d89ee06d298dc80d0f17218c3c5478190ca1e0298cc10502694c5e0b1813ca62b0ff42545313899a0212988c34910f61f3642f87cca61f1b5c986c85f10a7214c359481190ae2042985c79d0eef218c3bb530990061dbe432876ea60f05b407d8084a60b03f4042530380ca0794980c7a70ec94bfe8ee87caa5fb14543b4c0650ed2204a97cd2f90ecd4bee40892f990ae201297bc04f058d4bd60798084a5e747341d652f182de0212977c65d05854bb626983c107f14bae11381e2a5d3199421e92e78e9a4b9635f85228e37189c38d47478dee197c3a351e18e224782971c52b0a454b8607f80848fbb1fac3ee52df8f9e20ce426883290eb092c8e2473790ea1f4c1b8c70f0e6e1ab41b852dda3f2219a96dc71106e1471638891c4a5b31cac35d8384a5af49dc30a52538ac6494a96ac6eb0c961cd2969c70f23c14b4607880cea59f0f8c2cd52cd8b7619c2965c24106d94b2616583b0a58f10cc23852c5884a0212961c76900c94b061cd874aa57f16a42f247618ec21eca41fc83f0bfd4af632c8744a57718c421e9296a57314ac39692b78d72148a95ac6f90e894ace38686ed0e714aa626c803290d3095c31d92a907091d6e3ad8868a56312b433a52af84ba185294ac0cb0949202e94a880aa55b09741cd8667070a4aae360874c8e77194439d52a98d761cc2953c6590e954a9605d8e84a54721a443587e2a543196c917529f821e0512179c39d0e990bbe179807b05dd4a7609981b91ef14a6e386871a8a0f18c41cb45018a0e1afc28052998ca649be387926ea52f196c30a529590be21ea949c43f087600ca38ac70f0e2a4a4692a928f8e1e1bac32587368b3f158c2cf528d8ace19841fb86fb0b6d4a2e11c82330b1d4a262b3856b042920ee3b0883b0bfd4a1e38e85ff10ce21dc41d5285813605f42208032a50710e421a8032a5031b241e1c09b0786045c019527f871618ec147527d855e0bd293dc2d90ce149e6418887aa4ef15a42b58032a4eb1bb429887348ff721343fd52738a5e18e439752718862028422b526f8dde1cda936c67124d721a44358846a4d3472c42252678c7a48ba932c4ab0949498e322925ea4c3159436c86330b1d497e3878736a4bb409c7a981831c51496e065825d07320b0a92cc25d0585495e2b28637245d495692388748f7b16743de883190be20c21b3c3670bfd494e1f1859ea4a303dc17a524f905a1d84433924d8c36492e38687168e6b1c3c39a5249895619ba923c87710cd1efe42687be8ed3210c3b4524587720fea1a0c0430466073c0fe4337866e1aec1a0524380a608d41578212815b00fc13f80ac821b1e04432879e8217043408586c8a4830c141c2523f8d821b1c27f523da47a3fa41188ff8a47b08b41179008a09748f48258415207d48f620b8413208948ee2d4841f244516ae2b385ab0c2948e60e781faa46f01541df843307f148d611a8233051d48ce9199033081a4112814d029080e10148155029a06e10348145233882a104481552318832106c238522f84ae1852000c00d00020f227f2c221045e3f92911c053244548b60298237010948ae1d08667074904960848167024948a690980af244f094c31e9225886e1852911c21700620ff2910c16b0391487e02a841f0109416682c866d208d48762b386f70d91486e1429212a433484c057863d051d485e1bd8180a42b03d40e45213807e02b23d3c8650f4d48461198053039e085a907c2af0fe3014c11a82188fab218c3f847998faa21ac3cc520d8c661b64395520b8e1e1bbc39e520988520212903c5ed0e3a481643387610fa621441b885fb0d6517b62f685f30d660dc4429885f0fad480e083812aa40309b42fe8458a3ff19a425451fd82ea05e401951fb88820fea8fcc8770fa50dde38782ff0dde0ddc8ef8736a3ef44c4707844d226509b6314826ca3eb0d441d751f3860a0cfa2c6c5650b1947c63038730a3df1e3c42b877a86eb1c3c1258374a3db22043f4c3b10ebf1d7c3f4419d826606728f5c71b0be60dc28f4c3cf0065479e26991e5887a148a8f1c6d50c4e1c5a8f0c6ef0e71476e38791db0ec2219c8eb87d50eb621e439c873b0d4617ac38b51d786e61aa48eb51df90f2477643587d4a3b71c3c3e9887506e61ab439c426d814209b28ecc2fd06e1475e1ba85f30e2d475621285e6907b1ddc431880086cf21ac41e436586ce01fc1b251d38d9a189438b51d18da20d7438251cf8596194c1d68737239b1f848e5c87710e91d763ae887ea39302840c651c789a6148a8e2c2ff06e1178603c807f05ed177e2ef80830bc1) (ReplayFast.packedGroup 6 0x311a9f1c7670ef54f863098292a7bf0bfc1b953dd82c6050a9edc23704314f662dc858ea7af18341c252d782fe05f41c192d6a5031d0c3a09281245d4f5616583aca7a705ac1b5519f89d2467a9e8c30506753f2637c874c8e7714dc39d4edd9f92064c76e53cf850e18529e6c15f02794f2e0fb93c98c6e16529e3c63507ad4f161c48730a78719a430a53c1904e1f5a9dfc37b07494ef612b8384a7770c1436453b990f21d6c38e53b78c421b4c38e53b584ae49029d9c08f24254ec627f8541093d4ebe3718738a75b07ac1475363886e4d8a9d5c5290ab54ea61fb849ea74f0ef41e953a58dee197c3a2539f8c4e492a405d1df0e7113be40584eea23344642748fa08b6b16bc2da86010cc64a2c9cf8212a74716e42858700a7434954925539f839e163a9cec3b907f14e6e9259399a5ba0dca9cbc52f26d14e5632f86f7083a10ac2d753938cbe1bdc2db85af272308e42f4538f81020fb428b91eb0a014e3631986d90e514e2e42887012713201c42c503da09a40f42748f84a70f0d3c19c536f8c664dba9c2c09301994e0e3ad885aa70308f41b552178862485a9bfc10f26fb058409e537b897e15729bcc6cf0b7a1c0a9bbc2450bcd4dd616182c504b6085a06ac09301a94c5698a90e8a6e707dc19c51cfa39e470a00ac0150ef14dc63c58758a6df1b642c6536d8db218cc9b5c52b0e514da631c8728a6cf024c968535f8126033a991c10f03014c7e25b8433093d4c6633392b4a5d7199c3a552e38c4a1c72967c43d25c54a1e07980d2a453199495a52198c161d1290bc70d049a4a1a903c2430bc547ae087813c89af140427f84d70279476612185e6a3af03c406944a18c1612828e7d12d0dfe46ea43bc3b907f921ae332874490cb1c3490348638e1a47aa42fc04f26bd10fe00f843e90bb00fc91445ef807e48622f6c5ef0bd9215e38691d690ab1c3c8e747bd8ac61ef2428c6f1259d1cf62b1873c909b1c448ec484b80924c62421c56326452106029931e907f00ec975471b8e1a1c6a416c16106c5209604692168ae715842b9411b8072046a2cdc5630b35079601d81e483c700ec0f143c9807a0f221e5c03d0795029e01b80a6814700dc05140a5806e029209ac0490269047e01c811e817b011c05e40c1808e030205fc047017d030e02380c28413012c10441218072048208ec03902390f9e02683e687d301341f443e5809a0f921f5c04d07d51ce638787388b3b158c2ce47b590d61ed2411c86b10491dae43b876a900f21dc41647c990ee1f223cbc8770f2d1fbe42187ee8ee7210c3b9477d90861df23fbc843100d1fd642187f68fdb215c3f647af90ae1eba3c7c8570f1d1e0e42b87828fd7215c3fa47b98fd61ee23cdc8230f351e5641187949073213441f4837909a212a413c85f10b91f1e42f87c69043217c41347df8fbe208240fc7df1071205e3ef881690131f7c40447f98fbe1fe240cc81f106d1f0e40f87c28f63207c3d847a9903e1ea200ac86500291eae43188188edb218c3d546b390aa1aca3b5c8510d6517fe42085fe80cb1db403247658ed601923b1c76500c91d663b18064802b1d6400a473b8e1e1cea1b9c71106e51c76386871ca3a71c348e945758ac215d22bbc5610aed47ee02a91fa892301542485359809e4d6298bc051262d4b4602792d0a657159c9954e4589723912976c05525d94b0633392c0815b03dc056528b8aca4a2a922c055248949fe12b927ea4b719a492d529f80a24a7a93ac65124e948e61199238824b0104092523b847248ea9b2c08d2435084e0298212842b014c10a421780a6085a10dc05304350ff602a83fc8803015420043fb80aa0fea1fcc05507f10ffe02a83fe8433014c10c41fb808607ea059c03f016502be01f80ae83b715ac0ed43c58ad20f12095c0410255049e020812681a3013c06840d5809e03522dbc5670b6d480e0209202827f014409f414180a205020a2c0510289050e028814281a7013c06940cd809e0332067c04f019d02c601f80b0816b00fc05a4129808204a209ec051027904b6020812c8b1f15942c745938aca164a2dac5670b6916ce2b385b28b63159c2d845af8ace16ba0fcc04303f10806021820083fb010c0fe41ff808607fa1eac04507a90f4e02283d287b301141ec43d7808a0f5a1edc04507b5478e38691e28b2315942c845958aca16529adc04f26b54cd63189334a513014c94453638a52148a9b0c13306ae3e829afc0cd012a2d6604b861495fb04cc7e94ab195fa0b4c16c8ab095fb2d641658afca6bb0ff42b483c10d911ffe26a84d700651d7680d90fb0756430239ec64b0b3912363878651091a1cf43ae87fea6b703cc2499358892312448fd5359812e033a9abc04f00a60b029aad3550a6214dc545535594ea4d4e29a8c18a6a3188c0f08268a69f01542805315a25a0eac82b4f699d9a0a7c850443f805610fc98a4e239c463d340c190209c8b196c21984a49b6f39140c281871b6d39167b481831c893c166ea8f05031240827accf5f1cba120c7ac534d9d9645ac2419164a68f158c32786f3268d4d2e369824d0fa54d262dc8698a68f081c2ce47d38ca61c5e38687168ec31d843e953458da6188492547b7909a1eda82dc65b097a129a41ad1cd075d1f4617d83510ac2193c379820720b60d1c2dc87d10b3a1fac41a508f840e)) (q (ReplayFast.packedGroup 6 0x490c1fc855d1d52084425e942c89f713ec27e86c8aacf012c74c956703ae490ca328eb8a4870eac75492431d99559e11a82371d520eac75c411382c2538c0a0830902261b22ab2c04b1d32013476c88771dae484491d8e8f0b263bac2b88950aac708dc10b5561839e07e2aafc0f7242555760fe8341047e16c21c2c30b04be0e12aadc595047e1632aacc17b027915ce3678572aaaf03bc9c246818d1a1a0430a55558c26097c9548522aaa74b4c1ab93e710f555460b5836ca9f753ec42c55218ea65482350c62d07121caa34fc6a10c021a7aaa7c62f098a1a5a428c56310a155363ad94c0a4f74e7c935927aaa971c749c187008f4b08ac3d2538b8c8e158c2e0938aaa9305840a15547900e219aaa2c86f106e19baaa1c2032665550603c813caa7f4e8492f43f787ee1bec27f553d8c6e0a4aa9dd3a10e6954e63ad924aaa6f171c38055358c7214b43985533887a127aa98c7012a5f4e242cd552da4be17e496d552b8e0654a64138848aa4f0d7499d55258df616ba93dc61f24f5548e0e285190ab9548632c92b488931124135551fa89a497aa8ec85b0e054dee0e3937aaa370bec3b555198eaa4e5aa8bc75526d55456322948aaa270f8c93a853110fa1ff4244551186ae21d4a87d3270759543616c83acaa17092c96d545d848a0daa9c3c6450dc6171ca2e925ea58f12dc9634857a68a215a474c87d10f620a441385750e0607749c348578c3619144748b0f24961a8c92f887923ba215aa7fd4ff10f923a630d88e924961a8c36a8b07070e191455482d923d205ec51f51e9837247b492f48e98c36541c292852724961b2c36a8b07166623a44738b1f02fa05fc31a950903ee07bc8f4950aaa130c14a84550b886e05fc23c847101f2484aa84d1f30672059c09355078c364a6a411c823108d51dea3b887aaa0b171c2ba95030e0515ce2e38572aa07208c42d54239052508aa80d1cb24bd53fe41b8670a9fb05ec1d454fba3961cd2934d2690e6953e626986c8a7eb18dc9fa545da4d219ba09bc02d004e04dca2e54e9821653a2a7bc3fd07f248dca1d54f58226044436454f3811603b490980af291e0334a78c4330cd25342a77c0ef03460722a76c105023d11ee23d860508e553ae23784610c2953a60b28126a9cf166410454e58c6e163aa71c161046e0da2231c57b08c60f52a70c6070c2611da962c16b01de4b1233dc6850cf61852a6fc5e729bb18ac2f254db8a86150434e54d98dba1652253c7f90f25128625084a6a607197c3a647c38eca1f0c16f47a5809600ec0e6930304121db43d287590b9207927f3d00b1fce3e12a16c07f28593f9e1a28fe6a9af107c1ff54d58cce0e7c3a554d38c02182c23b54d18c7a5052a67d1f9299b1f841d753038076170c2dd9302a99705bc1b5484f89a613fa3f4c7e9109d53260879316a98f041c093526d8c3649b2a62c08305e9530e8fa92a32983186ca5fc6d5249552f61d98671106e1f9aa5dc6050c260a3aa5cc63b0db61cc2a5bc45d08d21852a5ac43708ed52ce08a86c8a963041408e54af823a50f442554ad83a607f23c3c2330425160e2c185e88eeb125c1ff406180c2017c03181e30f521e1c3ba94ab8236002405154a989ee0502a53c109024d52962d485e6a86350c408e54a38a7202fc3be881ca9430234057549f87f252761fd949b8df6140aa4cc76d0f49525e3d487868ef3022405f80a50ede1de2a4ac6370c2a09dc2c75493823650f409a549181120302a47c08b01da033a1b8d1cb23f20dc2a46c7e30fc247748e58370a9171c44a4488390fb221f41b854898d561ac4a43d25f290b477c96d5483847607f2936d26d0e39520611e81faa8ff0bec1a8831aa58b0114962547d8746032c1d2547ba5ba21d2a3cc6e90e0551de4138702a8eb1b5c3678b82a8e717ac92f547181ba036c7f8546f82ce0cac1b6546d81d2037c73a4f15807200f401d8f149b07196c2524d1f82ce0cfa40ccd6f1a3e16646c145d58eca20642ea546b8102020c1b5545780f6515aa34c4d30a05519e37286cd0e06218442d88330eb6166c2f5924aa8cb05841b55463989e51863688b86a8bf1f7c3c9545d8ffe140aa2dc6eb251e49e442154598d821b1c281545780f20daaa2ac24d0545514e040836a90ef106443b545184aa1852a27c6eb251e4de4a26c82710f5512e13e81faa89305a40965447a4aa4a6aa22d2550e31510e07a80b4a883057c0a1543f81de034aa1ec7810f1950ee3308614a87303b405a54378ca61cd2a1ac1331ef150ce3668718a8631dcc3c2542f85fa0dcaa16c07905e94c2609986f528510a9610182a4896b039425a9309014d50ae312929aa8530d44a13c2fb0691501e3719406a84b028422c542383ba15d2a10c6610df60fdc2d7541f885617a2a0ec1e10dae15d2395c6db0e55506e372930ca833094c149541784a60b0aa0ac2530c29504e0f0831aa7e318949f854118cce0e6c3a6540f83ee0cfaa06c3570e09502e1be86c8a8130dec81353738dba4dcaa03c71d280b495439c53d78e921d2c36093d6a807159ca00c6fb0d914ffe25b8433275319849d453fd8dba16329fdc6d517014fe60fb8336a7ef057409e53f583ee163a9f9c20705414fc63138ad0a7df49e49a353ed8df616c29f5c6f3040e4d1c96fd2df068d4fa62dc85b0a7cf209c38253e58d9a) (q (ReplayFast.packedGroup 6 0xfe4afa83fca967045ca5940a5889e062404480a4ac7f03646f740a581b20292b1ec6350b1d58ee13b8614ac2b0edcb0a563989025852b1bc07f00f60722b1ad4b7015d58ce20e8084ac631bfc28a562f8836125c1fc562d888a12c2b15c191039158a696187a3038556f607c95bc8d0b11141e94297885218dc34285e8851b0a343038296894f129c1f45627834653ca3f7c7ef0a2158962d48216ac47107c1fe562183f204440fe561f82de10ac28d561d81ea02bab0dc0f5242558661dc841907a5585e0a881952c1157fe37c95ea8fd7201440187eb0ede57fcb0ac40707c9584e1228084ac2306840a1560f8112036405f560da9ea04fab05c41d07f1582608295dcac0f043c0a05605811603b40575603a91e0e649b548bf847e487a45ec8bf117a0212b00c6650e9557fe00680a48bdf02342f755df8212577a0e9c1d3061d0cbe00b801f0109042e085812686430cbc19086c8abfb101c24084b0a9571dbca5555fb88a20292afcc46b07a50cc612285e4864704a419183310d9156260ca9588abef0ee443b83f92beb19842d8412586560492047c08f01221852af9c485032e02faab0c2332ac1572e01c95caabe306c49c255ef8112113405355ed81da484a24cc03f01ea0212249c49309321852af5c6650e9957a61cf8212abcf1b34925437184960dc2af2c6ef06a24bcc92f54b9871a52e2af1c3bd07b10ad624d849d0c290ab615682b50c295296274813484df01fc04094a484cf099c2f9826e8b0710942c155e1806207f23c4c1550f120472aefc169024d025604a82ad01a157760c2810d8386043408e520981fe4822aedc33102495766147829501ee02baaebc09324ed574e30895d29987330c69d55d581b632d2ae9c29529060a4aae8c66d19f132f665e815519f556ee2e08c34ab2f159cadd9596ab9f16ec5fd55bb8b8e4cbe2de8c3e9a1f56ec6b4840d1af53416682932f1a1d573634885de999b05640a88cccab974b0c3c2811cab9303b404580ccab8f010c01f8294ab83184436285650ad61adc149828f1dae5702ae2d5772acd349e69d83ab1a4d520e2b2856b2905570e21183d6ab830cec0fe54c782ba531aadfc39f0e99330e66183171a11514e2b38565048a514c2f255bd88ce02ba68fc3651a3e0daa682c22b044a3412addc41508223582980c1cd260156e60b394a6ab6f513494755b581c203a464c55b38ece1d8c3b894ab8f0252aa090c781024130a66148c2eab6300e401e8cc6ab5f0acc17a55ad9922060c66155ab803e01a40574c1d8c12183c24f8c1d199d56a635e86c309fe1824307849f19f233dc67d959f19fd0cb619693f4ab4f09041b54ca78096011c653536b81160342668d235042d332631d86b726d614ac3984cc18cda55f265fc791026930762b38cd11996330465f866d199212042cc8c1cab4b55dc6c655a380f601e41b655a18102020c1b653878c324e1aacfc48109ca3012ab4c5530a921ca29b5c6b70c7655a49b5559d82be566e0d481c8ab33059409655978aca159cacacc472b2730e42dd8c40a63704d498d8510ab230424095558f880e1d8aac6c4212afd4fd62b2856b27e9562e8fc87c4ab13052c09a4c298aca159c61585bd1851561e35e86c30a0536166c68d850dfe3532ac2c5670ad6085aac1c5650ad608fc0fe5581847e0a42abfc5650ad20f5aabec29f0f854cde3799347040e4cdaabdc2e9048a1a62abcc34519a93b5e0208ed6aaef15942b39575941255ce50385bb140955c62b28567187a312cab7c5bb188955b643c956ba3ba0dcaab4c7251d31559e6a483ab1a6d559668385711a81538e0b78085048208f414854a98eda1d62993c179264d4fd611e81fca64f05d493b52bf9a0635341d58d3899cf35c46c084e919cd490e17186989dbf361c0c2818719a2327c76bc109011a49da74cc60f0d86148a747c7d90f7e4fca72fc6d90e6132ee43a93270761261e32286e324bd254636e93f49207107c4c340078092001c73947698ed2144227dc6010c0e0b0a1e5c7f510250cd60eb830e822318dc2c6405982c652a202bc16309ee0f02003c111009a3b6427d84f71dbe0f2c0038ed707de1b742bf92431dd5001e19a8e5f009a3b6427d84f71dbe13740258e9900ae240c003856d06823a3c18b94e31d71015e26e800500ae0164188811f0f131e2440b8510866b0f2c0268ed909f613dc76f811100963a64901833506621b747478eb907de3b5c4a88eeb130f08e495f49518dfe15c44c343ef87720f5a1e5c04d1db213ec27b8edf09ba012c74c83ef083e10649088eeb1dae3a3c2b88007800e015c02c851107961fbe3f7881289f7012c74c804d1db248ec77584fb1dbe2544040808312c21bfc1b58eb892a313ec76f804d1db2012c74c923b1dd625440a0816119752546088802f24861b741eb8ed712c2254437f85711d720cbc747524380963a64a718cbb9d721bfc4b044fb809a3b640b183c1883a146a088c04b1d32013476c8cbb0222058c27b841d028200bca7a85ad07f9044e21e84a48223044c744815f00963a640268ed9197604442d694f5078104460258e99009a3b6465d9243005e00b4088821709f6020c1fe524382be0f0609e81a91d99044e0268ed91976559c27d9565009a3b6465d956700963a642d686c9078253d427d81b70226050475c80810756) (ReplayFast.packedGroup 6 0x5d261cc970c9013019440484b0ae8f163c2c98419077218d41e9574580fa3c1604081c89c47388c7828185030e36b2b96c5b903ba163a5adcb5b2e5a2bfaba1c35706a22e42ba0c05507ea00cab9fc0830a355cf607c964eae7748e415f82c704765c6aa97d52f0e055ce6255847a900f201c42250d7857e0af4334935e9d4f3a9c24390d6ae6f1784b77c0fb0391448e12182f696b70b641658b5aa2275bbc2914f99a2463e64276911298d7170463557358136023423b573380a2013c0da5731ac32163420f955aae5f03fc17b572d85a62acab95c6bf0c16148ab94c6c9296605fc95452d1857e4b441635317a47e4c5c284555baab6179c2c653898dca190c2e0859d27121c0ab93c8272d5d5c9630f826aae4754a4b57528ba516163c8ea8594ae430dac19e571f80fe08dc093833cae3b0b1cb8dc0f105ed5c6637186ed185d4ace29a92b2a52b19a494a4e45886618bc72295ed08ed5c5e04680b28cef1b3cb7f93c127bd15ce2e3861910521edc41b857304d6113433b54238b8e1b3c30c94ff130e0b2443e9423051d5c56318869cae27093417f82072e230d1c15087bf0f9d4eb612a93acae1f16e4338570d84ba4902b85c2d329fd5c26083813eae0f1b4cb8395292dfd5c1e2e3966aae0b1bbc8e591f924be17e48e25703886e18bc96b46ada68a219c8fc91cb0da618849cd91c50d5a17e492f570194162f9c0508ae8adff171cb5756fd887a4b5ab7dc6e30d9a1f8c3f0875b239651cc925566b8c9259aab7cc44300655bde26c84410a455abe37496aea4cf10dc93356f5808601d4020807306d60cdab79cd1f06715bc6317843726c65bbe3618614addb18642e38829106e15cc225866eadd718c4b74c257051d5b9e2e39477a8ee261aac5c2450bd153fe3228619130e171ca7f552783c2542cac59526adcb191416c95e4adc70b2c1249350adc30d4487656df849a4d1496e91c4adbb16f49a356dba496219c8fc86ef238a17e4a9f56d98cba094c1718631057e0d0414756d784a618c430a56d5883e0fe2966c2d325995b4e32785bb2cd55b4636b85c728f14a86318843d25415b3e2699362a57314ac3978605257154aea958670aa0700a412a95d8a83b188c36b85c728f2540ca0e52d98c76095c96c56cda8f25b2ea268986ad93092416691e326a21ee4439531389964c4ab63d4bf25ba2132b04c5bb268d542e17e950aab77171cadd547986aa51e29dcc61b27711fbe20787ee821b05440865555829658223f5c0e50fd50c8e0b3832284c30984aaa55c18c065702aa9c6e32aa557760a895dca7171bc49c554958aca52529aec05526b95b1603c94a6ad1b104cb46566f8c3659bab35c61b2cd5592e371964a826f01cc09b53f7820e4fdaa89c6512a2552262fa9488ad8719149375631882e58c2982c0512609598e2969662abe7037caf955f7883257daa52c14f294957be06f95eeaaf718c4abd477981b21de2962c24525895b060a794eca9cf0894a7354df8856537a9bcc6e526f15a8607b96a0ad3b058cb4e44638852118a2d0c41f0b4147c61c491f0ac0703b4b014583847e160ab12c2392c4957e621195f8ad7f1be4a0845738c3215caae9c6032ba521463268850a9230364a48544b8476512aa38c0df28e151b6075946ca7e3186c9f8473d8dd61cf2425c1491095210e3758842908308d4420569781da5a5aaf6c08b2bd9001e023800687df10641f7536b81da4daab5ec4232afd4c0e37b9302a7971b749e5539d88324e72248c41b0921491620c9244a473010c91c56bb8cd2032c16356b985a65ab2b5bc193032a3ad2b5ac2d3267e53029dcd3b924dd59de1849676ad674e8493756b183063caab57c3570e05549e3689526a9a3534422f8290ad5b543c426541985c65062b55c1b9075d1cae1c6872aad5358642d756a786ae2152b52c5eb0be6521a153c0bb0caa14dc39a887d0f7e1ff415385fd091d5a8e21b91c6a5e3090497845b38cc616cab50c23b04fa0bdab4fc2430bd15a7627c8140abb7059caed563d87a658f41eb569b81f202d2b4cc4270a35576eaed810aad2f022ca4796958cd20332b49c66927090f2e1e58510a7fb07e49fe81fa96b308942b881cd03c9025607880d1012a2d62060c00d01815a4630284a4ad1f0904a16836aad1b1214258568b8c621a6ab18c15b2c615a2607b964ead0f03c49c256858c1a184c254568381f2119ca505681a726177ab3fc2b70c2959f6300860d051d59ee07980d0a413090c90456798136026430a45a18b4212541fd5677860e00ca3c3c1cf0f0d59d60be8032a60b057c9825673881a112c3f7c7ef079159c615680f110bd114e2188452acdf0b649cf966da4d619d2b35c2d30ce159a62b485670d861af427f966788360feab32c6670e8a1af430a42c582ca072215ec2c50c1a0af2151c6490545598e21b86390a46598635c87309cbf18cc72f51f1a4821b6c8f8565f90f259768ee93deac8f591c23856558a6a5952b2dc4db0a4559660f681da88e711cc23b863507dd595e077935eacab4b4c0ce879b10fd594e0b294a6aca303d4b27c08d2425593671281891e9d592e366953aac9309341bb56478c7a484c23d564583c2418aa58c14929611faeafe84810fd548de96188130a2521de25088772c3248dc33084a4ac870f4cb0c83bb093d5906315858eabeb)))) (q (q (ReplayFast.packedGroup 6 0x25440fb91d5005601ec1219870b13f092c1bb589d840e1f5c3e68346b13700b40c056a98c5a1b64b545899a5c6625e92a9274b12b581414858818c566202c49c64527716246126987eb11f484415f588d8e22092cbb7c4312edd622ebd69346ac3b159c2ef8d8ca90f0234b0e480b8ca60934a43437586ea14d44055889acf20602c43d56d24bd0c4e2ba83130e05621605b82c6b1073f2430591c6b103175c34c587f8caa10c441d587d8c1a0a4ac3dc62b0b1951cea39871cadf35bdcb7c8522aa5b472c8fc952cb0f3194429b8734a74750849d183f6b0ef18c4149459f8c96167a3e9c24b0c4e1f4ac3ac6b70aca48e419c5873ac321402c38c0af051961be8e3860b256961b68a9915f0dfe43eac35c6130882110cae38032b0d302846fe58078d3a10c4c035867ad365d5c34e545f8df21b2229dd45f0a756196c1c922b2569618e1b887b2b0c30d7437188548b1f5d342c74325864a1b229f9c24905964fcac2fd1cb0f65617626981af0a05616eb4d8112b0b3010c020833eb0af1944218948ab0ab189cb6d58538c0a471ac28d2a327a95c260ae9708a8f751ec9cf584f8eb64b8ab54c6570bae5aa42c645fb8e1e17eac26d6a52db5612e329925eb093472c4c358478c8a186ca9f584586ba0ebaa44c65d244d1ace3eb94888bf717ec359930d0fba522643d952c8bf717eca445843836a024c06854458ca6511492f52af8cba4abac20c6272a7d029e04480d9014d5b5e32e96d6b07f140c28084d507f560f6328953eb077199c95758398df21d22a62c07d298960de3339226b06b0d5c8845833a0a63dac0c18e48b0630d74b5a582f83720d5c38c92a3075d60b68ae8ec303323ebac15c75f30530d5cb55582786fe1852722c4b91c8960962eb869ab0471be41795821897210cc23a581f83ba1b649ec5371a6e204d2af5c39f2bd5604e1c49812aa371ba4a8d581d8cbe16baa0ac63b19925052ba7c2d32e9d606e21183dab0331be4adf581585a66052c0bc35d2d7160563248674ae9b011402185948b1f5d342c7581387365c32adfc6672b7d5036374940ca01f374c808844d201d407e710901f03063d2ac08c4c50c5e603e29494b4af77189c9cf82cb04925eec437580d897a4a52a0dc5632835602e32e83a88f071e0c402580984920b2cbbc58078956115a902c3572d5e0eb42dc82c90d35130623b84c108f117b638682ff0dea17b4902924ab00b105c91b5803acee1b22c00c4ab0aad5ffe20a8766affb19a425257fb881e48dabacc4b72eb15fe6a7e93b4afef10c441c52178c4a195490b57f580a601542db57f38c260a42bb3c6432ecd291651c82cb14895fc636e93baafdf073c10a57ed8c861704372859cafd707bcbca42a5822602dc1524b6596ca25445d457e98df2213aa86d39f25465432bf3d383298152a6a5497deafcb18dc2c857e38cce3f22a54c85b0eb6579a180c34906960c0402594a9041140861d59020afc318d42c642a58cbe1bdc15285b0afbf17043728702afbb18d42c857db85a60eb2becc1ed07ad4fa62b193e8afaf12b422957d5887a4a52062c0c502014f069e096ae8a7f1eac29f57d383821f0abe8c6fb09215f3e1228950af9b191ca8757cb8cd210f430a57c987ae11ea3dcc5c70f713cee80781831e755f1e0138126af8b06940e457c387564062be0c669093d5efe702844b1c0520ae040807f0bd11ee630f8575105620843dc884904d25ef62fc8670af771edc13557b9adee47f2a87c4ad0cdd208e411866eaa17543ca8557b7849621d416c87d923f21edc3f09725030e0ec2bdac5e12b4d5ece1d190ecaf630bfc1ab97aea7d31bc498642a18f7e20dc150867104064fa2bd7c24d05a6543c96d57ad8b722542954d36302f205d495457ab8cbe1bdc2d857a98cca31f2bd3c5fb23895e9621183d2af4710dc88957a1a0aa3a1c0cc8f82af3f1814309829498fb10cc63e54d1877a5e1a1ddc25329a20eeabcec1b919770b6465d54d18c7a094c2b293cb03ee53421ddc5650c6e4f2c1dd9786af370b64a88579983725e5ea6793deaf2b096c10881daaf27010c01f828caf23197c2d8578f840616c2bc2c4a5085e20e2223c4470ce9163ea6c97850b1d5e361ab83aeaf1700ac01781809d3f065c74f5789ac325362260c4c107ad5e1e9e589512f0b10941e95783896e10cc23b540f8dba503abc0d11b089a381abbfc1971ffd5df637d932aaef7568c9105779814218a4135577786ae0eb2bbac07f00f20bb2bb9d5d903d64a1496b40b181ee02c280acf411c2e060c80a57719bde3fac0c18f1eaedf18a441c576d84820bb2b5bcf7d03323a0275fce791eee066480b4e838312405273bce831efe06648274e679cee3eac0cb8e669cef06540c98ebe9ccb39948038f75033239daaa1c6e92a853996b5b8f9d032e3992728ceed1e1606647284dbd9bba36440cc8dbca76b0e1c9da52b18c8e4ac2bb5cff71ee6066473a576986ae4e261039388aecf17043384c7d896e129263ad22100f64f4a636cc7d18da16f463a57658b8e31dabb1c51b0aad5d8622f846d0c293ef61f18fbcaebf50b4b77575d8a5652e2a82c6192a095766aec808d05295d6e12182f4aeb310cc94a43bb87761852babc0f701695d56300860b08e15d4e31c92c6aea3108cb7b83d6ae9f1924338574d83de00caba5c3bb07a5) (ReplayFast.packedGroup 6 0x10a4b0958f99dd2064c7e858f786ba1b4438158f5887a633ac79c2d9256163c695e86bf26c563be065929523fe12ec1fe58ed8dc61cd2c53c25b2f95625637786252a7d601e8e5984aa88f511cb61572d90ce472c94c42a9846a07541548212a603087c9805511811202f2a31c27f2d114f0e36887c7104e51fcb9691e0a78313d4250539781ee0bda6e8cdd103123c02827c3a9248125be1f986fc92d7629c43648cb84ba4f0a3d2c5b924c10dce32e825305c60dca383c1ab058116d6a9b80030ed10dcec4a82c0838309b4507896b18a24e5c5c394630a56232c3aa8c4b209e09b44b58c510cee30f4c0b863b04c60d5c17f86e906e650bc3eb91f90f8e1f3441387070fc20c6c99991e10a1e0ebc0e087a486e709b44b58c510cee30f436c82ff1866134c9b185b527820dca4b5c26d12de25ac1ab82ff0dd21b34c7398e90f961f8c42d8349068e0ebc1d696af029608840e084170ed2138c2f653978db609b4507975d15da413ca8888750c5a1d5416482cb0fb21ca49cb9247167a1fec2928beb181e19740508629300d638631798e0ab970414ae558eb8b724782c74c6cd281a216cc73d1dd0eb647142f9924aac3b1594b0e58758d8a61d2741c1831d05360e25e8d82ad1b037cb46413780d604dabe9c62b2fa55fc62b297f08b3f1bac2cf58218c5e608296cc38b25b14b1602792c4a4331d4490c48e98d9e23a22dac5b90b8216d2c0fc07b0bd116d62da8c44a09f09b4625979b15d91c1e3e388270636607c3834f0b9b6e413c78581891bb9627617f989d2685486629598e50e524adc35a9218b1cb180430298e3a5ca1d121ddc65d05c60eeac0ec6f7303962ae21b863931556386262869cb1bf108c28d58dd895611da9b4c6db26d1636e3a2922b0e91633604098ccb1b31e1cba358d78db64e5ac6ac6332e99634e2eb8590b1a3134c21e91e707ee15049d458cf819647fac66c079099d632e30d939ab01b4edcaa396dca9270414a4948cbacba232a9ccd1dd2693093496d52b18c3a4ac2465c3570fc6216c1d7940d036e4d222fad3990e3109b6465965f0dd2497c2fc898704da603421e852b2572397c2fa87550d9e30dac06c8cb2cbe1ba492f8651130e09b495c87551811232e465965f0dd2497c328984b130e0d5c5068c4916763034bcc843d301a2a0ac64c4170ed1631e31687550e5d62b629584d3315a1cc2c62c43d2829630e61881331505490e318865d248562e6322866eb04b187456a57f78ace198c91357d38cae6092a39c85b10b21d6c8e59472af132f5c8f38bdeaa6f053c98d5517809601241a654dfac0a1292a3cc87923ba50baa12c6252fed1cb636d872ca693142c2ac51e18da251e2429c20331722bba2fac2ff0e224b6c1bb85230fae17d44294c218d9e54da575c8270d652b964058b3692d3014409c931292cb0914a6f472b8c761caa467c36f07211f061ab83488f5f497c947865118410b7e32e82c084db09b446582df119e31222e2c4ad18190b7e13686e905fe202c4658b3b12ca25a435988310f9a1ccc1b7866b0cba0d5cb828349068e1f8410183ad075e0b24110814b01ce2b9457582df0f86094c3e082c1057e1ebca3e8c0d0ca20ddc127820907be17144214ae586ae5c143f083ad05920ebc17f86e90d661f341a38203069209b440588cb16761974125887506ee1f743288881181a4ebc25e819515064a5406586130581232e37486cd318117ee2e0885084db09b446585fb071a233c57345fb919617ec3688b81119f597c4c3426d90ea1f643db824b06ee191432088cb0bf61b4436782ff0dd21acc3e6880b119e2e0412586e905fe2cdc61b8a0906ae54443199799068e0b2453f82032eb2032c5f282c104da5a140ee9788919f092c1bb86510c8a3024465c62d0bf61b2ca8b47b18eaa1a622fdc7b10dd20bfc2fd86b3104e1f3440588cb119e0e348f08ae715520d5ca0696af06920d1cbef85b909c6080c57298b915c1478637482ff0bf613443598827049621d41bb87dd0c8a192c3288881187e30248f0940d09be142c1fb8c2c919f1ba45838b8106ae5034b578349068e5f7c2dc84e304062dfcc5c8b7a9197509433582ff0dd21acc41387cd10164d241c689b31196233c1ab9705281a5abc1a483470fc2105c112814f075a5f4c1d753498c5a0d9455c875526915096c629424b10f18b43aa8728a84b098cc6148158ff650923d8c6e905fe17ec35988270f9a1f1c405835528f20c7418d870506920d1c1128149082e138c0e68511102a1ec4104864b310d631636d862d2a2d4d26399836f06ae5c14884885907465abc32e82e32691630e1b7838e88a712ac22958c185fe6132c5fc253058162f6b4c816f0ab162ee302860b0d3162e637d86630b6162debc583faad331564b4c855ab16b194cb2458018e0219bc2859800879f18d494183cf006554f612b953cb0e3134c37d940130e213fac59c0bb0a6e3b2a1e7c3cf08e1509e1aa9426b163095c17658af8c56163e36e858ea82b19a4a0a54018ace5002a92c6632a4916d637d85b4b15b1ad428158ab8a5a4ade95b8728b15318c434c58818cae6202bc8c5b904065e42bc7c65f0dee5e3ac53c7c706356296ba085b6b147186c38e5509860a0cfc0849508b1430fc41e245b58b1a58642da5871860e0fd48fe540189a650028ead3cb2f0e)) (q (ReplayFast.packedGroup 6 0x10419e5721854a01d4021804100e65c82bb9c1ef2e3f48e42db99230b615b2e152830530b25dca518c2d914612cce119971e8dbb1bdc32f981d31b216c236dc04b26010d2e2de8850854b2ccc36d86212d960d2c15286b5326264dc5db86dd2bcd64c615286db16661884c61d5e710ce47e49ef46dd90da209c1528b330d965bfa36dc6db31862cec1a582a516661b7436586b50dd264dc624991506ae186416986492a55630e36d86b506965b2cadf82a517762a0c1ab9723af3228329d4c6e707c619349d456cb8db65c8c35a834b2d9664dc6245723ad960d2c1528b330d961ae435a9363282264dc4ad895702f60d5cb919851318626cc5048631070e1964bb958c3a68a21bc43988330ebe5b74c148a7d14fe62463a993a4ae4726ec0bd9345305628fab65c6b50db60d2ca0882a51666171c30c86cb2d965c8c59d56cb854a2ccc36596cb26894a8e9cf92a325915c8eb91974e9e774ed4567434b86961b6c6288f3b054a2ccc36593452e4f5c9c4365849a3922bb2356c6470d5950663189418b07b1c44c48578d8c5e1314bbec43732613cee59982a50b7a0d2c62299271e765df41a582a50d96283c293871910e61d7cbc65773aee64ed2bc6c1c130522ef40bd8a84aefb0d2c36d8c50acaf068cb2b4f3b86962fac5998f3b0c42197c15286cb0d6a1d143a98be52bce5b2ebbe886cab6f1d7cbc64f3b8db62fa2708cf3b1c2154c63af96aa98431b8c610550f84da2ed29d8c5bd10854926924929498435b2c61053a98b7a54c29d1d5b72d5d2cd6c2488668d5b171ca87434ba7520d2c59993a30c420a94c6186e30d961ae48f28525276e219c8e5984b166a28fc0bd86ad161d2cd629a8b312522634459a53a986962ccc9d18621054a1b8c365995b16664e8c31082a50dc61b2cc1e434b86964e8c9d88b330c420a9437186cb275260f453553a986964e8c15298c30a6e64744fb434ba7462ccc356866927464ec45998621054a1b8c36586b923ca10f429293b728e61c5443688730f9a1d7cca284a501260a941a58a7d3052281a1a5d8c3087a19a4252804f093e4ea41f9834b14b214d45d8434b854a630c37186cb0d6a0d5cb57940d0b7216c41018211069659d42738948b28b0a949d193b116661ae48f28525276e219c8e5898710e61d7c25e8a7f28b760a450453b196664e8c35693b1054a2ccc0bd97d5095612f49c38bb6a7634e8c0bd8b330c420a9437186cb328a60f45d253a3854a1b6c9d18a8302f6651a9d1d3a3054a630c59986db0d721ad429a8537186230348f2843d31a219a462185bd28b60f749d853a3854a630c3718b330db62cecb85984b189221ec413995d150614d429b8c31181a10f49d184bd0cb6127c62183dd0b7a516acaec2a50dc61b6c59d984b10f247740bd93431775656e59399598ca654faca8d9510a9a153c82b5951a36a1544821593d8dc66542c61d93d054a09b4c6186db32af05ec5dd595584da2e92ca9c26d175917162e28be8aefb209cb7f45af87e2127a153c6572efa16bc10182a6b2a350149a2594f8d721ad427f594d8a1612ac2af594b80924be26c1c43d1b05651e1368bbab18764f4ca3887b0f9a209cc615949859647a2c61c6db054a1b8c59986cb0d721ad4b7f955306ae5abc624850b26f216e4621932b04060d2c0978503318564f6599993d328f4ebc15242a787ba0a9aca2c26d0549650e07b94a0b27f09241b359399416149c5f3592fa51e2ed2152d9391772282cc9f992f054a2ccc31086cb0a4e4d1443391cb328605ec54059438e764acc38a8c0b185e6506c688c40b27f649c5f3593d987621e2c9dc2c9058564e6c978b330c421b2cb6d82a5989e0a9435a99378ea64af2c9ac5e50d3d64ce35c86b50a1164c62948470b25f1b6c62642a5854a311c32286ef16661b6c62686210d9654fac96c5bb152d64ae43398c1a3965b0ab69c5bb10a10a96c9386db189a313c59986cb0d721ad46238be73182479429292e310ce47e4c958b390c924b8c43788370f7e199431082d32ff25b4cba784ab188216e4152592ba82264a69ef8bb8b1832f9c6238b330c421b2c35a8c0b31822ce4a088bb931ff0bfc9cd58c1895a282c29397f9b1fe4b8a90bc527242d5e4607f84ce98771d6c9a24b3396661b7461c4c358dde6302599cc3b0dba1b2c35a992916661ba41ab97f9187a64ac5d982ff31ce62743e5885b186a0d1cbc896aeb2571b743658c3b32522ccc1ab985115c65fe461e86b9276a0e7453d8a0530521f8c3ad91d326c62f82c28d851273d5fe636e9929166630ec37486cb0e6609b43298bb330825fe457159298dba30ecc948c3d04da2ecc0bd8a05323a29eac94c6dd0d6a199c1ab874d28220e7c5d98a7b2f3228129d1c6cb0d724e8ac93c6b926c56496bea854723c9648e20f823f0bd15dce1c19772b05760ac4395921881a4be2c8fc4290bc964760dc991b86ae5bec1d759198dca186c2e0954ab22f186cbf695470e3930ee36e86db187556eec2591df26854cbe61b932f188d564eadd9592b22b312462685c71875644e4379911906e59aac87c6b90d6a148c305874c98e317042dd8c70b21b199424f532381264c8a39ac5350dda1cd2c85c41d07f96426084990781260602c82c35d320720d49d7590181f60bdac7fd26b302963f632282d923d163ee1ae83acac27) (q (ReplayFast.packedGroup 6 0x66bc3838d26957f08f469d8abf2e8515be11e8d3b0ade0d4411e8abf1a7633ac304860f0c06243496b4abf8d8a34ec67585670d6e616419c833b02e64844656456f8ade33640d783a48adf33cc11e8d3b0c221b142b286030ace15ac35b83451a2a085c9088239246a0ce46848d57157e2e2c5c98b6f0ade51ea679c23d06a234ea675c05100a666e266dd57919d532b69fb99b891f3159c2b58299043623e41d18d17047a34fc1ab99b6931f0d440f08d0691f3159c2b58299043666ec6568299047a159c47c8207131e05cc1d48a9b144a34fc0dc834519e6336c0af96ee995b0a6411e8567337a23e4103898f02e60ea4cc18d292aae0a7c65659bd8ace15ac14c821b3377345c1bd8d14b37333641a28d14ae271bcc3279712b36f31e41038b5eb35328b4cccc1c113c56636cc68cf6aaff55c46c6423d847a51acabf598d99d616646804d119a223632ab1c411082e358aa5ec5670ad6558a11ec23d28a715942b399991879344669185991ae908f611e834f3352314211ed4531b1a1d5411e4c6b977a26460e08c4e91f3264410388f8847b55c42b5856518d608f40fd8cc928a61d5c6c64c6b989655bc6258c6b141e1d5ca298d570ace31143218565187a18644b68971069e3324392998d1dbe52f2637cd8d1ad615c46884c6ba8a615946c68d6b1a2215c46358c6e82e705cc0bb9276971f0b041d44aff98de2bfc5c7432f865e484acdac42b336166ce30486030d321a7495f8b91848a2e42cd8c2432da9666e2b2856733362bd2cd7c5650ad66622cd6c35d2d5966a62b28567335166ae6488d51089a354acd4cc3d188a313ccd4934496af188c5b08b5716be579ccd4d38326f1669e3488d4cb34b01d403882ec991f34946838265191d668e30486030d32154c34d59a185220e4accfc5670ad213dc1fe599d82be0722ccdcb030b7a2beaccccc450b7a313accbd33f26896656308860305220b8c17492888193032425259938c86191c6115991abda0b02cc7c5650ace01f403d85e2aadf159cab7598d85b22bb2ab3d5671a0155beab78c6b8aca159c6358c729a7319b469c4b8d8d8a1adc19e85650ace36346888d4d19a60c5c5c64d279a4e33c2cc5c5650ad609eccc4c23b03f5574668095d119d92bfe0f08afeb30f11f406955d7821e575acc2c4f7093d660e69f8d29075633ca5c8c4292da92e365c88b8b0b7a2e32787c6070c1a1a626f0cde11e1e061c6dd4de1830a378297ac42725e9167e96a92790b3d37860c48de0b303189caf3597f8f6a1eea842d0e1210a099471f56918c025a42cbecca119a6060c681597b85960b644775807b00e2162cbcc6250d9a1704aa292e2b2ef1ad435c93f0b2eb5b3ccb9c06b00de146acb8c4b7094164fe76d8487233164663669918b1db16e4c3d4ee9a36a46942418ee8b13b1be426993f0a7f710f4c4e44338cca10cc25453338ca263b2951c65f0dee5fd259ac61b166a579a3f4c2d30fd26052702c627327d22fe02188be80b3107402c84f7005e0fe26f5cdeb1c0a08dc10951d58dde4cca73cc62730960b2c12492a310fa21e43db875b04d6061c94d4c099cf22edc8ea8c0927f6312acb5c653059657929fdc17b32e1302662593fb0a6e302462455038c6e07b4a814c0989a64b3c60453fb82f629fa8eacbb71cf2312ccb991d532d54fc602880550a11475629b96cf32ee65e48e3852523aa30245f298d127f61894cba51d5a38e149418294012d9e311c9f28a0932f62fe438a862127e22fd41c391d4b2f760ac97159798a6e10f4604597794121b2c29b96cf18122f94c6886250a4e65d638a8c3eb2d765ac53f59739cf265accb94a87950e14d42988a70950f2a1c29b8c14b2e7312ccb8cc2d0a6a29fa98bc6c1262d65be11d9900b2db18f4963529d87b20fbc25b97832bda128273cd29d1cf20e745db545b8362151c0894e79976e4a7473c8a7f243210f4332838328b61afc35e91e50c2a149430b8c49188e4f94cb6545b870610f4332839b10d6311c624996f27ca444c30b945b2a7354e43f1596f82fe05f41c0843d0a4a14742a38113009e57c403892d724ee185c36486cb32db1c74439875f28b539e653f929d18120e6c06a837b188e0d5c59b80bb141206e473c8c751d554a76cb58a7f253a57fcbf180d5310660e42a58c0914122cdc05d81b91cf54a7694e8a7f0a6630b2c27d84f105d4a76604866525d21d2c2a5929f14fe30b494e8a08b2d705ec5db596989ca13a47e84779890a1de2b19c0552c65659e1038865105e47749a159658c761cc2cb1c1af29911fe610198848ec321343b096e287cf491428040c180ca1d9c3fc877b01820f9abb9c1eb2ee565863298716b2bf0d94884595d8306383ac4ec66509511cf694792790e791ace3e386b2b007106c1fe4e8f8c9e3a3a929c5b910a1219637892528d630a94307844330051abe379989c8d571abc35286ab0d622192b6dc7dd10e64a6ab6ac5670aca1792a42c6d32db51c5e38b96d50d525212b6ad25f0d461c5aa80c5b70b620efcb6a4e8f9d1e4d0a964c23f03f54a8e32992c925461f843519500b2b702846ea5947854a0cfc19d823d27a565167d781931d85494e3269252a7b31c8c9ec8670b26306e48fa59238cca0dec3a5540fa396498a9b9c387060a503cadc9372b1b3023401956cb870e5b2ac2cc2a50086) (ReplayFast.packedGroup 6 0x2c6c69540278806135a009d4bd0f1a00e468c804b004e33740a48b8d17221d8c00987ad1ac1004e0098d19004e33740a48b8d0072012c3c68b910ec6035c08281a90532035c3c687f3084e106c2148d631abe35a4a5284e90b32064405c83eb330e32ba009cd19004e33740a48b8d0072012c3c68b910ec6035c3d680131ac11eb607580e91a561db667a824127a5004e3c680271722337468c87ad0fe606a4213841b0852358c6af8d6909d2539c2cc801307d106a668c802719ba05245c6803900961e345c88763020a1af436285670d6e06a46b1958726ba357ca5281911ab6145469580e70ed906a668c802719ba05245c6803900961e345c887630352212c6ad85151a56039c2a78cf4972333742b385690806135c5c88d690816357c1fd83fd092e13746b38caf0332212a26bc5650ace32a20d4cc791acd009e0138c8f1a55009e6ad81611a32012c01c86090c22159c2b482c9044206a416081b3028604f40138cab09ae01f406380ef01e60fec67a8d611abe0544ac744d782c2356c3088609059206a416081b3028604f40138cab1a32088402580390aca159c26b8cf502a231ca26bc1611ab6184430482c903520b040d9813d004e033c0a18cab1a32088402580390d7a32b46b184d702aa125c3b184131ac132b6304860f0a9e6612655c6bd01ae03ac07380cf1ac233d424b854f09ad06a66ad8cab01ae038c07380dd192a33d4657808b03520332655cd19044232ac6ad8d19009600e42b28567195a31ce3b1840318e60cc46b44cad82c20544acd8cf49957058403d836a99530cc46874c8f8482519263fc5650ace19ac33685df1ad12e3611082251a562e346b44c7989ba159c2b484e709da358cc858d5e8a2b14546578aff81e20accaf8476da44233d228ac1991acd09ae6638b931a321b142b386b7069e06ac5d782071a160cf418b89ce835706ac1a2820999ba356c0d793f683570d3c5d7834519ba331c6858317039a054cad88223009606ac1ab8d6b15fe1d6403293010eda205c131820904d635a42cc8d5f18f2107428a8d6298f3159c2b483fd333e137491b8d6295ff15942b3840318e62bfc6b44c738806558c2058c6fb33e357a5e6cd5b068a337407d959c975f1b1435b998b0676520a5c6c5650ace57346b541ab971a06ac6954b8d81ce03ac67a8d6116bf154c6b541ab96be33d40d58caf01b232545c6955f004e0d1466e8d5b02be06a409e4b8d84fe35420d5cb5f19ea035c6ad81ab05664e125afc0db01c22c6e6a88caf192a02b604580ac95ff090c34885e295f70cb49fa8cc70622060c0a8811a957f662c6a8498f875633d2486d1ed251d23e606d80e7195119ce2de85bb188d15be0278053058d128e338926b249909ae3488abe847b128c2b7826b047a19cc4868afb131d08f64868673172615bccc588f9047a2c6c6a68b8d1a460d5c020834515fe2d7a58dc90d0ce62e4c2b7998b11f208f436286b7336201dc6a68d2306ae5d0c1a28b5f067a2bfe6748b1b27ed263e2b285670bbe55fa486c67304d624343ab823d0d22514c6a4490d8aca23e4135867315fe263c164823d0d8a0d441ab890d16362ebc1d887e30eb631fc9a28c72975f2a8c0dc8a2c9727159c2b58b57846a085a58dc17300a62c6a5a7ccdb19dd2c6e304861107324bdc0b9498f85922d3c5b0898f332d2bfe47c8aff16362c260e08b5e95ff09ac3ab856f0ce609ac57dc2e3072519ce13586090c22128ca29867315fe0e9457d81b105812bee11e870715f6559ccd1875695ff15bc251945306f619ca486d85912192bee30486030d3255fa57ac0410ad615a4049810900652ace1bd83908ce7182430882bf0e0e3572251c8f9094609ac339898f86ae2d7a339cab30aca2d3c2b38b568947128c47c856f047a0e1c584835106f634fa251c8f904d62d842b28b4f0c421b4cc7f8b1a84d709ac57a856f131e0e2466488f90c12183c2b285670bbe55c41ab8d5d16be31cc5e98b0318f2311c31188750de6190c16c87d91a6e20cc41b82b30b3619cc65c83dd090612ac2518c2684d71d5457a856f131e0e24664823d06ae2f4c5818a2d049621d43ec87b715fe2bec2b28c730c46183c30182c90d2666c41359779084a027423a8c0095ff159463986090c061a6434b998b2b1a31ba57ac56f131e0e2411e86090aca180c69f8af50eaa2bfc6a486990d2e662cac69565179a07046394aff8eaa0e2438383a3047a1824307861115fe32ac16086933362351420f84a31a86120c5c5cbaf16df07046134aff85662bea57ac23d15ea55c46a44af58aca159c2ef4acd959a0704581498f847a5d0c4c78b6f15ea1d5457dc6090c061adc95f95690d392bd6664856515ea159c57d823d0ad607fc6838aff0b76177c6a44b6f9992159457a856715f608f42b581ff1a0e2dbc57f85bb157e35225b7c23d334e332411e999b1a91263e2b28cc9047a15ac0ff97431a0e23e45c38b6f1a7e15bc4c78b8b1726323c16493bf0732542c5e64c8f847a33243048603191e5cf434d4b938aca15ac66481ff047a18243088707172666446474b93847a669a5c5c565199208f42b581ff1a0e2bfc16c8d25157e08f4ab78d4896df2d3c0f08ab2957f663c89147078ace15ac11c82168adf08f469d8d4f0ade2afc35b8cc9047a182430886c5074a0e8cba1833930ea))))) (q (q (q (ReplayFast.packedGroup 6 0x39c07488f9139e34bc0458b5f2b7a34d25afc52501ce23e44e786c316be4794a474b5f836234a25abcc990306332a57dc66b05ed004e74c80130aca15a429483d895eb280c50383e313ed2afe20984b125f614424e7c0e701c232324c7c1590296338a49dc04d0096346a444c1571a8d210607495d4907f35ec2418d7290270524a4947f3992e121c64e47a19a2225da3b9c6090c1e12923b6c77301451c1e07e81c88d330524ae545e38aca159c34992068b7f188436992908413363469c8d7c804f009c6bc84831ae108162de8c1683ff339c0ff84e509ce337a0ffcd6f09da338a064c15f2c2102e6028810f0f59009e24284871ad9004e30786c30a4607fc0098cc70aca159c2b495df1ac6009c2018413082e10246b08d691abe0fec25e85de804f009c2df8d60804f004c66395df019208240098cc7043e32bc6b38485004e1824255860f094a358c08480b901b61af4361812f0a0624ec28880470ace15ac40688130eee1e2c9618135043a002410b80bd040a34622dfc5471ad5032600980c9198d141635e86c300a201542824467af8e484a1f5c4672d3509ae03f94a6843f013c57a41ab8ace15a4c0140c98296082205ccd670026331c02086090c1e159c2b484dd18f2139466e8d5f00a25c2420080c924ed009e0098cc7008206540cb8cdd195e0144aeb4013802635040d58d2b131e087c64a80f50172009c30786030eda2d7c6b284710f41087e05c8027031235940c181ff8eda33d20d5c0b9004e004c6a085670ad60fac64a818319ea2f345ab8d188173004c6a08119045a08a46958baf1a15009e01380131a82054c0d58cdd020a09ac64a81ff023602e410f41ff802635042b2856b06220c5c6858d51050a07fa135c1ab19ba04140138d61002635040a9856501ca087c08d8311062e342c1a083451a31087e02480131a82054c01c87852586343c1a287071a3106ae0138d61002635040a98119007201440d5821f0f0a16fc2f18caf008e1d8c3d386991a160c5c08d8103001e078c3d68c9504ca09ac69547ad8ad615a401f98d88d33009c6b085bf007206ac0098d4102a6178c65780470ec61dbc10f878500a2046430486110aca180c2b5856900862ebc69586990622046c08180090066023464a80a304c64b2491c8d690d363464160866d053e270234cc01302322ebc69580471a82054c01c85650ad60d04ac181ff1a3235a41318cc08bc701442f18d0b0086575a2f1c21f0f0a178c69580271ac216fc0d58051002635040a98039062e046c002800f2bae1d8c01f87a7192a09940f145e380a2004c6a0815302322ebc68583170236040c55f95d68b7f004c6a080d701d6037c07280e91a5632bc64a8cf5179a022c0d38d190562033210fc0270172087a28ac23505624a22259c66d188d087e01c80271ac206ac0098d4102a64b0c0258d19002635042b2821f0682342c18b8888843f046436285670d6e484419e41ab8806104c2038c6f1ac5009e0098d41023206ac67a821f06220c5c6858baf2b06154c013421f8026046436286b7043e0cf42f18d4104d6342c64a86110c0634ac14882651359087e0d58cf50bc6325428a80131a8212cc0a980390aca159c2b5821f2b0607fc1a08d6904c63464a55804b0ec6273c2df89cc843f06ac67a821f034a356a10fc0130d8a046435b833b175e350410f8d5a8bc706ac67a80fd0026046436286b713960cf49b2833a8a2b004c6a080e301b234ac6578bcd0346346415895568357004c6a08153023206ac07380e101b634ac64a8caf175e00fca31804f2bae330c6b38cdd18f20654a4941ab802635040a980390ace15ac1d58d6b1aa2356c69586953316518c4208d0b192a346418b81cd03560a64177826300c21b6a259c5650ace0874118822d1ad234ac34984290bc5087e1bd80430c1218442b392111a320d1466e80512bae0b041d040278c12180c6b486992aed004e009876f004e087c69587ad19ea12cc07387f302a21e9c3c08d5b1aa20dec28a964f26ca098c6648d0b07220c4441f800f0235145610f8d2b0f5a33d46a88d5b06f6039c259815100261e043b786110c06325428a80a3295600241888afb05220e3a58dc47d07c91fce07c80f3192a32bc28a808901451eb65af8026843f009c10f84b316be33d2259c0270306061464a96831ac9087e10f83eb1929087e01380130ede1eb42598caf0112087c05144b38966004c3c0804f01261fcc67a81510236040c082927719ba2afe03981ad02791fce0b581a32ddd1eb6259802701fe004c3c086bd0d86017407080d9023633d46578103020a05ac0d1809319ba033c09f854f092e13fa259c02701fe12cc07080d919ea4ce465744b38622004c3b784b30146002496580130f02051c08e44b3804e087e131824101fe0bdc34a8d6a804f087c69594bd1a3200e402580b904421eb467a81511ac2009c6ad87f3053e32bc14c8c7f0ece20140d880d508fa12ca3f9cd6118fe009c30786030f86098c28a8d6b1aa23254b8b837b08e21c941c947ad8c1e1b0c3b685228f430624a508c948edb152c6b545158aca15ac13182652902342a10fc21f0ed9135e0b597c4843f0fac64a94bd1a3202e402580270072054455f81831a16087c3b387a10386356c0c8851526fe33721f5d4631aa106a60b596ee8173358407580df01ca) (ReplayFast.packedGroup 6 0x24641bb844500ce0b54312865305ae234448f82490e2d0b5eb96934480cf019c00c8017003a62ba16ac30530b20d3c1bb8369006a215444188c111d6221c3e9934510e61d7c43787fb0a4e028436986253082665c1d785f70ca20b5c16a81bf08ae648422c4855860a61641a78377119a234444a885501421a8cbdd48cd860a61641a799970596233248cc041008624641528953070e47ca4a9c919008a4f2c1bb862506d2254c470891f0ca61b4cb594953808a4f2c1bb862506d232a4a4288ea923332944638653312a0dda463c36911cd1f4e1b486e311e10dde3e9837712ae231c1b48043008a246431088e7129e164464b85b912a632669f7928e9233240436a85f3274232622f9c6e312bd0dde3e989570086011446394d9119a5bd41c389190be617ac3108377123d24661b488e7129e4d2c48c4ca9849a65823e9c7d3195132ae47588e10da661523e9c2a5125623f44a786d306d2239c16587d3332e24641a7830530b132a61b488e732d62402652c6cd0daa242264dc62b192d32661b4803f008a612c92f88e30ca260844724c9780860114c694b1b840e4752463c62f0c62231a4b5c2fb191524c646d8b8d11a123fe16c92f32d8523f602180450c6a1652446d2f3241520ee32286708e4b472c3e2469980921a622e9c52711190da658d836912be1b3439285d304da2464647890123c607841aa82fb12d5207e31585908ba72c6c1b4895f0e4a1b349cf88730ebe21b441387cd0c4e1b8c14c803510760d5cb57940d2eee4a441d7841702b208bc16b85d30602207c024806490772c6c1b48b3512bd1c964af83691636233499a8b3512ad0da61b488fd12620da439288fd192e20ec46388ff11f9325e64c891891fb1c941b48b1b007e010c02289951266236c12993350c7a0a444c982c911fa242c9e58c95a9fe262247ecb1b0e4a236c99a803f04a60da4499863d00860a444c9864505925792392c96706d2325c498807500e623f4188836d03c2010c392835d20d91c96020803f00860d7483b8f131bc61c948398189111923f647e8931926223fe31c803f008a325247ecc9b2dea23f431c88fe99372c6c64d88fd071209b44884c9b8c72326464d88ff96361b3c371803f008a0d5cb7389070cba608447f865124be21ec44088270ebe13149024c9b8d9e2c6c37182a507120d5cb739519124132661368b1a992f2e344a74c95886e14b423c436992ce2e3458d8073007e010c02280750dde257c4a786cf04da2464647890106d20d54b738957266a23340f08de320de41b483b84510e4a41ca18dc2fb0635324e7269197089a46da647c3052e4132363158594991715849874c8987265bd2643c5430e89321617f86cd0be932061ab8351121131fe7fe90f7032a3e4a63ccfd9208a15c48154b1b963625b2608c1571e5d2c6e58d8c1112be246417f87510ea6259c4ab8c738d9a632a637c0cb2d0a5aea614c6f928d1304600c801729aa06025e6c91f171a249a58dc96d07364bac3a8895f06ae0e6c4b386cd1636255c926886d104e5f7c981895296374cd4a0892ad0d825c841cb483b87162c6a3d9c56110761ecc9a84bafa7061c2a5c8c3fb0a112e3636c98d49637094c31d95c6939f014c02786130c160b1a47cc841115614c445148418a6a14dc49e47f381e6106c24b84ce894f5124152810a87d309b451543cb862e3d12102c8372e9e26ea056c0ad2316120c8c140ad890e12148c0405d8c1e1b0c056805d0a92148a02ec05d01ae528400983c70c065df2056c1b300ba02b45c68cf8815b01740d980df01d6329467680ad19e1017610280e301b203940d98013078e183c301856700ba0fa41e5854f0356150466a8ca519da33dc67e8cff0bc614542768451331a11e45f643cb81ca06cc1e543e987961af4361854f194a2e4428443cb99f215446be405d8d7a1b0c281820501c603640d98013094e1fcc1e583e900ba33542a481ff108233921f4c0130ace33ec65b8d330a92178c28a81ff1afe20642288bec8797004c1e3860f0c0611e42a485471a05017607180d90366017402f801311f232946768cf70bc614541db84e9331a0f2c1f448f98026154c2a481ff108236223f9c4a7040a036407281b30c12183c67c8cb50346127c3f9484188a22f7a3f9c0d726bd129e10280e50ace15a40d5962319c235dc6bd8d7909ce30a2102c205192e06cc64384a70aa23282253cc9d190a1af436185670ad2326c28184e72c4630a464f4205990a1af436183dd040a327428484ed1906041400983b707ba06cc64384a70322273c3f981a31901129e0d98c870c1e1b0c25385450a45129e2768013076e017402f80d7193629e42888199101a32043ea8b1b26bd08166428baf040a326406f821f1901081610f8c8101ba323464e85e3193e32041ee86bd0c12183c36185650ace121c28484a91822081460941b380be038406d88f9108256d464085e30a2a327c6458b91192e16640d984a719092ebe2768c9c894f004c5c88c97076e087c6418c9d032a13b4253884a836721040708c911082038447c80db1902145464595b50bc6327c5c88c970b32004c2b28567331632242b88c93036606f4547484191f203a45c68841015a354a4e7c05d00be273a5c8c49716bd2e36b418e9896bf159c2b496668bc710a42f149cf826a1e443fa83e491f3)) (q (ReplayFast.packedGroup 6 0x3d24293818322d2152c80e47e9803217cc4c9862509be1b5403880770fa211142678067002e0da4068803f0086011468690831d16379405d845111664b8c433983d12420e7483f448b80e201dc00c87d1088a133c033801706d203442f9801b008601d4256829b09163a2c05d88b920fe57a482e82f5053e419a245c01909160da4038804100ea0bd41698f228917137c00c836900e201d418b848b05ea0b4c856448b80e601d41b6429b8c3a137c38686d50536492a14ec03f008a3b442288d9a853712b430e8655086201c403b80190fa211142678067002e0da4068801b00ea21bc43387fd106e19d433785b9053a122c65983dd30fe607414d82151d290a76256861d06d2006c03a829d053e61fc1098d1c8fa3019c1b487d1103e23c23e8c7d105a61fa240fc4df0da21fa43e885f306d2006c03a82d306ba23cca60886d104e5f7c476821331d65eaa3f4c01912ad1f4626f80190be60da4039807100ea0bd43e888f313261fa41b1835121520e74b5c89268fd300642f987d113260da4479807100ea0bd433284df00e600fc00b8045019a22e463e836d132a24cc1ae861d216242ac6f68e9b089a065c3f447d18032255c26f8369298221cc3af87d131f623c23e8c4df19025ad226fc0190be60da402180451216237c483861b0c920b4c4848ca519021ba4b83950d2a56241446185b92fc90c561c897928033240400c806780ce25b200cc043008a0c5440f807500e60db444a8019062a231c4c5801b06d2085447887d113090c5603a807306da225400c85b909be2614640831489bf0da44788c9b266e262a18ac369003223c401f804300ea01dc2b688870bca2364318934510ce47e4426892304ae0a4434893a4803301d403b80190ada233400c835d008601143a993288033010c0228019103e00641ae86d50e1a1964020803f008601143a995212a9e41dc8878d4b1c1a3cdc4b9892f062a1b9c22691d308a24484436912b104e4c342a091d109be473a00cc35d00ea01dc3a9952100322336c4885e4803301cc00c801d00ee326c28d83fd224a050488c8948912b17cc1b48043008a23cc44a89890c56326c2c8898d0b724cda44ac07500e60db444a48c78dee0da400d807504264caa44ac7530be60da4479801b00ea084c3e893a51319221e1b4804304c60b2c0f099a520c1220e033836911ee16e42de97ab11d921561b4997b05a62302405c2132f551f4e394863b071d1ece1268e8e8daf1b5ca0947b186d2093412588c087970f2c87c4623840e2192056c0ad1da23b542408ece8be7019c90c896c88b3196c25e953286f33c846f881831fd9019e2f983790f621b8c3e9887923ba019c3d986231242116443a88d68f67019c3d8836900e201d41bc82f50be6231c021927f11ae61843d9890680cf1ec41b4807100ea0de417a85f3171a231c03380432e16202c5e6927f11a261843d989049017231c3d8970b0dc61f4c43c91dd0be62e341bc9817120a116443a88d08fa7612c46347b1918e4a642f98b8d130a0da4038807506f20bd4463804310fa1edc3d8892324fe2364b7189090f670e24b7a47b186f2231c2f9887923ba2134484845910ea2362311c6e306f2231c4908479120d17ce03383791326231c169862300ce26543d885f311b61b8c03383791326231c329970b30c2612c4c4890b10fa0a9441b87608be7019c4ca807300ea5e4c2f98927070e242c1b6835d21691ec6033837913263254038837906d201d417880671326010c0228637279616542c8890b0d9616e4b66476180860114ba685930c2e5c3a38bc44f2199188e1bc85d38e661d5a23cc2fd10150de6463847906f21b8cb53437986f2231c23c80670dde612c43c91dd132a2424b7a838910ea248a1bcc47904c60da4cd288c70596092432980670e1e010cc3085d30dd626545c6862d130a262c311876103c2159c32b87b31246418c832842f06f218522e9c8c708f26184033984b10fa1edcb718995171a261223cc8c700ce11e438b862d2dea1f4c2e997932b8e0b2412b87b08ba711e403388c70e2e5bd431683691262230c46c86cf0dc666942e947d388f2231cb7a87d31186236417e86e310151f4e23c97932dea1f4c13689088fa70b2446384792dea3204b56471791b62654bc986310592571cb7a8257121666b4493447980ce11e446d89950c62231c033803f00861b8c2f9892704ae0e1c148890b30960b242fbc35d25e517ce37195bb118d11e623c85f70eaa0e2c46385f305921c5c3d8c92311f61b8c1ae92f330951c5ec5a88c68be718b484885b90e2e240446382fd0be6202a38bc8c700ce248c5e688fb0dc61b3c1ae98070e0517de46c88c706d26694033893108f2230c36b862d0dc6174e1ae984b10f6209c38193790b72234c32b87b088f3231c329838d07125924462445986d201c403a838d05ea5e4a22bc043008a5f7216bc63d0c3600fc0218045051a5e7c164847908ea1494255966d3145019e1b488e705ae116403382d308ad116636586d311fa253a22bc2d700ce186c322803f008a4a6443e9893106e1494b9c867486ef0da4038803f008601d431e825705ea0a4216bc2d700ce191449585d327710b5e366895e85ab1d6c926406792ae0ddc312836900ce32944af88e70dc66562033c91906ee11141b4806705aa0b5c65588c085af) (q (ReplayFast.packedGroup 6 0x24de00b97289267005cb814931802e5bf2497c017262524ae00b9304924f005cb3b4923802e59d2490c01725e1098600b8260923f005c9044919802e3b7a488c017264d242e00b94e28fff005c3ff4909802e4a02483c01725ad0f0e00b83c2920b005c9834901802e4a4a47ec017250923ee00b928291ef005c93b48f3802e48b2478c017243d00ce00b8032810b005c042471791e21c5c86d844d219d1c5e228871691e337e46fa844b1be50966149825904ae0602132ce1d04ca41f2477c659301522568f0889510b123b631086cf0e2923ae43288e9a4f249d2473c29903224a1cc5948e5802e109c970483d890a0664258883d2c1d238e31297f891c31b1c98b46db80761b6a356c6190d59237e36793a88f831ba43e043738c620dca46dc2a51665230630c88c089bf026426f41fd895a07f246cc60b2a01235e366991690ab1b3c42a411b8292046a1b1c0f306c5135626a98a091a714bcba948d181b25442466c2a527a1231e15293ba86730a9419c433f854a0cfa19dc2a506751b7e15286de918b068caab48c3854a23a23dcc6cf0f71230632192cc91731c34a1248b3854a542244cc60530d50dd63768374912b1b44a8d48878d9e5412442d0212189220e371947690ab1b8cb73481f8d9e5bfa405c61d2fad1fd6af9930b06ed046e082811a8fd309f4b4447d18332052408284ed07ca32fa3dad02722fa065c76647b18716397a3bec6ed30991dae37d97f48ec3376c820844d205d1cde29392e28daf0e2472f45f380aa013c8218e85090640e22ddd363086e5b3c9ce92ed08361074918847b0aae18f4b284571896e4c7c250969729a5137e00b825f2ce9129e08795412709122e1438275056912261c9839706fa0cf6152833c88af176439b4449802e584a1f2c77d0fea02fc00683e4876b15c45be4377832e070a1b4c03701b21d621b1c497019d0d1e22283b507a50c660a78768862b5a6c0578283011d0be603e807b0bcd0bc636686d517050b5e206841523090a7601c80371b450a6e0b484a684d3209c3e686e906aa47841a385b92f1d07f62188647091102b6049843e80ef03f41624075853e427a039c61f04920b34134407185f60d5436b40679e8e060c70e4045a04e010e1d59108808306bc9bf403fad9e528201ad0e52eae392200dc63b051a0a4c0e881fc80334d0c96e91d2802f0da401a801911d6005c4784019806a0da447880190da60da401a80750036084c02088e11106639c42d96ae802f00640208369006a238400b8043008a53649e586170c5600fc3d880712bcd00d60398041008a005c03388c52796247c00c934510e61d7c43688270f9a219c49186d30ac2221438680352e420be437483570f820d1cb57940d0ed60eb40a78221082e138c168876880e7006400b804500e64f2cb9082f926921f744399345129d01ce02080170be63222033c067059600640208073123e665c1ab892280e7019c12482cb0032189c03895e7268a2612038c01710ce21cc8fc875f25b60eb417c834f30b1019e0338043008a005c15285930b72536431588fd04920b2c00c862700821c3449089110c921d8493d88470d4a1d6c3da8e0508924a6a033c01900ce51ec0218045002e536431593e50031019e0218045002e0a942c985b905960064324876124f6211c35493988083323c00b403f86d265ec42a88d6803317cc4b340178be60da400d80750032019c00b803f0b7201044c9893308ae26242dd880b1319010600b892b007e16e400c845700e6010446b88d10b8e2362020c03f0b72115c1b48019008223bc47585c711e1010601f85b908ae137c02096c9129d0106039803f0b72115c1b4807100ea006417a84df0be6010c4c1997b072e591201fc01912ae00fc26f85f30082259a039c36900e201d400c82f50be60ddc18a4041b226530201fc3690032005c3e884df0be623cc47788e511c61b54323927b11820ddc1c882d6803b0b4c86440178fa224dc033801706d2006402088ef095a191c2f988f30c4a137c00d8075003a21bc41b866f0b72202a00ec625297d005e1b48019008223bc25686470be623cc31284df0daa01c403b87d1088a133c00b80d1007e006c00e804500ea08541fd88ed015a01cc14e84871c76428c228829a853b0da400c804111de12b432385f311e6189426f86d500e201dc3e88445099e005c068829d1d2a0a6e38e85992a8901ce2f9836911e600fc718845132f223c2020c29b09be00642f98369008212b44c991e310e61d7c623835d32f60eb2020c07100320da403a807305e201dc3e88445099e005c06884df007e010416687e904ca0d8c6cd40418c520924038801906d201d403982f10caa10c403b87d1088a133c26f85f30082010c6988f2320ce34b418c83672ede211c43786752496264a14dc073003217cc46b829b11b50d8e1b48041007e006c0218db31bca37d418b829f1bd501ce245801900e617cc4c9862500ce137c01f80452d8e24841b180bb090a22cc1ce8e25089a45821b1c01700e20da43e880d1003201d41b182f506f65e4a1b1c03f008a3b142268d9680e7006424584df00e201dc3e88445099e005c1b480d100e6010403a87e9103e395c18b83631d61207e2458019017622cc00c85f31326189403880770fa21114267806709be010401f96c712420e7444c8e1f22da) (ReplayFast.packedGroup 6 0x40be33585670bbe57426fac0e71be936966fa80eb01c6376201dc039007600dc6d24fb187021b227a8c4a1083a3e3a633cc671d36039c7a8866d22d63d248b496171f613d468bd8f5122ee585c7db4e9ba04a19b480e4c679d364312549cdeb2ed52a3e8178a930b822a3a16bc40705ad17262e485d10b86319a831d0ff1f620d1484e502f8b8e64b277acef51cfd3796076808b1bca523a730c0491cc13fc633697c31fb93f667ec90f094630b4c5184f8f8cca1294250843b07f93e1e0248f869ef7121c8884ea381ce3a8a777d3030cce4dd2745cff11e0d35e67458ea28d3335e434c4ed987563cb2731c1511db137ae7318eef032e3e3a6bccd79206e3dec7838deb20893f5e113822d1fad35e63368d789d1703ac7454f13a05e3c4a6bccd79080e40ea82ec56b0d9140be206841521a14086114823120d13fc677f866d1e193f767f4866d20113f661d590b89f9f5f0c85f43bf877e0fe21b4c3690eee52427c3c04d00963e1a730c04b008e39827e1c053046a02127c6c4ab2466105420395f720753df60238e6e9e733fec75481931f213b3e7678e639dde398a797c60704b6094c9fe4c119a66304234cceff1fba3fe411286989dab03a476a4f2382a605440a48f749a2f013c68b4f13a1be10448664efba45659fc1d04ec59d8a46dc20591989d8b105420391a69beb3b1407080e91be93b166e780e51fe103667628e7501b2373a6c8cefb1e26039406f8d909e27376406c8e7e9df7038407480db1b353bde0f4833c8d333fc47fc8f73082a1a6277acf7b0332410a777c193032a3a9276fcedb03263f1276cc15702963bba76ac0db1db53a8ea38946d1d453b4611d8241067934d62738d349d9f064c7c64ec581c2036c6c94e9b9be2431c7908fed1f1a430c07296168947186c36684a292a70c1c184892712a60f1274cc2d3155d2a9e16c82d3154d3a561528cdb243a179a72bcf071dea064c72b4e8f8afa17a26ccc1511b313a2e06e8e7e9cd7179c95180849c87101c8ce4e3180aa10640424e2b9ec246bc8d996171f85381637d92109c07011c7354df381ba038c6c84deb88161a626f2d5bf01a1378e0b096069bb73f4c0c98eea9b97065c0c98fce9b77065c0c98efa9b47064c6e54d9982aa05247be4d8f8296056477b4d899b7636cc2a68db49aff06bc94f4d799e1a1a647c14d71909650f4a584d6d8c06183c23a40b184fa02c26b5cd6b1ada08bc11090929adb35ac8448225216535ae1118231045a422a1f4c3e913c1238611897fe89df1bb4277430d861a23821adc35b0692053c3824baf8d9a0d745d795e68fa3121c3e84d699b86120c6c74d67881234da6b2cd991b3e567c6ce4d63880e12043e84d6188a206244f34d5f8d0e18ec17b4d37890e34da6aecd5d1abe39242258e2e9abf113422791949abb463c71f84512361356e774848509023b62132c265218135461368a289a9f09b46234d4d875643c26a5c1c1145923fe1ab88fe9a8f177c20f92452ab53516967852b2cc1350e16c8aa8889305ac07e84489a83094c69fc5650c6e1852192c2a5064934e6309860d31c5005e02780169a6f03643e84d35882e08c437f92368003112c20680e50962201440187ed0ede0004afd4d3382aa05640ad8f009a6300e4ad9446b88d6528207fc0ff0d2610a42674d2f820a5622696c519123d1df617e86d50ef934ae15293c49a53544c33688e89a4b2ae41668b069a47420488183171e99075e0eb82169a3b40ac2288dd89a3739fc7f1829f1fe1346601681289a2f03c4042423980a608e40424d118c8a194c5564d0f8c92191c3218b2a9a1b12fc25d80849a171814300804f00aa12a2679ccf32019341e70c8f430306405a2b7c6070c0215ba67ec7f103b52c4e1038b1296c70bec5b14cf9856e4d6c30a4cf78cb6044a67ad07921da0c5c79c4cf3b2ba3ce2675c30703f533a6269945e99cf0d5ca544ce588821ac2671d65f2d851b9e3aa86a089c31b9c41888272836166c270870090431b3c41088270aea1c0c0ee834f0671111e322824b05b20dc4655948b108a111a670c6ef05fe5c14b5288672535336691c8cd92421337e7e2844d1b9933766dd844d1ec5336e11f8245067933662eb987a999751e492f4cc7a8ea30e2660c2552cb109de07c8277011e58d265fc83525a52c8e16c82cb164532d624280c299670e749eb4caf887a479cb4194de995b08ec19c4cab8496191416c98632e4932961f78570910f07744434c9b849a1924169861b05421f6443793490d52493264bc2332fdd32568f7960e8b4f169c9084c8f8c364a6c43391f9268518a631487b70ff602849004c89806e00f47168e030dfe38aa640c03700760b641334bcd9b9a390c2748e36971b02340c04b338a4e1c624cac421099d218ec6685568e33497c43c91dd0eb61c643548862932712b447145778c4215dc9db498d83da49824c5d25312a1115601b803d086218742568454931307140e3808491d323a442844ef8a6a04cc2778734807f01e401f4577a64215da4c2c63d086e14a4a2889488aef00ec01e86d30aed0026004800301be4f8c05f4017802e4bd24c1c0172bad05ce00b81728d63005c3584973802e58ca4b4c01712d125b600b98a492cf005cc3843cf802e0f3a4afc01723f9255e00b96f892a7005cba0494f802e4aa24a4c0172f71)))) (q (q (ReplayFast.packedGroup 6 0x52ec0554289a112030413882f52116150c1df8743077a1d442a6997307961b7c14443bd8c7a09ccbd14289ab820a24a5d80ab077a4d8a1e5c2f504e20efc3a199270fd50efe17a8271211665cc060908926061d442a885430cd6142c1df96a124a20cdc33392ad0e9a1ad43f5959320760f2a1dfd3030aa215342a195c10b161ad439f87eb2b260efa2c5c0a90e9a182cb3e80ab0e12162c0f694b3079d0f2e1e58619141a1a6423847eb8222117ca4a477984aa2522384d75101551ac6493833a851310dc1444699975e63a45b34471adc22e0a1dfd1330b563fc47fc42f5a126528413842959bea34fa138c0c10cd6142c2a1854d0aa21d44138863d2f0611eca7082950846160c28d83bf02d23a0c5018a0b141a281c4fb86cd271509c6aef866b0182424c84582710ea215442a685430a163a0c34c8a0b141a279c35884711ee20bd4b0c89730e2e05bc7e7899c88e31b34501850b08e227da358c74d0d824ef4c7489d68d33422c335850b0b72587ca0f8a0b141a186c5d793f9139511c69c58a07303a5bdcb0542f589426434ad7901484e3199c17a8f02818319ac06085670c06183cb5e909104e2150c2a6847104eb424ca5042718182159c2b4990b002615942a1854d0aa265ccac98d8b1a02327c6c38d7b123235cc2408000818319ac84995df04e209e414594a104ea4c0c7909091018109d63a192248183422498190932bbe09c4a508445050a09fc84585510a9a150c34c94f32f523bbc839821904ea030435a94e51e1909d698182751a361ac2060cf871ad6053474580c11af200e47c68767204a201433684b11fee12047f746998aa2577c981909304e2528413c828504fe42fcbb097e52b2616ac8124271a11665cc84985510a9a150c33582710c7a5384384978308f6108c28d890b02c61a6483d877921221bdc98182af11b11de62a1854d0aa2424ccb9908b04e211ec21194e10c7a242c28d81630d3209ec384843507ae534c3a88951215a539234cc47b0e1210d41eb863d2f064e74b9a94e10cd60a442c1858b03da0efc47d94b30e823edc10c984301a235ac71186990d6239941d58ece8d63268c2d54271a1161d442a1866b04e210ac848941f260642749e58ab28b23012470142759cca0eac6f54271b2e6424c3a885510a9a150c335850b04ea09ec140827120f6199c30a8f2121121fac6fa85910ef2110421e85211cc641cc9af95931b2236e468b87410d622aca6dcc8df1e1636e45358e2b090246823bccdf5212615442a68543087a398c9af95932f421de26fac4232e951fae3a890aa84eb1d442a18df504ea148c84487ea9dcf06547734f0dab2640923f5c6c70d7e0cf455983910e9a095c78642759bea43349ee90a3212615442a685430a160a1c13a86670e86197c332938520e6388cc87858d2b26237c68b87ea9beb43349ee90a32116424c3a885430a161814309903721621b7c867843d0a42398c9af8df52b261d0468b88df1b7245da867c7510dbe184c302908b0aa210f42908e631bea564c3a09024a19b150ccb98751211242aa845c083211542fe33387430cca610a855c17b129242ac1c890b9860e0cf2858c60b0c0a25442c690ad95661ad43a650ab82f625240f58390a147150c211909da74e5d2c291509380fa01e428d50918856179c845c07f0a353dc67b8907aa11305bcb9f94caa0f75314a16851a877b108c1de963c9a37346c8444ff5811e41ea7b8c2af05665eac7a84f4585024d026fac3251be920fe41f8cb8801f1e0400741e39c36060c7a2400f8f4e047c007810503c63dc277ccf1f07563caa6e4cdc903063be26eccdd90312410203ac0751d9136ce6d981871eb93f667ec90109c67060c0c28e329b9f3fd46e78efe815702a405596469f9f19b47e74d1b9db2061468d50899db206148b450838c06184414a49cda076237a1e5c3cb13993f3e7e790f8a103180c30882929a9b406470d818722ad268e4d285c1135126766a6901091bf26944d189a1133a237c4d4505183722a3a81dd01922ae06147a250158c0a4f823f5d0551bbe411482887eb20753c0e300987c9d073a0c80a8185030e36aa741cdd31d063c0a83fc39d03692fce2e385c117e541ee21b80ae9cc74e541df414d9cc6053283cc66d20c541ce20e83fe84eb09d49e74fb7a606199cc4745ab9f6e43221dfd7ab303a0efc2d5470b875643fa384c63d08ed1a8e38486a30e1536e60c281871b713c3630082908ef340cc8288ddf20aa3a1c7869045089606243bc506fac0e06d26e7c1891b9d41b686383ab204541a6121971a9d330b6474c50678c8a664a832c6670585417633382c0957b0b641ab8abc85130a24b1d50378c0a5fca7f1d3030bcd39fe208840b2301346e862866d1f6d03067498e8b208a346c80090371cfe3e0c6bc8fe30072054c205859901813a9e75390e69e43058cb034ed99db23c827c1d0431cfe121c81b43cb879641ea763c1971d8d3c8e30d861f304931c630d9545298131a6638976518d13a4e026804b008e3a4a780c23b2e3a0bba716c44b089e38b23f5cf83089e1faa6d7c039007a00dc6d74df5ac4252b482e46998d3236966fa8da49c070134701414d9e463bb40a68f009f6f0eac8834d179b963b9c0ca8fb685c3087410c8d6a812f03c468b82e1019a034c015809707fa64323f5c4ed0fd5) (ReplayFast.packedGroup 6 0x2a433594d5211241ec05484230eba025c13a85d10152108c06898ab0e970e4c1c8828506791746363936281a353541ce80d120fd16562ca8f6a8b873d1c0c2901a8b2b470482990e51dca3f348df91a31c06039c3e844c783da1652211c545015205b413a854f0a36108cbaa85d08873037c0758ea884eb09d404b414b81f2156a068d60126d5025e79080970a5210e40a580d10cd602a49d280972122142c845909320f6156c17b92c125d60aac31e98db0566599435a845b2fc2156c25b93a511b255cc2bf88de8873025c29480a9012e19ac9d2909101a2052c53a855b098e12dcc5e8439250e4d6c06792c125d60adcb32802b0c72170c3ae4439933e2a4c73283ab0221052e04b816d0a9e1514c6f847a81a302a4a6a866b20f6052c3a580a90cd64e9404b90910a5253542ad84b7098e0344c21802b08720e74c5e875d0b8618e49c684c08b870e4c1c8863d12a213020a5c74b015253540c8866b274a025c84897a920e629d42e185412116532c0a545c38e9602a42ad84ab0cd64e9404b909114ea5ea4839859101b253540c8850b21165a64c5e8219028e35ac7f38c9f2c52170c8758d39875644ba64fc039006e362253acdcf0a8223666f098328e97153c05480970a8a534c2e8c1a50e95170e2e885c3144115fe2bf97a082233e1482b81991d11025e69c93dd0cd602a49d28d3914ea0444b008ee71ea20acc17794c5285a025a14ac4272f21044690c866b01524e948488a752116424c17b907b0cce4bac15592c11a72636c35a811111b21b0448c8c9f1cc62a3c8af4111852a044248cc91925d6475a67cccf910bd29d653a8d6101523b9e2a08ed49dbf0dec3ae4d618cd629d42139093099d29d60548d3914ea35849d290931db6642c015802f019a4b040c04edb8cca54ca6b0cd3914ea34de849935e94eb34e49ee80a9274a19ac84880a911b234e46e78d87133d279653a8a73323229ba485c0e301ca438246cc5450a9e05b469c80a9274a19ac0e496ef01de0be448588fb11b2062405493a51ea241cc69c89e527ba34da4f2cd5b089e279269ccd6101525354845866b20f6532c69c875c9ac302a433590931ac2109c2a084cf1dab21ac35f91e49ac302a49d294d50cd6424483d8d390322242c47d8da505ea373c0a881c30f3e48640bd839107260c4413194aa9a7319ac05494d520f64e948489093211665cc0b6854f0a8a4f4c042890b11f6236421181891ac2465cab9938d1daa639469c8d5d21a60a4c59189b09dab42ac767c17b0725019e033901a9d8b1d24b95874a9d7f3afc0b7833a9d7f0cec9c0833e9d4715047a84dcf9b9e0bd2745c17b07211f4e3e983909a6f3b147e28e3f1ec646648da8d371db539368cb844d1c9939c689e844d1c35399e034894e9b9b37340c18efc93e7186c30e89f29c5740a47154d178c3659b492640d99a2e0362731ce671d7d36f67858dbd1cee06546e44dbd9b7a065c0ca81851c9d36f66de81891ca1395e2938a62829708640a54e2b9fee3fbc73a8eff0fa23dca701c4110816461a6f9d33128a9366e72b8ef50306366a6ebd5810109112e227844b1bad37aeca2901a9bb70d943ae4dc5895a46ba6cdcdc50326366a0a5c2f5121635ac01b814a9b9f242c0c188fa9b0f0bd46ed8f390cda361a6c9c0e501d6037c6c94dcb830637f26dcc30b0065361e76f90468fd71fac80e4d79a08e38fc0c18f6282971644762814b1daa58a26b9c47b0c724e3423b843507ad346e0ea8212811f023c9094a438c8619245214d1781ce37ca675c63d0525327e1c9839104f6532c19e414b8296055c7d04c679fa63e443368fc4975f19b48bf49a39d4635e213ec27d2fc92676111909892330acc8eb490b9bfa39343368e3e91f73ca47b7866d1ec523668d890e50cda4702385c44b13cd1c2613f975680eb01d486242f5a0b23fea054d5df0a9a150c38482f501521c2c2c5c0930302045c8f240a98152424c335870921160bdc3a8908911b24e141cd858b2559236638582f48fd7387c0c18f488e13150c2a6870905ea06c4385c66502251c2697482f48d3342ec7f581871bdd0bd6aef8f2105e915fe6e58ee71ce10bd605490930cd6422c17b85510a9a150cb27857f05ea4d7c0d88c668b170e4c244825d1f6d15fe05490932c9e19ac84582f70ea215442a685430856587c84885e9260602ac74187090c6a52d217ac5432dee582cc0e857f0152424cb27866b21160bdc2a8854d0a86162c39f874121124dd410c8699152641e417a458b8afe02a4849964f0cd6422c17b99730ea215442a685430e16534c23d874d084602ac0428e8302de162c4cf470b8afe02a4849964f0cd6422c17b85510a9a150c84486990ea21c2c0558e830e111c2e5498eef05ea086483c4699933e1a64138457f8152424cb27866b21160bdc3a885510a9a150c0da80ab21123a0c2bf87099fb227dc25689e68d330b6451b458b9fb2399c7f8976a8aff11ec21194b52dee4f1a1e5d01d0e16430a1dfc239057204020ebd21103ae0cf2138cdcf04e2061c0c28da683c7078c80c43bda17a3fac0ca8f8a85eb345c81242899d9e3fb2138cdf903063c92060c33b19d60cda055c37b072502a6aef854d0a86422ccb982f504e202a4060866b051210ac848941f2daa1bdc32f83bd015652cc1e7843704aa34fa055c57f0b02)) (q (ReplayFast.packedGroup 6 0x33fea1b985f3011333e70e8ff122b1327667f8ccf0306327282cc39107260c1c0f5833ca0a7414c80b4e3b9c763d7c0c190428b87170c8ac4369808e0da2738ce712295395e7dc9109068a4282115ce57045641d411390b2975f2ebc8654ff58c0a182c7fa5053a1ee0eac85e50519b1e36647845047aa0e29fa137c41f04de08e2115c22f045535b600983c71ad940ee53f8a8114b25e6c51b4dab807200dc6d548f3810601fc47946878d8a66bc19f45dd8d0e41a22edc5dd0bb60212812c4212e9523ce47995f4a0431814305869aa03b18b43974ecb893e5a4c2504155829e0554779402b86c600acb174e7d809a011c73e4e5d9b7639726d1cddd1b46367a0c9cecb1f6a064c8115019a2aa405c0c38e18a003139c7fbc1052a6d131e31b84c69fe3061c80d4fef87b60f6404195e0811f03e4047969a9fd719a46a04fe781f252827f1c07d303d3f7636f94b29a3708441604bff846e346a5d0cba104da2ffa517c9e1145e28aa7ebc6cd280d3dbe12d8f6e9fab181c1604fd38dc653ec3814fcf813a32aa7e2c9b313965b945044fbfb0962c3a3bcc43d0ef23efa264d7091cc5130e26484c301093e1e33e8f869f7f18c494b4953854a134c4a94f9b84da312a7bfd5ed30b535466a88c46979f311c0e08bce9c973db4725818320ad3bde1838ef69b9337247bf4d519aa22772517c26d145d20d641a984a9f1b08bc113822120bd327e64f8d969f173c6c14f8e549ac34f046b04f89884e64d2575c6e305fa2bac8e84f878d1218522cccfbf1fa616647c44f73a34a470c2cc90a4910b22148814f718cb612a2215c2bd0cba08441059374884f10ac213869e9edf082c1604b01960221d45e84f6b8da22e127b1c04f00aa1282173c2eb072d0b9617282e701093d5e1c982eb85d20bac0424f55873a60e27a8c37b03693ce66708ba49e4b18946544f0d86a232fa783d1df286d3bfe014989a9b9b37347c24ed99db23cda77ed359055910d621a847697230fc401945b18b622e4221ac4352f913b8624284811cf939de73b8e331f96064c7704ee98c3659b4a834e9f9f723a7c8be4ee780fe3f8a4a9c9532801280650089fd04da2752021c04321953b660c18e0c9b97372c794422b845608c46b5834120c138be71781831ea938de7ad81831c6d3ace98e84a09d470b4c3d94275ab92523c15c928c822309d40884e9f83323b3213ac27531f13a26366953e86ef036c1bb4e7f8d9a49b23fac0e90fe9239e23e88e683b34f6c0ec4d5f846a49f2608c1511821090e1218d5e996b037c65a44478c3a111a2ddc5290b7539ce0a494ec9cdf105473f4e57845a40826c7c1511b1d129e0d684a693071afc14d44d5809e260a21dc43b09a90a8632482a092130e04484431980920c62724c6d927b116d60a785b4854f1bec1534e398c8665e24b6c6fb12d9259e15289669c6706540cb8e6e975f2ebc8b64e03850a076a6f4c085124e336a6ebcdd7218d37663758cca9baf3a7c7f64db3871a57b26d8c23f03b536269d396190a1129d67b68a752259361e0f7833c992b39247b58ee51f9a32544254045808a432a6b0c4a10ee64cf26adc4f9036934760c28ed888173e6c7598f3122524454893840b0fa1327e14f8de897e735acab0902094eb0c5c84348239cae2a0a2bac8230ae927967eb8fd504523fa2219ce3308651d86836910481532fcc054444b88961d824e6d60532da57b248cce390cda391a46fd7bf089e11448854595a0aa3fdc33690428897112c68e449582a20472237cfdd2001118616982d915550c3e0808dd683b31e1c10d83070671074e0e9830f03b20a3a21fc3810749052e11d814a811f11a404744339b62061c7ab4315862a376478343159b66060c0c28e38855749a433a427d8c32187c571414b81820802068c0f3270902a6ae78bf68123577c04840978856556c2ef40919e42025c054866b02960344048846f08c20aac83d4091812e052c33580a901ee02d4057828304e60244b32907a81a3237c0548315086619ac05493a5062a424424a80970296237c0688919193e11942bf80f7274a593c13e957320a2044218ac097029603dc46f80a9087e21ac33286bd062910fe054843e892b237c05484950866025c0a580f70152125443586bd0cca237c18ac3150ab5125604b814b11be034405493a50a1619ac24a90910ab61194a3180f72c9e09f454789cc85574bac1559664892b02a40a588df087f19ac14a855a84eb065c0ca8e728297237c068809704ea052c2a080a9087e523cb4b80ed2b9221acb0082b70d7a53aca50443f81524e9433590911b0d052e64f843f096e10fc054886b0d7a199464f8427012e237c0a580d1274a53cc6ad443f993e109c054809711be052c13a80d10cd6523c267845d0f6a37ac1bd8a74886712dc2ad427581a2025c05493a5086609d443586bd29e63a8a13ac09708661504068948f01524e9483985250a1609d4297842313c910ce46f809701524e940a58c9f084e10cc8398495092e10fcbd480ae886702a404b88df029603449d28c9f084e165443586650d7a53cc2198d5b887e02ba2cacc9f084e02a404b88df029603449d2866b291e133c848846508ba29d42ca8d5b06f64b943a44d5b8b86267a64fc8df0152156a53ac08d2cb6060246fc09701ea05b406881c88847356cc9f8ee881a3) (q (ReplayFast.packedGroup 6 0x128e39b8b9688a71b8c3768bc287bf1b345dc434b8c861704bf6859b04060f7463741bf87be06fc3a994d5274a0d2c5dd8453168a317c83c8c5688a7310c59d907932ce30921a5c753254e64dc35f93a529aa19641a5845316222ed45d38bc30caa081c1ab86cd30a22b1c31884a317326384aa782c9241e16e43de90a5090e519a251c6cd06ae614456382070dc21ad429391d3301a21bc4368bbf10664f0c2ce97ad16d1114e22993630bda1b3425190791661128e5f684a3167d17b65a18c5517de19542b185ec88a72ca460b907918250d2e3a999370d7e1ad49d294d50cb24d8c2ff8bb50d562ee437886250a4e474c43787fb10660d2c42888650b722c4c315987b0d2e0f1c22946f18d9a0f8c585835730a242c4a338ac116c616e42de895117351aae5868bab172a193c694852723a62b0cc06886f10da18c45d4883327862d949a345ff895e1d4ca6a93a5326e1afc9b186f10bfe158c32686ab167217b612684a311721aa42f646abb2ce2c922ffc70d16a62fec12686552686189429384310fba1aac2ff46f1a6c6302c38686cd1226245c39b886d05fe0d5c3784917a0f22c72489cb2b00322f6a0dfc1bf07bd243e1368c16911b194c38c41bf837e2eec0df8c51037e13861368c4c877709b45ae41bf877613845de877d053219ac0df8ba717322f0c37784438ca22cba0dfc88d0c4a149c22186ed1756245c36683572bce21b494896fb1fae51cc3e69777075e5abc38280e7045e06fc84e488d8dda2e7c5ca8913121e1b341ab86510a623f4c4468cbf2aa66104073822f037e14343e144e1877613845de8b09176113861dd8bbd172e149c5d886ed09c12cbe3128e8896131bb4317978d26c610dc29485bb098a1ae436184d908ee4dac5878ba5123639e4298894f08464d3456281a5130a155c33c95c303da5902270d42b10ce472c93a984b16190eee1dd84e10efa30cc4c5d0df21a10eee4c884e107761df632e862f26c610dc29484c52de21b0cb6b847704b6399c9d943bb8dda262c3288b330a6219443768be70efa1b34c9e984116e22f841dd8ace9317437c5eb497f84da302a4bed33324aa50ca270c4e112fa2d1c1368b4292fb30cc9a187dd110230bc371984a92973c945ef4947859262a22f6c7d92691138627085ed161214c48ed45ed965e09b459644e189c2264432a964889c362d45b744a38a4e41a21efc4a307be2eec6188c4909c20e7c9818c43189a30342fd965d105d138659d82ff2f5e0d5c62643df894613845d88c2d0c3617b41cf9303185e1b34af3886d104e251c32383de928f42cc60945ed8bda343c4be8c2f07bf251c615894b07bd25f66878c171652426460945ed8cbe1bdc64d8b3089c3128c2708bb70c3617b41cf9303176a25f48618bb892fb186c5d586cd19cd17b65dc8b0f0d9a0d5c2cfc2d3267e4932270c4a309c2311c257c6cd05fe12ba270c2ff0b3e17b4adf86bf09c24d8c84482ff0c364f7c9cd87d90fba1b4c41988732536149cbdb8bdd17f62b4c5b9898b17ed17b617f84e10bda2ce4cb38c408bdb343c5938c072132302a2cfc65f0dee56fc17f8c9b1672138636684af8bda63a2251cc8b09c2167c62e8c6312fa25fc60d8c5920ce31841efc61b0d9a1704372924d094621bc4368833106e209cbf6859b0cde5f7c380822107be12bc0ad87688b3f138487384e119162ec46a790670b3e3014617861b0d9a1704926886723964b54437883710661bac2cd84813171167e1368c5489c3167c6288c8b0b3e312c5de8c4509c2307c43788330bf6313a60fd24d175b1b3462744e18c36419c3868c23184e1b342e0924b10da0bfc27048e9a28a45042738fa48b3f167c624859f191623a45d68bb521422f42474cc8b0b3e433c60f88e90b82313260fc26d18ed167e6458c1f176e2ed483d853124ea0f8c474887d0b3e16e42e087fd040607f45cf87570b763dca83dcbb50dda41ec5d54c1f9a9e419c30d8c1f0a6249d4b2588790eb6541c29296f7080231041f187572349307e30d86ed183e41ec6054c1f9d12307a5b2c5b916c9437e2938ce09917322c86f8c32a1cf2f141368c5ea1bf2ec486dc26d185d43461368bee991731ac6458757181a14c48be915d07220e4c86d8be921a2312286dc5292fee0694c5e9699285a4c52868d27510fa20dc30e84ad317216e44a89914a19f654c6124ca98cc608442db4c8b99162edc30d8645174a14c4b258bb89917353c376861b0c8a498ca9f88790d5255aa42bc61b24c632a443c875b10ad0c4e41386d10c32171c1898c8aa19b1b4c5d945ed8bda639c27187cb0f81431e16c8ee8a18717ecaa395e6a17f1d3c9d250bda7d61aa49c446f18de21f3441393e90692138c3824fbb89ce13947dd426985f609a21a1d7df06861382859c5c12d5d42c637a820725be2192856c3512d690c6e1ab86d1063500d616c8034a1570e24a9a4443b12e50aa220c4430882273c0194235846a5cba851d1531f5e139c8ae4d29b01265fc9f94847908e477443a45fd8bfa34a2850c5c111d1427628684e70601426616990918b82128a844c2ff0c361b549cd5087a81e219a83dc61b0d9a1914926953b10de21b441988270b82210c2728700a0f30d5c35750758eb66602834c6ab242d418612e98b09e0f19741719714909b3c1c426505f871665927f8d56d2415) (ReplayFast.packedGroup 6 0x20d66f68fe9030e42ba414cfe9030a3c723fcc44f10791f4e79681851ffd1ef63de8f31200a060c70347bd9ba206140c38da88efb52847f390930ab919d65918ad08cab0b2c57745f79bfe5ac47fe45a3ab223a0a268c37b1c45128e2e083572179123ec258e7910f230ec571448d981244b223fc20705f60d44b8844558c9e4fca229c4c50c5e11da189c3e30ffa20cc24787f910c90a7e38d943328562b4a128c17b037d090e32883e311d60a7c24741eda40604b403c9842837f06fc90c8313037e00540f68453048614ac21e91e52dee0e340bc938d256e1afc22a95e32e2e18046858949172e09446ae88d9097607140d189891bd212a44798ef6862706fc00a81ed08a61d541898bc7158e2f0447f8bc2862707b45de81bf002a07b4251847f0eaa14ac8f286c70d7e0c4a23fc1bf002a07b4251848d0dda1d54229971708fe2c545ce8ac9181233fa23fc52b02f2479426d96f70eaa0bbc246847f17722b1416c80a11bde1c8c48d8b0f0b1e5c2c5d9447f922a2e7c5608b2329fe11fc5cd44c181ca2022251c453071e128cbac86691efe14acbea95910aa63a0a251c6ed0945114e229872b0719114ec628bbd08a65d74251c755176e2c3c5dc8fbf16ce0b4c2fb41ed837e486400a81ed037d090ec6b838f24e507b60f6852b087a4794b7b86b90d7e1b0cc438c4b12b630b44a486ed2b762cdc065866931ea5f54c7798a7083612fc3de8211048657d2189d6f7087a19a4c7a98ef00aa0c4c4a4448d8a5652e4b7b8639096e234cbc19663253a0f446d9887688ff18cc2c744558d86594c4c18558888f424c2ab43e1ab2252840334251a1264dea0f6c1ed186619141288b7b2e32332a0f6c66b03da0f8415298d70e5614ac21e91e52dee4e3439486c70d7e136c0bc97170c02342c019844731de5c7cbca44478cd60bbc2238b5b17d661a457644478dda56ec22343e183da0e3629591e525721ae43e941ed83da0946335852b087a4794b7b94b90d8e1afc1288669319e63bc02a895f06275dccbca425193220944c5a86392f063f3c5544251b16a111a0f6c2512eb207b2128c52b087a56440f68669252a50547bf8553071e3a0a0f6c1ed189e2e1cc0b8b3c83db191437698b519962c1a00ac1bf243200545de81ed002a06fc5d88ba50a62114c5db8bb90eaa14acc438175054a04ac5b38251161e0d748df8f6d030a20d20f6c015177a00540df83e117622e9493a887b10fa20dc41988290a62114c322870f0626598cc55866b1236253c0f6838f158a07bc30f82d91c910c4e21b852f2dee18e42608bb32cc6518c0bc936309a2209c29786192da62ed422a86cf0b8e0c4cc008b67071a586a22ad3630d7e16ec492894f19522c5c9b582d3302a3a9424190d483db4d8c36398ab2cc61c7c4a7856b0c7226140f68cc124c2168c94543e1837e00545d28bb124ea21f441b852b172e187425698b90b72246c5dc89490d5a63cc5d9898d1589093e9e1887a802b06fc90c81bf13220054152852b310e353c00a852b2972191412783e10496187c16c8cab108e5454a4686750762027423f84ab036e36dcaef855687c314aca5c88570a5652e4127965f24e90c0e1368ad2849f243c376926310f2477443a826d15bd005600a865504a2093c62542518a565bdc316865d0eaa1df480e92b70e524e341c786130d6a0b8c921971526ae10a47f3894907f20a4465481e70bc9093e4bf90db049e09b45c1424f85fa55b493a40159322195432283e1049e0e3cb318015130e21e48ee887509462ae2127c26d0c8a0054bfb824f1712376462a424f8a620bfc7f84015853206445f38c2f0c3a615c1278251095a10c432286ed0a6249d4246887d008e1fec22a801506063fc21f0cc0b0c8a128c42841fdaa2a19d404e842f31b9005693a887d106e1ff429886ed095a07f4958848d07c20b7400a80bc90af09b4578485184da2de23eec755189519564c898b503822ce2223c447130e21e48ee88751551111e5928447155d128e3718cca837f128c5dd81bf0fba17fc3ee81bf094619546268b3b2f6231223eec4a309c231423dec25b1a351de6714917903123d4a355d6230941166e6348c6c894706fc2cd84a30cab1d4c2f6d2a70362360a251c6550bfe17b45dc8bb707be128c439875f0d551bc69c48bb48d570d5cbed8b0e8bdb17b432ad7a90a5206c497445ed8bda17feadf94d50d7e64922f6c5ed17be149ca15886723f24d0c59845ed895e311cc9c8c8f1671166e2f68bbd0bda06fc2cd84bd2faa17fc6278beb00322cf22f6c1bf0b3612f432a97d507be114c25e8f630bfe17b45cb92e310ce472c7df4655837e166c25e97d5097a17fc32a894b166119567b186ed0bda223458f942b0e32219c2fc91f9238917fe25e8f630cb614a4b78894f04aa39122f6c5250a4e2c7c4888e790ef22b3a2cec6cd0e01166e2cd8bbd0b3626421a6c2ff27be4bfc1a6459b837e166c5db859d2eb2437c5f2459d985a1bb417f8ae48b3706fc2cd8bb10dda1674bac97d5095610f43348645308e43345cb8d410a4e431c562459da4c621f443c88370eb6493436a90cd16ce2c3cb358e790b722544562459b8b361674bac898a8b3b1bbc42b459b8c8a186c37688572eb254fcc7a8055087a1aa436a86d32a5a219c94d85250a4e4794b7b894916e22f8436397eb31dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b48de45958432086c03f8d18898f3ca47fd818521c90fb647d884b18cd0b9e7b490ca85534aec21d825512bd05ce32d96910d3904de18b90b4812b0d9403a813704a2025407d855103425664280805502e6471c0bd89111fea1d541c884c682e7152c04ac09500ea04dc34a825102e6168c3aa85571566145c28c973305cd05ce04a813704a203dcb5194a0812b01d409b868b0d221a5433f825109ba16543aa8543012a014490181ad155e36440bd851f12220e4430a8dab12b617dc0f182a90dfe1dac4c29804812b150c128850100ea1d542ca81370d1619fcac8817108e201541c882e7072e3d440b983ed05c602523b5c23113391d9697c903e8b2b04dc07b8529294104de03a8755026d074e79681891c0104de09b807504a2471c0bd81750722074c2d1959906ca131e10683ba83a70e4430786052d465c5c7fa95ab1fce22640e9807d00f64084a8185e508671b7ca0043bb9e5637fc0c490f486830eec5b041378a5604dcac88075068205ec0ba843307220d942a58471841a17da219c3910a3e5c5cad594a1290e1eb4b6b95a32f660e8c80683ab216d102e2268abe86db11c47994341ad9e094219ac97f21d90c3e6f38f1903063f7a16bd49d0a0108ae6c78aa88397256c37f85f6812f183c7fa407584a2134c09b96cf164a479c8e3817b0c0a564403a81cb07221c7c04b85530aa2068c0d085030a020d9437d91fb1a8e5cc4201822b041a211cac987a7188d08ae1b2820d108e1fe470580e5223d025e1288b2502f604dcac8807503960e4438f838f02ea471c307860b2dee479cb678f0b0456145c28c854d2f4a0c5404b8e23259609ec0d887bd27925a7c59588f3161212042194097964a564403a8097051706c4711409780ea0944592817b026e56440e5838f238e40dc1c896cf04561534b7b97a50a32145c38f860b0c26181404b828b1c45025e04b876b061d0a2e9b78341317e0e8a115c251164a564403a91c709a627940d78e228397471c3028e830aa20684c56875680eb09445929591238e183c30586130c0a05ecb678137290e5814ad597171fea252403d807901ee0db403a95d92a060d04c5f83a310ad01d609b8251164a5b3ca438fe70aae1d5c8e3860f1fea01e403d836d2b5625240e596f72f4a03dc06b807d2e2e098cb02959102ea182c0bd91e709ba0644142871f1e2a131c2f4822b165601d40d783a305325494145833505ae39bc78983ab223d0cd62c8814d04560cd4aca840b06ae20a2205c7650f521f0c1d5866d0b8e07948384335866a23cc1d58ea6866b102c0c28f34851716440a68f15205238ac14587590f8631e43bb859480eb094459291e72dee05ec8e3860b0c1e05d4b6794872c0a3f9c2ab8ff500fa04dc3ab871f00f656ac4a497a52e2e131c2f48b2b050a01e41b680f72b22356ca0b94f9066a01d43b08d1d162a1f4a595c4d309ea015c58c83350b612c9609b852b0ead27962ab85032fa214023d3cf9b18110a2e4d190291cfa27949618763103a1e9c0f28fdb161214e213cc27905161852591ce99188d27367b18b91094111ee23d9755139a31f258ec6b50d72140a106c35106ae2e0a0f3c1e7041a076a2dac0490b692c168818fb3068a427a03ad1691d92348c8ba8075090a2c1258cc4f526792c5658488f386a223ca589c35116e12c267708f8295533664828814f1dd9264637f980488232aa44c891a90822462256fcc8912b9000e01c8037000604d46d0426f84de16a417c49899fd239d47f98b09008e48da2cac595196a2b7a408c8110ece14440238988962320443b385110096011c74b4b0d961a40fc207902a961b104c206902c9553104c5544b0ba07e1bfc8224b099fe61bfc7fc4aaf982234cc557498393063dda572cc0f0fba12b45f54aaf955e400a56fce750cda3a1a563c48509023a82561ccfd05212abe0a981571e1126266ce89891d012aa620684152321264620784172319144e20984b125f6144a4c6c22f3009256e4ad901293171bbc988926e9313060c72c49858096011c74849839de2060c6df497f9f460d1484a4915999224524adcf3f0306385209bc2512a4204da4a7d0f51ffa252e0c28f2a826f094409b880d8cca57fca2d91e68a7f17042e38b48826f1d4409b825130322c1c29f865f30465b3c5c28b67170600645b8453f970a2e0c5c08b7f05e25da2238d0070306382209bc7511d1604da0f6c4130ed104de09b81af04a2620c1288137035e06b4901836512961ccc26e81910a86151c899913508e234cc209851121ee3aac40684850a7d04de4a582510df206440f6839d0e860e4409b81b11852321c2a6836506a2253c75580df21e1253e1b2835121ea3e4c79595551ff904de096812b289204da0f6c94b04a2606437c930303da06d4c218de500fa60fc2a18e228a27104c289494b834a094437c874d0c16152c8e34925963e2cdc2568b2688e30d74238491786ae311a48ac2570c763c0c80a8614922745442748faa921f0b4c77448f386ae2de2379cfed1cf63f847f2957c88ff1bcc327847e91d71b8c1ae82fd2a5a5332469c3512f2d22e64ac89550f8513862708bba87770eec58c488d89ca13b47d345758c3215d2432c04f00aa3dc242bd00d110a061477c4851ac9a45d23fcd11f2252382c75b87f91f3d211e7998e090312449a414c829215d) (ReplayFast.packedGroup 6 0x4e01385471ab2012c01380b90bc6151c2a08549331614544448d85298e178c009803d0ace0174ac381ab172601340ff8d0518aa5fec40c404b804e151c30180a30a8202e42f1804b265a59a45af854902062d242b38af51ae9040eb418026814714ac05c998b004e151c2f186090096553c3848603265a2d7c026854103f2132c2a48bbf0d7a1d14009803d0d8a24449b38ba107260e447ab8263332a490c188833d02c234141d3805d198a028c3b140b9804e151c2a499b30097151c05c4027802618242b286030ace009c2a181031ada012c09099b50d2e05c46c641218a8615146ac8125257d012e0818609004e150c2a28603009666d434b8121169256920b8cd7d1942565c226842c8243150ccda85450c12180c34b8b792b49012e0818609004e150c2a2860329b665f402541038206009c2a18d588207009c2a185450206049423392be8207150c30486c50c06040c384827f336a14bc34b8b89072d040e2a186090c06536c05cc0b92c39028e09080a31906022465140a38ede04840518c82817315942b3959302e1009e2958026809715942b385df2b49009e01396530096009c2a58911174235643628393072202e407d998b24420cf205cc6110c062e7c104404b804e14a4a434027804e531c2ae80270172040c30486030ad615a45a48bbf09aa043c0198087009612d40d9957708ea1a6a0d9cd011af6362c3fa8cb880972f0435e86090d8a098cae9833b00821d343ab866b0479009e2ae8027020602e402586c5043e66bc0d999af0d8a1adc1208d1e843f56e469341b386725642025c6c30d7a140c4c7805d1782004c01e86110aca180c2b3856b0ad2420484195cd065a334402582250eb21ddc084821f00661dcc043840103fe2d3c0d98d55132234ea013c55d0172040c5a48911004e12d427f8475b35e1a1c23a44ff96921824301869b173512d636285650ad64b2419f8474804f1af43049081004e2bfcb43874d28321d5a216c0a917e908f600983c71aa63244cd584b481733b5c05c8bbf02062f0430885650c06159c2b5805d047a040c49d8d26847b512cb448263047a330c66886da847b090436285650ad6512c35b8d1e82e315942b3932e8207040ca638170836735ec6c595f3197105c62ae86c30d7a140c4c781030e962f042b285670ad615a4084821f024a00cc3b98087080207fc0b895cd17262d3c11281b282e31844301959117420ccccd041038e96157429286bd0ace15a44888ba1020613543b9929f109e0fec04091ea82071af430481030726009c57f96870e9a0b8c3ab40278d861af428185670ad21dcc20095a903fe009c50141038d861af4281805d177e2f04009803d0c12184430185670ad20e4c1c8826305220c440f8832902e2024cac288f70096040c11e869b044a1d5c3b187330e9a1e041d08299085a100423e84ff2b8a004c01e805d0eb21eac64e81b90a7913fe5df8bc10aca40bc45c8cec885b180c304869b023e307211ec6090c1e15942b385692c46179424f807d26bd05c60b886c30d7a140c00983c70aca159c2b481010ee6021420095a903fe10b42ef8753047a13fc013c5690ace1dcc2008b571622009c5ce474b9dae24ec3628ba10e9524ee294945729411456120946e841318242b286030ace1a742ef82091b0a311a112c5150462089468945159a92088c690404d809a145449d41f983f2004a23ad08300260f1c307860308ea1594cd58d0913d627240f089b08db7342436d8d1489ff1af436184ff2c0e07fc4ec8ce114292e6eabb8d56931f263c5cd4889974e222467d404d809a011c6584bc1802610342078d76977f333465e446782d203dc13f8466975308fc19c4ba782b605646774ba18ad615a40bf8922973f0ca41484b9d837229b2588cd650306328a0d9cca7002600f40d98b110ed21dec6c08d772be632da5cdccfb029e3352025c04b0092335a5ccc10f17192e56010806b024d2e465ae8a7297133b449cb4b8580de01b4b6a4b799a06334c0c1946319412dce9fb833c84271e1c85c821296df19642024b698b4a177a5b2c6c1067929165188a4496c750f47394b61a8ae01125aeca5704da29da5adc07f0bcd0cc61988044926f1b7c49b496f86a20d5c529472792de0f12283c7270a0d2d26ad68cf0968f382c0c19008968740cc74390452bde377a1bccb4306f10a261448b438cda389a59fd17722de1bfc8814b338cf21a0cc1344058d3e537434e41f9880a103c6b74029805207e2598cba118050ed618b83b4965f195c2f248b7993e06247c54433afa610ca456c4150826390a2bbc8ad0aee22da595c567087a50ea592c6ff188d2c565348a6704da29524b9cc47153e09b452f47058dc6547c382495f99be212c66e48999bf63c9c0c18ff88ed73d3c0c190228d771dac8d5409586ca02521c6c415081a465a0e3ce2f2069025644c8095038e05ec1c792b883cf0dec1c741c79132025459292d9071a2c540e381c5012a226431d8251034214ac39492b72dee1aeccbb9933163a184c4af841d12e6079c1fd4b25834a2c5644c8095315614acac8855b1fce2362554d149090a3af24f2c85728c643ea4ced12b1e6e062470648999d1622624bfd1591c3a06247a34899812a083487d48579db2402a423cab300891fe60d291388f5b5a0c03347a99e7a384c0c190108ed7)) (q (ReplayFast.packedGroup 6 0x32145db409d802614744634075812a29fc00e8365122e0db423a85f6803b5814a50807928ae47ac48b8e64801f003c2ae81cb02f601d40df8967037e0a943ab8c290df206bc3a686010b1a564c7139593037e1d5cc0c8525013a650ca509457003a07fca83401d803a2cea0ffc8710f2a16ac0c641cb8026003c2ae875703fe13742698c290df25fa40e582a519ca231ca7a91eb2f162e640c0937d0102051c185809308b61d0c1d084a507f65eac157823d072609aa11ecd911b5e1044131823d037248f423789890cda2c2c81f8961300908f644c8d911b5e10440dc82db10221dc45a141cb801e15743ab81ff1852072cbf191eb00f250b4a50837883970d94557800f0aba1d5c0ff8c2909ba13fc1c88b9923d6078c0e585f700f208f20ffc00f0aba1d5c292828103fe0a9418c9303065a0efc1bc8e272b264f2c2c685930c02181c19043bfb2861352196c75726060a945408a7d077e17049e5858d0b263c8c19686010c0e14f2190d2111e010c66009800f0aba0a040ff82a50eae1d041d0851d253e3bfcbc594b300662e34049830b0afe366c3368a93055e5eacac993cb061f0e4c731430b80260a941df8a812796164c1c983210396078a0ffc39106ca4a7c18c830f03fe17da140c013001e15743ab8281060a1454981830b276a1474463873f06f25ed476882ef067a3cbc0eb8f008a7b48447808fb68a2b004c18282a50eae1d0428e86c88a0b2a0453e85c106590a06007855d0eae4a7c27f930306160f141408397255a398cb43826a85031d5c98183c50a3e14141408cf28a0b0d940dc820d08dd0a06009825706fa09ec1408f452fca60ec561873f126d0f161b2896f150229f42e08b471e690c2e981817f0a3e1474b0299432e2e528412b807d00f63e3c77783ff04320f1449183850616380a27fc0130a3e14743ab87430e820e04559839b0d921b7c92b971705de09aa26ad605173215fc5498e9b0cda3b1c8b5426b8f5209ac0f144b59a1e541c43788370cde5d3c49244a98ba6157223dc43d2ff908f63d4866d2ee22bfc6af823c86f30de43f5423d9b2208f2102c013040911d64678c0888cf06e4a1a8c3284d719b4bb841abad8621e43ad9046821714dc9a9400f8a4a16e400781ab021628245058a0d0d9a5c9c1ad41aba98e134c28185010df6107c13585e68217003c2169591054a042c9e581ab0cca10f4128990d094a107cc849591054a0c1428e94a7243a2d6a196ca7f14620cb414f8a82865b21bc41b86710c9228fa0d5c1ab064b05ec00a41ab80265644a63851d294e020403f80790bce4d7c37b9303118e02ac0d5410b8026177c41586f702150266a198a66801f1494007855d02f60264196875730320c92196c55d00ea0a944b387570df25fa4406985d1a8e18047e4409982f606fc5058a0313ae12bc506400f8026003c2ae84d3085a5fa4614826f083e0cb422d87430742043c8f58181311220ac04c80930c6e178482e445ba60657fcc5b432d8a3e47ac1968ee6885b1d5c2ae4403a7be2f4a1add8a30d9a282a187d6051732398a102c19329e608220d9c537182d033637186ed1511003e2dc85250aba1d5c00780cd0366282c4f38a09141a0cdc366861d31464ab4102886e83671d5c29283370026147428f82a5060a06ca066c7570a4a0c3c19b92ad02fe147428f832d26060e1417c8923019a0f1420f8f8f07fd0cb600987430e820e04483832d0d910cde50589d7190a2832192c9bb13ae28246478a0c861f1d5c1cb830f07210c7e1698a08801f15743ab80b306b6003c28e831f26060be4a508cf2863f004c94f978b054a1d5c3a187410d9252cc493988901260c7c19b857d1cc60efa18fc013054a51ac190958b279206ae731903a801f004c1ad82a50622157405987570726098c9e585df1fc620ac37b865f2606583411583a104a6147428f94a103560c9490e8f451b5e4d7c18f8da50582240c051859108060efc5498e65045a1d8c0dc800f1ca10efe5408a7b14fe19dc52c435b8026157405987570722147c94f83191cc6024ca79818119e6004c3a08efb29660cb62bc86de86330d944b790f721de43cc79590f11f26103480041ff8372403c58940b38eae02cc18281ff119a1474a358e9483ff004c18282a50eae147428f81b383fe3a5490e873f28d6177c0d9982681671d5c18c817f06ca147c23880b32942095c17c8fe30cbe34fa18cc757072e0c3e12b851f06f605fc98185df05f234fc31b80af0e7e199c0ff85812eb60a4213fcc8f137d06ae00994b32f16060404c80932d2206aa11ecdaf1c22256c187898504465fea112c9ab0e32266a10fc5370a6a27e2104c76b1c4907fe009851d281507e6322865113f506ce2be833c83572cac355405b94f64edc541400380b6000a0b8c4b708f50136227804c82431d443ee404b845a012a081c6cd1ed502e622d902481470abc1df405d8dd20d6a004c4e7063100160028008809b039441e404b869e2fca000c1890001009e5f085bf17c5004e30786c30a46009c2a280270026152c2828b8500aa014c02885670095009e0098b8500aa014c02886bd0d86159c9f880270a82151c025c1ff0f41009e3048013009e183c02a84a90d861af49f88b8500a215942b380270a8607fc4bc897512ee24f42de883e804f004c36186bd27e201ac037851b0ab9) (q (ReplayFast.packedGroup 6 0x586422c81910a4a531c1549591294e1404040807907b652849af9373057d00f603e83da805f04ac096802f00790a2614487ea88b710f4be042a9af16529c01ec08107a5003e007803d0ea6157201ec00f0a4a00f422d8a0f08ea283450782a90953123c0bd8280891f282c36692e310ce472c0c5817b14010aa6507865b1b0632bc154817b28fa0e4c8fb828088eb1494506813993ce282c31286e30d9a1c5409c98d1140d116e01e852506c3283c1b08a0c87bb0d5c382436186861bbc4f38a0314161894366871d10ce472c93a984b13ee5f544dd4343933e279c5018a0b0a6a01d209cc99f13ce27dcc3c925525c5031667089de807b00f4128855d001e02544b3817b18d60d0c06293cb002631ac1b083410a3e5b5a062cb31012a259cb8b839323ee61741d186e12faa1ebc43e887b10f220cc41391dd012a259c15280c5160207041ab8bcb26f20cb2062d87b0b721a4406285db027214041ee884327be2ed21a1c52508b64f2c1a1446fa86650ac5f342a980260aa222dc525053e027e43391cb013d0d8694c887d10f220cc8ee934317a22ed4b6e8bca8687338404f8bb510f216fc3ad94331791027e670992e80b718c41a1403d80b62a0c02d803d150a149404f943310ce472c1b0845a88cf1b8c92f865116b9116e0c58a6a888750cc1b6c86723964a3c0c58a6e86c363449478a7c813f299ca1588672396027c0c6ca7303171944937409f94ce50ac43391cb31a24a3c54b405b807a003c02d809f189a06e40c5818d0e7630320c5c6e3037210f432d98d1195e062c0c6d5b71101062e009928f30962ff45aa900f2dae02accad8af8813f016c007803d0a4a06e4586991d17ce06e426e866b2856219c438887323961e543af873b251e062c0c683af076200e404f822d02a6650449f92370ec9016e2928c5117d6313cc15942a807b149402d803d06c22a121a1d3b511de5b2a01ec00f00b60d0c221855d0a4a00f41b6831902150db6009851f2dae06e4254901720462ccc1d3403d985e06e458685350dda412481890430e7200f4440875f07620ebc11680eb02b60db2221cc0f186614cc0098c0f0a3e5b5c06a81b9254a2cf21a1c05b0a4a0d0c54280cd15020d7c5368a6508862a2a1dfc52506c32a0453c835f86be14c4535435f94d625f4541434380b6003c2ae85250a3e5c5c1a183930372081480b900f0a6a14dc5ec4343802619ac15f80b701aa4d9c9578da50d0606e410283430952042c29b835e868730bc29a86ed077d0afe0dc8205057e042c29a8537053e2b6c5ec84c910e10afe2378342840b31445f5845b053d016e009800f087a196c6c1845906c20814007855d150a360c22c9605087a149428e809300b60e4c0c08109021e341c4ad898309ce29e202dc013019a196c23e8a8108ce02ac1cb837f304e231c345862b07ba2a0c53d805b091e21bc51f8833057e4ec42d68a7c88cf2a0c06696050cd61b3414f944510e21e54233868b0c561a0c6d28577082229ec51b8a63114a02848e48e711c2a384c0ac85cf25f1119e00992af147d0816007801308b2360c32d843d0aba1494233820506c318c4950967131121a6cbc596230bae16947ee42058126581410283930302042468385350372403c5ef42058026149423a9605016e10f423e866b040a14d40dc84d511961a2c3418da506be2fc4579900f014202ac6ea435f83722c3414f96fb10ce5aac3cb834f06c20d7c585819b1912652a26ac1b90dc613545a28af30ca6652226ac6e3053e1b34a22887115562c84264c79523910816009817d08ea581421e820511961a0c0dc84a9a092640c37f905488eb30bc29a81b9202e11be055902288cf004c32d843d18a22fac237863125425b5cc4483a7021e119a237cc4f0d9a1cdc22dc8710f2a06e4c244205a70a01e4a53813f1a0e02ac10243bf989a501414f4379948e2134529436d92c24bf21a1c4c91a0d0cdea359376865b543c63d432199322f5218fc9d3191e26e213fc27f17690c66366982e86171b34c51886d104e1c3432185c10686235a140cce113a5046672e8e50813b475c00980f11df9003e08c8a090232003c2ae852514162834366835b013a564211ec26d13ad046600794c7023212a411e817b037e30a45e7423d988e149453f8c49305600720c7cf9b176d046600794c70aba04640bd818f037d0466007855d298e04640c7cc290ead046600781191506531c62695b9186206e41ab81331ee90466007855d298e0464a53959100f252840c7823c84130824b5b8197032a39b20c7c5250d9a628c439875f3052063a11ec525047a541c43391f9325108f6292818f0a2a4ed46179701026637020c7ca812a0e21b443888270f2a298c40f818f14f602849e58a3684133b7482441ff84da29620e5c01d10ce472c8fc92d327be302200ed42b17c9003e0078a09001e00742ae8a0b141a1b34292835b013b21b441387570a4a0cdc28a93032166281a03ac6251fad00760078a09001e149419b8525001e15743ab8a0d06b621cc3af817b133e01d4b5f801d137501d6292835b10da1f3450193091395007618f820d0759003e0078c4700ea15743ab801d02f606fc614981912ce04bc59b8bb7187e1ba4103834c803b003c03a855d188e149453f809d003a072c1b78c09041102763ab8c470a4a1d0404e81cb9892) (ReplayFast.packedGroup 6 0x406007802b097a151c54280b3a53e00f62b38110805714a4015800f0a4a040401e80b310ce472c0d58a0f03f249ba0d5c03d0166219c8e584d309560fdc29e96c30395040608085250355072e2018c46835706ac0e5440384da0f8660492d283571bbc0d542058a02125c0884101989600ac007854702026334102829f82f631aa102c205150904062698547095614941fb8bad3146219c8fc829f07c205ec080429f975a628c43391f9053e04021f0ca69154638e454d429f8372502480d42058ace47ac088410197d6100c71c8c44805714a4015803d0a4a283c504992b016500ae2928251040a00ac08041aba10e541a080c1ab020100ae128800f0a8e15a41028251001e151c25d84bf0a4a5a0c28e929f02220f8401593850ada0a7c0e5456da4ba4efc033429f81261bbc21e94a7021201fc0c0832d085a1bf42b693b5210e0a7a2b6d3bf057222cc74785b28ad363342b443e1ab220f849df925c8ad70344088420584a22a1400782510a8e14940dc807520ae4134439875f040a139c94f8f848ad3159c0a181108acf03cc9af4565ad064a7c088802b012640f45e68181030604247b399691eb514f64fa8a29145a38e45124013802619ea28ac013304d14160098b1884f3004c13c44ff8026629a047c013011d13560098f868993004c95d44b580266222249c0132815123e0098cf88917004c7a2447580263bea235c01319d109de00982768867004c24544318026589a216c01311950a6e009829a884b004cb3843e9802653e21edc013255d0f3600994888797004cb3c43c7802660ea1e2c013244d0dce009983686db004ca78436180265f2a1afc0132dad0d6e00992a08683004c93343358026576a196c013118d0c8e0098492855b004c1564321802652ca15ac01305690c7e0098322861b004c34042f7802653d215fc01329e50aa600994e8853b004ca7b4289802652da140c013121109fe009885e84d7004c91742598026217211ec0130c2908ae00986c8844b186cc5c4215ad862b42109c1b920ad081663098291519078e9c28dd68257189c3128ad6801f14a400740c5847a282a042ca79150229fc1858a7c80eb50cca838c46803b0a940f78c8c801f149400783c7003a01d4b0c855d141a1d4c01e80b310de1fec76d812a80eb007400785252c32021450781e3109e1b841f482051aa211645008281018a194403a848f0a6e0892102d08706b5078e292801d06c104f613f8a1e8257279c504880b13ed021600e8085025605ec23a412b82f60074506801d010a14941a140b38e3a0d6c9f24085803a283a01ec61b0c4a27ba01dc26d13e100be18f89ee803b003c04296192fd20944042855d0ea6003cb0c85250a3e1474c86802f003a5e2c1e9807d01021094a50935f23d636441158591007604f41c895a11a0e078c2fb895b1b5634d44c1403b87260c3c0958a7e803b004c00780850aba147c28e82132c325fa43a98525321a00bc059981d253e007401d8397007a081413c8667042a2a0c53f8a8114fa186c2e084b4840b0854102403d81aa4d7c3338d41007908561b2820d1cc908161e28a7e80775864bf4929f06ca6074956838504360cd200ec0132c32643401797e9253e08acc0e817f078e231c18293b50e7e5c5c67998270c2e18fc2c4833d0076515cbda80cf24b236942c8821527b62a4c2bf82091b360a245588f8d082e007410292f90cea21bc218881484271d0c10989070b0a1b7a017c013298e0aa401795b9294e231c0bf808100fe01e437b87410e7e0f4c06785e7276a00c42f0821724b20cd4c138617042a2a4c2bf82091cca1bfc59142158a0a29fa109c0130e823ec2042c00f078e14942ae9619042a021404a825112ce213c280923f0dc2531c1358c5102f61d5c3d7887d10f621e441391dd04b20cb459881c106ae084c1c98acb067e07743144259a7be2f42042c085150608562928259042a0254128896718d6027e04f846e84d75f5425384a084b305ec10ac00f2c3215740428525150a085442786fb0eae11641b68098842b149400780850aba2a14b0c875708b22a0404c8867239649bc328835f14d9084e5e89379179625440fb85b90e7a0c84101837306810266a158098827f02541b2896f2e2e17da09ed78b2f0e0f62095d7172f160f4c03e8083084a0bdc135410183962a72042c013085a003cb0c84590322147c09580852f160f4c1ec807d010252849af91eb061e5b5cbc383a7072233ca042c013001e10b42ae812b0a3e586422c866b032205f409e863104ae5b5c30a80d50cf219fc32b89a3010a11ac03e807b00f20f6c1e9856d26e600c4ad18215155e35ac7498101050a5394ca7813f041215fc73284170dfe25742ea4101aab2398a042c0130aba10b4007813d04ae147c31886150cfe586422c81912dae03544d186570cf2098c0be817f025619ac12c810105220df41c3837b192e3fbc7498cc103e6248c1e68085028e08144168d6b134606e43b083cb20960a7458492f8840b08242bf841703720a74379413d8026147cb0c84590aba06442929717027a197412e92af0d1618ac1ec83db006201f4041935f057e0b041868433042d04f6b8b817d0256586422c81910a4a035415f884f0a020ea437d813d26fa33cc03f9775072e084c0c883a90ec2081429b8b271816301c1ab908e8257)))) (q (q (ReplayFast.packedGroup 6 0x25455b993114690c7618283e883cb0d7455e41318dde1b5417d835107ee100c9cf9345249617ac92f898b10f6220409887c70f9a1d7ca3f831d23aa5aac8fa8227039a0794a4b849488071bbc436886710e61f348e5875f28524b4c0ca91f487ef0d4436a95e5075a17aca9c42d1801e155a167c24d238a47e43f087d7104e1f3417f97770d9a63a4b57805d05a20b3cc6443eb8b8231c21f2c54b0a86003a1dfc35d0e090d0e0ee8e4886330c643398b510b8e2d4a18ccb4d0a7e2d2a06fc0df09060f92187c14f020a52ba181c4e909ce445a176c6cd2a950a7e08984a10cc2642a135d9712d2a4c7a09fc00f060602442858525027e311c03ad3e5281a4e0c03a413f801e0c0c17693a52116532c84985410e2664dc14f86c10a52577c4cf8659254e09ac1d08f0707260cec09f42ed8122422ca6593dd05da311c1ab831885db4e9484590930a824f743898659254e0a7c187826ba5820bb4318851f04d50c3e1d08f0705660c3a18cd12d201606547d0430b86f64972181c00f0a4a14a4aef877d0ada0d0a14fc42716dd0a1e8be9027032a3ee2109d6db27bd081615296f283c718c413541cb920216bc01941b3895e30b20c6c6470c922c9a0bbc6e9284d04f62518bb48273282450584a3140d00ee01d89d28257311c4db8101adca274206ccb97015b07045f3409f86062b0201ec36b119900be1698d428033063c623400f8a56003a009c1b93209003e292800f0a8e004c9d2803d29aa02b40179521097a13140df89bb0032288c0bb8a148033021404f89d9003227a204fc6cd095e2ed44ea89d3309e188a042ca2113be27f4cb38a12805f003c009803d015a151ca6a93a50a4a00bc09580d9010a4ad432089bb020204f404f907913b9021606c8085020204e4687809f027904e65088139143d05de4ff996713c104e64fd996713b904ae0078547002600f405681bf0df26174c1c402fa9aa12ac25b922904a2036404281010d9a00bc471810b942212bc4ee41019446128c51340d99456311c4ef8c8f138502b62a394d5073a3d54b0092a702ee59ec83f906f02c250b4022409f85a6170473f4085938a27044de830b137d00f60428013001e151c01e9521097a4a9c2b38d7f013304444cf403d813214a400780850a8e004c04f803d133d027e0878181013e63348f5409fa74a12ec3329229015900f600785470026021404c851d0a3e5e2c9d28525185200f425d866510d65804056811107fa1b0437083a1030211d415c81090c2e027c059839107260a1c74a8951067a0d3c06c81011892278433b8a1a82031b34af3886d104e55d438140d9944204cc2cc409f942a284c64289d881330214007854700264e9429292c101a2026404f84cb2a424a9c94f83ff06f6044405989a0813f003c2a38013010a4b044dd93a5013e15ac4d289a7094626a204fd29f23d64dfcc1c942d1dbd026696080d1274a12f4914929f022226ac4d289a713520c2c4d040858a520264007854700264e9429296830a3e159c042978b2cce5fa404f92a71afe0e841af8393061e29e4059c8e9111a244a04fd7e92d066334a5391eb007a02cc53c4085810a1964953890706f61a343ae95b900cd02169608567274a63348f58c290222021454e8a491532128c5504099801e151c00993a5097612f433284bf24525804b418d7f015a0264626809f07365e2c0c08c3107fa0424059ce4b207a37342768e36813f57c40888a9d1492128c54c4099a74a48a42928099010a149418c4099a74a48a42558525013202142b28c2e8133311c91496011afe4e94c9192c12be2398c5238a43121d004e04c801318a205ec2704099802628340098a830132003c2a38013013e5a0c2b381b30ad9027e2a3968315060814a63856c81330264009800f0a8e14a404f8a830216084a04fc547095612f421e8a83013e1b8c109853517e2316c30e8987270e63f443e8c5315e620dc7f598151689027e62f81b90a6a415a04cc01318a100ae9c281108027003c292802b097a131400980990952283a04cc0130166003c01584c50a4a025404c896702f6027a04cc29f002702cc007802b098a004c2928139141d004e007802b098a12f42a3812b002614941d280d90ace1ed404c925508cd03661d285670f6a33845304013801e00ac09584bd0a8e004cac8968306ca215c725896f0a6e23ca009c00f00561314059812b00b60fac269832d0df60c1425e85470a4a147c2b3801301b2531c0e540d98a4a04442214013897a159c269832d0df60c1426e84c5099a25740c694c723d613f49bf833b00fe051c9df837f0202075c977801301b23a4c5408e2703c6263480f418d88de044443391cb0319072e9bf81cb067504ae63580b3001e00ac26284bd0a8e04acac8974306ca5a0c42b412b975a134c2558525065a1bec02d812b0e3a21bc43987fb0ebe0efc28f856707ee197412e83db061a13ec16080ab242222ca1fbc3a90f6a0d5c52593d514790efe6008c2724e22c0a059c00f005612f429280b304a2283c1df89f70a62280a1dfca0b12fa27da1a1c343141d072e1bd84028367531c0884101a0c20c32059c00f0056131425e8547020202ccaa4856702220efa059c51f01662a040e581b307ee4efc201c37f061a01121fbc75d01fe61b20e5d1cf0d264c520d9ca790a622e420d5c5350365) (ReplayFast.packedGroup 6 0x2ed2065c17b32ae186c386866503fa2ed411c839f2bd6606437082510196277a11cc17b03fa2ed458784a3177107f60bd995703fa0a9437b95bf0c362c3c1ef8bb90c920b4cb8386e906ae2ecca9585b90db907f60bd809513c205ec0fe8bb50dee56fc11c8095138e091ea60826910d907f60bd81fc84732e0c8568b1683fb07f404a89de83fb02542e089c72fce4782065c34b1062212406581fd2ece091cc9d41fd8ac6190c2e0834b105e20c41b38849085e49220f9c61d31ee54a4be6419d84aa506432e948f030f18c417198bf039e0a3a0b2c43d1b06196c21292468283191430f82d904960dc4655884503f904de22684c0824b0dbc29796cf019a0494931826d10f22a2453991dd0a6221d451d94b92fee0de2092c73312e5041e0dc93df0f32067206fc2ef001902fe28a84b4814b4f34a2086f905ed021e2dc8946802f041c00b81408087073cb1240298622025200bc4f909e60c7a006c029001a005a020c4290471003600680111f2100a60068f910052438c2a285411ff643a4870853d010e010c0528ea9090a010427b90d9080e037c40e8538814b06b40b24043810e00a487185451ff600347c894c71e5205442a090e101d214f487481c30f3a1e8c3ea87f70086145c27b90d909025854b1c95fd068e434a043c4dd008700a48718041801a3c847c84029801a3e44028850b001e004608781a127990036097800d1ff6005c29e801121c2150487490e309ce00a4007804f080622ac0df8f51218100a60068017002243842a090e321d2139c007840311250046008800d0956577c2ae4011801a3fec074853d1e5204140088dcb02190046794801121c600a415f81b1219500a600681051ff603a429e810d21d200a427690d909ba12ac860804106f6432a020c1bf2f160a7cb054029801a43a47fd84ab0a7a212c3c987df00523aa4242853880534eacb024011801a12ac285855c801b004487080a51d5210e402090e5001a00a47948149020a010c6fe948721d2358c2dd90d88053010400895df0aa90036043847d0082439400890e1014a10e4754800d21a6012401c8149020a010c6fe80f52ca2521c014845f08da111425290e932e218340cc8419077238c414e821d09ba202421383ef082a07cc875906b09f604da052c011118a595c052845a817b113c0c484b10f060472052c4312cae126c00690d30832004402084732c310106b298f29001a434c00890e10a8a43a487184e708260104754843903321f4442590d90f2258643fb84452d19010687496531e52438407781a308622314b2b8dfd0cd211f44858041088a3c14b2140418826139c0a48039009220242898359244242d2006d6531e52052400890e10082029400684311bfa242c00090e50a8a43a427e90e2801b004487080a50082103475484390962201440087ed0eee0f2400680bf033243a2052c47d2cae3aa424290e880870624a1880a4808311142268124802303f42a7854921d2438c872814f09ce02f4869840f00823ca4021953700221fbc2228451024b521c6fe40bda1d2153c87184e70a92439405e83b92ca63ca40208417024a43ac6fe84630b4206241e5830f032206641b18ea8824b1194a4340bda1d2153c871854921ca43642048041010f594c794404383220b12020c4e7020a3fdc3c4819903123aa42188dfc802f3fec021818702a202f4021816f010e049429e80411bc63e4408d87810f3e070c8458016808313744098f910082432a0c3d5b91e5102f60db8558802f03a406d90e1002e3aa2043c31106ca010e85a8351024a14f402190b506ae26a2021c043036e1d741bd90b502ae049429e81b1035e3aa47c890e901b60ddc3ce879f0f02046c7948087274a535408481af1f220d14846859504320c9c46d40878eee43a41a283a3211a0a6415d88d1196a02f46fe90e1010e03e412c4125a1ca06dc2638187218237f409281090aca20940224565836e131c87290c1024a061c6fe804306f606fcb518fe70ab514f629e8f91032a43a229ec19121d2065c75490cb021e4df404981b71dbe06020b2d3f7057e372a014c16b216a057c7c8816d21c60594794807f01ea3aa4874819909ce109c42583170f1a41ac3c08e730622430490d8285005113f62738abe89f7091447844bb89763ad488e8483222d12ee25d8eaf09023ac225dc4851ef50c0e1818f98895321f443d8837104e19bcca68700892f18b41ed4495840e0b2c124971088eb0ea447782c088df2bb451b853715b1119e91480910887003c2ac442796c6212a201c051269d0fde6f9934887cb54c444042138c86424204fc2d90426027c0bd8ac0813f0b641698aa5013e2b5c10983e50ea253521f2c2d915aa0b4c552809f15ae084cc0c8bdf095e2b4a109c2d9146a084c0dc89b084270b641698aa5013e2b5c33383e5256a134c1fb8ac10df223244698ab7054a339419091c70a4a084c39084b484272b54791821287ef0b6404f8ad707ca0b4cb5f8aa487cb0b6451a83e515822b4c1ab979913610f9616c8a3517be04cc1698aa5013e2b5c33382c90736496494f8fb9146a2f7c099929f136206e47bc854b042b4ba4b2b409f85b2027c16c821515aa2cd4569421585b226c4335821511021d7c1fb838905b226c4335821511021d7c1fb887b104e2324569881f15c61b5c1f2920c87ef)) (q (ReplayFast.packedGroup 6 0x5afc4dd84430b7217042e38a07140a0954c0e8a0d09e25fc412389ca88872824505813906ae09543518a0d3222218221cca0b0a161b8c21c80c5088621648e5925f251e281c32898d113ed110e37191d10b3a272c2218a0c8873282c371850b0b72112492f845310fa21ec43c8a0d104e47748e889cb054a110c4eb843914121d5431695190e564cb44f389b32f4e62344fb4439984221d421c8a0488871b9c50484290885114e50586cd0b72112428583dc8893192c3288a07284227da221cc21140910e64a889b288530e2436b920d0833151c2a5854305a10b16c60884482e332940b8405b803e016a00ac0150589096600a82588807005422143f7802a119a168c01505a1072e00a81ca80b7005402d413f802a04fa007c015001d0fbe00a8448879f00542ed43c9802a254a1e3c01509850b9600a82e485d7005417543c3802a37a21bbc0150d610dc600a8d2c86cf00546864359802a137a197c01511c90c9600a8ce4863f00544a442f7802a5b2a176c01512cd0b5600a83ce850300542c7426b802a255a130c0151261082600a892e8307005449340bb802a248a037c015124101b600a849880d700541304055802a247a028c0150ffd013e00a8280807b00541e14033802a2412012c0151201008e00a88fc80430054019401f8ea6005495386591265005601e8891002a013c02a802109420c9200ac01f114e6274027805111222e5420180550042128404a801500d6008c012806d00de0dacb6784d312720f4c28484230d821bec2a1875706760cf42f394b90e464ff2034c7ad0b850086010803d803e229a010c015112201a4037817b037e100cb6784d30a824794267401f8176007c02a80510a02253200fc03d00423d8c02a80bb032201a400f826b015e2e541b3831e807b008402a804f27f6015402880bb0a02253429a8970804301ac0348021003e0824057803d03060dda104c19100d601a4294803d039222445ca805500a202ec280804f1cee082408c818505a900f602a8051017614040c8801500d601a4027806d00de00f473581c906d608242bf8e650dfe258a16ac94d207213a47c040bbb2ea02ea01ec191007902ee05d818380d601a4b1540bb80d600840938891003e01440278069015e0cbc6de403d91f225142998980802b00f40358069017658ac00a40bb807a2244035806900aa01440e485510a02094200ac03d002a2244035806900aa0144036806f0176153c25e850104a222ac45e88f906b102ee05d803d00aa013c82d8423034a228a05dc03d00d601a40e4803d11220154027805100da0944280905b0a9e1544a658423306a250204bc29b067500f601e8891030602ec292852705aa24b404b845285ab224401e81830176149c21b892c83070154027905a8177224402a804f00a2025c17680bb0a022e5478589390a823d642f98e3b030638d42418d9e81770bb41b880bb007a224412882d511450bb605d889105da094447c42ed92c602ec1b8805509a6014428489390df61b84280850b004a01bcb6783d332ee00f41e3817b11620bdc31288ed05da63b445743c784da246a04bc069012e56ac035806f0a52471c262976286e302ec02780511cee147c432837086ef049c18f437180d2015400f804f00a214a40578b95063e2104280832f8a86044218fc8910042007c0c88181009e01446d181191a0e060c1bd902285ab25f445a40bb802a25c2029c1951cf50056951889100aa013c02895210ea6416c953801501760b5418f837b0222015402988b11156228c44f83e3040e425a16ac8912a420154027905b0ea64a9c00a8021003e060205dc8912a420154027905b0ea64a9c16a8015873a005201ec0bb0042007c0c080bb007a22440df952106e102ee01e8055009e02ec82d832f12850d2e3a992a6865f01a4448806b03920154027805104a214042a78551084502ee01e804f02f622ec6c18943017600f429b8533133254844bd40bb807a22440dc8069003e013c2f98e85098a02ec057893511ea37741a580a111b900f6010803d003e06042958891012a0a94c4341298cb208f201ec891007a1b9c04a403d82520e24035806d172a00f2094c06b00d201b40378377025256ac197852d071621a2094c89106ee01ac010812900d207242958e2286f3104c97c437780d601a40e488ef0c5a2244034801f07060decb78823d015e147c2d1437186e22662155c64505550dc6494826d132d0d9e2a9835980aa01448dd996923490d2e12982e30cba4d5a1a3c2d31a2d0c7e1cd831e864f426c1a290fa863f273c2b783c6861f45b4241916685ef14dc47c96cf11410aee15d90d485ab01ac03481c8858b04546dc818085773a9424190dc810f0bfcb89808727d50a8e16589b4854319545a0429f85a626ea12ac7512749092ea6893ca8217199412580b6819730fc59b96df26861abc3d98c370fb20d4416588331702622c57340b7816e05ec1288c470216312205bc5ff0cca032c12a829f05a602da14fcb39049b0bfc63940b78c361c44324824d053e492c35286a907ee4d2405b87d9106e20e4c0a842f24c90a7e12686490e2221bc43387bf106e47e415198152f4e02dc2559784851f5ebc1d686a905aa1f8a12ac25504a22832134cb3b0946310a12cc2a5124e08aa12ac6650497203495a4239ac12201c46041fd8542) (q (ReplayFast.packedGroup 6 0x31c78242f384ea0bcc23e84dd0cce1d1437b8bb507c646941ff907329ae51ac8e742f384ea14cca6a8a58854f60ac39b427584ea4c6490c8bc484eb4c645e186cd04ea1cdc4ec4275a632535452d8bc310e61d7cc1489d8841f19ac16c80de840f05fc05d41e184da29320a0c445016d04963238574816f02dc0928141012a083490c8b87150a5aac3f287c7104e313ca30831b2da25abc0ee87a51879050690c8a0e824b02dc05682a52156635c3a88c6a816f02b429780b7024a050437188ff03c252e45b3898710f247741038b0706da2dd44e58645012a293c8f496cf2fee47145bd85fd16fd081e371864505a6272c04a91e9149d07862338ac4828318e45c18bb9297205045744125815a14bc31c81251772050457481e1167211e4b67971883c35fdc6209479251d049605683110cd60d743688987110622042e0875f018a0254c7d984505a60b640dc8a3714b228fc53e836d024902de29786450c7234ac05b81e1040e5794a7f8b7c840f078429786391a5619145058095150206e48f483b1121a5c643f08c4127fe472c39d8c0a83c302dc29786391a560b2416c81e117062ba4663927f03ba5b0c392947e83c30b6429786391a5607844d9863904ae0e2ca118a0483c31b8c16c82c9012a078451b8a7b149e49fc1ae888683c30b6416981b9130e22043af984515722c1c5be82530716508a05bc52f0c7234ac3d880b705b226cc55c8ae9012a28dc06cc1b9130e4734c2240b78a5e18e469586450f6202dc47f96e5170502de4d98ae9012a1b8c8f48a36815b279c0568a63004e02dc5f596c311021d7cc148be6815b02dc5f580ad02f62e5a05bc02703c22f7c5f380d90ea22fa405b8b71095e09d45cb839b163e192410340b7816e298c06c8751041e2fa213acbe701b21d445f486cd03c22f7c0138357095e543479d8b96816f03643a88be917ce07845ef80270cd602dc5eb844917c61bdc32f82f3049a2e5a06cd3a501b209d40f08a632a92009c5f38bdf0cd62f8c2e0833715f903665f3802729aa2c7c9d280d884eb2f9c1ab827514c6009c0f08bdf012219ac0998fa12882050c00798cd0abd09d6531802717ce07845ef886b0d6a0fdc0529360841f009c0f08bdf29820bf443641e183c248645f441e197ce009c30d81e131862e5a0f0c02703c2191cb5f8b1f040f009c16986cd0c360d5c37490ad2e0e5434a9582a716e1078626e8bd724521064bc440d989462f8a043c0f3091d009e5f280270cb2036458f81e117c61d4c1038b97041e2b3c043835717cd083e1038b9701b22c7c0f08be305961eca103c02717ca1d4c0f08be301b22c7c3278207041e2b3c1658249264a11fc3dd8b710eb61a845f4998117cd083e5f280270cb218c410782f716e1083e0138be52a422f7c3a980d9163e07845f182fb06a24cdc85885b9265a2f5a013c1e117c6036458f864f17d61bac92f887b0f9a09d40f08beb041e2fa40568b970626009c567431383c2036458f8beb17c6193c375925f10fa1efc9f94027a6e6009a107c0d9163e2fac0f08be3251e21ec3e6820f04eb2c6c5b8420f97d602b45cb86e717c9036613a8be90886036410742fd8f9a4c2213ac0d916e209d45ef82fd159e0c745cb817b14c64c245f390750f950bf65f2865d04ea2f7c06c8b71063a2e5c0f08be304a613241af8bd7085e19340bd8a63261204c429987cf17d60e6c18940d985fa2e5c06c8be904ea2f7c18ec4af17cd036617e8be5063a298c06c874f29a90c7617e8b9704ea0c74221d21917d50c765ef8535020e279a17ecbe505fa2fa43168d2b0a3e125a17ec31d17d609d45ef817b14c607845f1864b0e6a21ec41382fd17cd0c760bd8a6313ce604c1cd8be9276a2f9c567982b330109d65f28275172e02b4a908bea84eb07845f18be704ea2f94b5f8beb0c961b9c5f4926f289a0bf6366864b0dca0d5c9d1984126f20a9e2dc8acf12a22f8213ac20f17d654845f2420f96e211b45f281e117c6298c0988be90c5a2f9c36893a3251e16f443d8be10db24f0a0f0cbe505fa120c5f580ad172e0a9c58f825d0886083c5f386fb16e2195c1b2846d14c604c45f496a9092e0784171838b24fe4054b6c955d04ea061a0f0cbe116e204c45f4835d159e08040f0875520ed0a9e2418beb17ce1b8c2218b71309621ec41398f70b720c745f386e328420a9c5eb4483aa42110e221989117d5110e5b88bdf17ce11b453185350026279a18ec46d14c50bf65f282fd17d20c745f580ad0dce2e5a18ec2fd217e2fa217ec31d172e0a9417e86fb07d21b1c1848307088614941354443990a2f9a18ec2a505fa1bec18e42fd97ce195c5ef989117d602b45cb817b14c64acc43c875b33022b3c31882f683bf1b3c37182fd06ba23ac575952708f254b422181590fc221640ef83ad31ee039c2e687c2815b1ccc056447382fe136405d446d812a279a233c26d15d111961ae81b9299e50ba22fc65d2e1a0c14152825d0c62078c17194192dd24eb4012803d2c0608ac70282c088a74ed4caf44498d9a493c2fd444385fa1acc99d443985320ea212ac3652f9e532a107c6570bb2083c9f642478872283ca908a0b0a16091c4eb8255140e112498c87510885112650489bb05a6605c4e58213141a1d4439580de84ab0954221d8e91419091e5058439141e548450486f90a16) (ReplayFast.packedGroup 6 0x2e005800122a6005c7d780db1e8e04143c48d710826103c20b8409055606448a6913f22be451c23185a103aa426c1a2913921f6021c1f78dea8017000400b90a28003005c7d780db1e8e0414000901b00b2002c08680290086451a014c00101b64574034914d00ce00a4031800b2036016400b8faf1e8e04140a4848109da358c09a8ec30f2258143fb962c8087036c00080670052107402187e901ee01bc076907c808700a40068221045e089c84d915f008641f2014c00b0002406c02c80171f5e036c7a38149007201240148ec301c201a4033914d011645743b384850ef6202497c80c3088a0b4cca190c081c3002c000901b00b2005c7d780db1e8e04140a4803900920384b1440298016000480d8059002e3ebc06d8f47020a00a4070c08b229a1504aee91588117002c000901b00b2005c7d780db1e8e05242038415081a451c8af913f077203840e1879d0f16212c26e808a81c3000406d80672bf2170a014c00b0002406c02c80171f5e036c7a3814900720124b14875900ce03a43c595ed012a06c442593b509ba06fa005c0e10003005c7d780db1e8e052401c804902da153c2a2914d22b200a4c1680ef22722314218965715fe0ae470e897f08fa003484d80e5089e00041108809227e101c20a914722be4b1445f90fb20fa0994005402980521fe44cf4029802e3ebc06d8f4700521dfc3c5884b09ba094407f4029802e3ebc06d8f47020a0524014899f01ff15140b680db242a25fa074c0db057e019a014c11d0052047a070d01b002e3ebc0ca915c81b7594caef84028117005c7d7961f24760c9a00bc273002e3c8202cc0e101d2387200bc0590022005ca64855c80b306bc89c40178022100c008901b01165324008816301b6137400b805881b7529c034401782c6004480d815702a243ec00b8f468117039c07080db039a430470e8ec3096e022a02cc19100b2004480d915d03861e743d5853880b309cc07f805884e70044201405980b209cc23e915d09ee451c24385671d8509ce008840327ba004423e915d035a3b0c2428487229a451c20d83f908061504b7b4059802211f48ae914d0aba120402c40ff81fe06b476141cd81ce038406d90c11c3a3b0cb02936b08ba11a415640ffa2ba11f4243805980b2451a076c22921f502c67a3854912fe1e22045d43904c6022c07680b104e60a0c83e832326d603fc14c82e30562457c4ca87f3213644fc8a381cd16b25264a7340e981d2039c06d914d21823b0cb0295ed0c7a11741398323055a4daa162c30906710aae204840f228e0ee489f42758df6146a0eac3b90b42118cb1285a903aa124411e4231835a4a7a112c1891e9e3bcc0cc8e5483e744dc7d181991d7506ee88281991d5901ce0dd8a0d13ee01cc0f98a0b04625b0c43e88370d5a08942dc8a0512a20cdc4e5423191fe26ca0f9c1f3141d083e19683a483e706ec4fb807303e614941078a0a83e7282c03989f7037607cc3238445141a2814b7b86cd2cde26ccbc389cb298231c443685b90b821f3450395432f55083e50686cd1c72281c9818993137632141cd82a683e707cc32396ed141a21bc8e941f3941a4edc93586ac83774864080c1011415018603089b682030404039852b141e397c0dd4101a43204040398a0b141e1b640ddd387140904062958100833f01844d941018202067c90c8a2c833f0184b6189b710f25d7482f91dd170650bc4ef410193ee0404136811b0e524e3431d979b15c61ab44248827103d04064fb819f02361ca431d810113c626bc13a820e8203046c9c68389020263cc4248827103e486450e41018e5218ec9c68101135a171c37481f2833f0184b61887d10f620dc35681010c66067c4d78389278626b20cfc6332eba417c9e189c68203276c82f8ae280e712b44fb4061862e018403998c10fc101ce1af807311fe284a039c10100e623fc51541018c8a1cd443e87b7058a187c16c86ed0a6a0aac20a88ff308e0ec41d68c810d4e1aa40dd81bd04621cd443d87cd0dda13bca8b92fc80e701cc1528100825706f41804073858a23fc0958a190b9619141af86ef24be21f444e87b710f2477443a89df0c3e0b6450985350556105443f879b11360ec41d681bb037a0d3c3ac877702020c141c483392a6a077409989f100e6099c0cf84ad2921040647f8100825723fc32286ef24be21e48ee887513be098c335812a86bf0b1447f82630cd60db42cb928f10f2477443a835f145655cc4ef812b885204aa1afc36d251e21e43ad835f11fe1c6c29291e713f90db61af82c50b7223fc4fe942114410d7e47f82d906be267c39d887d106e4ac4b6789f086bf05ec18bc8ff0c8a627c4ef42c58c3e0b64162883a82371d44507406182f6267a005c04904520c5c698811b00c21e14005876c86a3136c01042f786820bda19bd6c32a9a21e218ec549001d0c4e2e382d90c321ee40ee8339069e0eb43f388372f7a15ca17ec389060a2082179c6d10d9e2df2153c275054e1be437b874108322ed43a9875117722eec5db8bb108924ba45d242a7ab7e296413a875117722eec15389d684eb09d490c8bba806b028401a427585e609d417e8bab09ba535453081330a664a7c7e842fd89ba0bf2179c2f304ea1374a6a82fd14ae2754153c6cd054d0bf633387450dee535476a813f2f16152422d847b07fa))))) (q (q (q (ReplayFast.packedGroup 6 0x25400597452c6e01b40a4801b0a9600240a8c3bb277e074a004c0952dde5d14b1b806d029200241168def277e37c2004c0950a965bdc0a9801b0072012cba2963700da072406b80ef01fa05240a280470aa205440a1815508261da400484e51b860fe41fe8661022505562a882211b8d054602384dd03da38549df8e20828b02540a28d95277e365a0a2c0950312394c9df8e54809702542a581492e8a58dc036812d012a012c0e6401b812a0524ba2963700da006cacc80950a964554025d3bf10a1006e04a854b0aa2072407e80ef01ae002cb77801b2b3200440a88f4d1f6645bc8818ec922d205548628039020a06642738413045a4dc200dc09502920724ba2963700da002cb7780950a96154407e80ef2c6e5d14acc93bf15520eec04a96f701ae070c00d866b1b5605148a48ebd229e08b402383788037070c3ab8e5f00363f8c100804b04860f5c0dd841108720da20a4c095039203f407780d72e8a58dc036800b2dde05242a8854b0ea25664b7b81d5044e070c11c8ab322aa051470b91491d7a453c6d5822d008e1214209813710121a1489d4239812a15442a587532e8a58dc98185e70471090e6fc8e411c8e24645924239a2d21d4c8bb8b3f09664312113c3bb1566440a0eac0950292152cb7b95990ea2072407e80ef2e8a58dc036800b2dde08341dd8391072e2acc1be93031dde081c10c8cc107ae075446f812f17d108860cc896e8293486404a81c901fa5d1400580ef274a000455998392c020ffc884814911e5087e2a58000843b384c0c48f3c828b051485d41d58c7a10d20e6d1551e86062470c41c382b6054c7b241bb9cb63b4c74683b51dc5069e3008fd480170254005419ba2ea066476441459bde062478f40f58b16595a06fc19b028a069405980010a965bdc2a9974501ea095c2f7948707520f14baa97d901bd066e0a280b30002521c3a18340828b02cca4385d12779037e239936281bb4d540a5812f043d02ce12b9877016624543ab800081673c0c0cd804d0e820002045c16d0a35013678187450336106480a839d009a043c8e38144809b3c0c3a289150336095cc3b8419073a0a34a9e901519d65bdc9568787034e15442a988c52e8a58dc25285e907aa4f4cbd583fb307e01344cf89bb01be01cc4f5823913d9013656f84111ad63984045804d025e166a026d15b22963eb470d804d1d81022e06e80b321ea453c0459156834f3c0c3a2819b04ae61dc20c828d2a7a40541ce92ad0f0e0a4c1b781a703760a6c16880d10386398c80c81cd1a9a08fc14b41cd8b725eac5478c088387398c4cf41bb8e8a106495688cd01b6272c4cf8419238e282c1aa8e65270a034484982d0834f3c0c3a28419051a5bdc1b281eb040d04667288dbb1c9e065408c419ba5564ef2014d87b0051061e0788fc282c73574056415783763e520a8c0491ef9052e411899e82930c3c7664135af4a0f4c2108554825f149c05640eb8162148a071c0eb01c638fa08fc13f0ab5037e4fd8a11142e4e4cb408133143e19cc7de40b5813e62ac056409f888a027ca43855b013e11147f3409f806a025404f88d92ef608344ce409f806a564203ed38d0c5a5a6cbab80b530ce1a7c03e807b165d00d615287290c5a1cb41c4809f006a2eda04fc09f006a0a94394862d31ca312a04fc2a50e5218148e38035054a1ca431694b915ce04bc3968389037e00d415287290c5a29fc1ba8c2c806b037c04f812f054a1ca43169369297200d49b496f7271a0f6415287290c0a471c08f8645013e185ca5c8ae315d25c642e386cf24c64e1c25484ab2886357208fc2a50e5252e408f98e515d9047e06f809f025e0a94394862d26d252e401ac2d9006a0034b8b85e12dde529c6f040df8e5a0e2409781bf054a614c394409f825e0a9439486050e5a0e2404f91c7037d027e9b482a50e52181404f91c717bd027e06f811f26d252e404f812f054a1ca430386010e5a0e241d281350c8a1bb48f48ce314a904d65d18ad714d206e443a81330dea1f6c1a6879b040662140cd40dfa6d252e404f82a50e5218b406f412f823e04bc39694b90712067ccd4412f854a1ca43168a08823f0a94c728728823b26ec14f82a2821b0e5400040d381a6196c13f40dd821a0374b1f410d9d3a038c6ca40ff8cba061a076c461054103a6169828e81c304bc18140db89a23a0a061c1ad264502c62a0831c811f1d44572408b82b62642034c5310485018e13b808e8087052c060804280bf3cb478d83451de5016688491730dfe45fa021ccf5170500ee7128d9703323702016c073007500a60608127005a6624162401781de069ccce400bab460722000c00b0002016480d4001801600a402f800122a6005c7d780db1e8e04140a490a3305a4c6a014c4310016387402f80e5229a00048a980db002e3ebc7a38105214602c2005c001002e428c005800122a6005c7d780db1e8e04140a48029008601a410e85112a6e203c3c0811f0622018caa88dea80c70644074801700c501a600580290002454c00b8faf01b63d1c0a4803900921da2031d82d01de135c89c4043801600a40009153002e3ebc06d8f47029200e4024876921f600048a980171f5e036c7a381490a22203c3c083532d8100a6000915301b6104c20784170812453489f915f228e01a41f790fb002e3ebc1a281d52135) (ReplayFast.packedGroup 6 0x2dec32183ea81a303847cc8f9d09ca3e5a053d6bf0ea60244623850b0ea22e046168103281a21643e4930902f6029a05cc08706c9029e3a98a7e810f01343a98419276a05ec0688087014e037c05c40a7809a4ed43a98419148a0bbc4cf80a70d320cac13840a7a8ae593a043c04d08324ba420c875306de01340bd80d1014e0c1419c80e9133e5bdc1bf9303276a620c103840103b6021c168973d046a20d48328a4481d3620c97493670ace1d842ab80911811034602680a702f60c1420c80d101be0cf497496c526bd037e049945725d2033a06bc30516e50346053817b060a01343a9841901a24dfc5b940d1a76a399405c98832dee081c06f8385065636f4b9e84472c9d02e612e86672f6a0b0a053c753009a05ec04b8419014e183430992e6814f4ed4177924106520ccc05380b90f7a047485440b9857e593c732807923d5029e177899f148a20a204bc04d276a1d4c12e86672e7607bc0fa93030cce3edc10b8f00810f1d4c2a68091097629c203bc305328d01361ce87410e861d4c20c808706f602e44cf80d1009a0d944b79591129d01361c0837b07360d04026809700ee0b44a62942d014e5e42068c419073a021c3a987430e8202e44cf839b07020dec1b780d101ae515cb27833501b5035e04b82d109560302068c2ef06ca25bc82990a71462302205cc37b073a0e6c06880b92b925a1c25380b3023a0ef205cc37b07060e741cd80e901e64dfca6491eb119a0b44a16820d01ae02cc05c40f386f60e6c06f80f306820132079ce65119a0832074c38106f60e0c1ce839b05364fdc16880d701be0d0402680b31cca5314a169791041a029e053836681bf0bbc08e8a9281a30344731803fa53e4fdc8f5803f01b50346ae480d101b60a6c16840d785123f9a060c7530ea22a0c5408a7f147e1b343248346810f1d4c1cd839d2ebe021cb1b93d3083256641bd80df2ca208341dd80b9823a429a043c39d2c6e4f4c3a082a505520dec4664077860a0e1c04b80df01663f9c168404d87360d94a2b968f070e5284026406388361dd2010c2110041012e0d291f0805b00b40258d5080ab02442014051873e0e7436683570dd2014402a8b0f0a7e639ca8e405586ae1b3407486f080a30d5c3669303073a0e7c126859f161d007e00f800080534d6c07983db01a5007e0bd84cb003e12f42b38547098a1a2434a867d054a0bdcb7b835907a622cc9208cd9171d007e014834b0e82014400f840280a30c146598077328d00a618282a50456136495e83590d1214840944025860a0a942358029022a0094028830d2dd661dc0f880f9078e5282028c08700524dcc18281152482009400f860b013601444668339021207c422f83a9035e035c0f5878712da647a028d57b06d500a60128305010e05ec028802906720814ad38245317500a6043817b00a2007c08a802523d6018c92083a911de0c1415280b919b20b0402a80a72b4e00a2028c115061a0c149208025003e23bc1d491eb047a018c0d380c100a20812043c1152482007c33e868f09aa021cba481af01ae22ca043c1150d121a5433e830524820094043820901822e3a08ac17b0c26009400f8707017f003c8e34025804a0002031c09306c61402028d241054a0abc0e7921131021bec0fd832108bd009603c801f060a0a9433e86950d1e1a24031816702c20cfc01280bf09aa0f2c06b9749019e0b040e7921100a2500a06bc78727da035a05fc16100fe095c12f825d17fe4ff49f683e6804b018c1828167067e058425c86890cfa007c130817d070a0092031c6890d1e19f400f8305054a233419c815d0246018c26280bf284200940e884d501af124428040258d121a3c33e807f004a078cc3993fc817f1a2434786950cfa01fc05985012c324ff466c803127da599a00fc3051d7e05a4104830502d202fc00f854d1e1e09145d4401f81ae15040bd92410a9e658c0688115003e3f9c2a68ccf013104560bd904f01af0c140608169017e05ec32e825d058212f42b340c1846e08cc19c40bf865e029e1208cac805b00b46a8409f82d64f4cad39637046e0e64a7782bc80db0e4c000404b80e627d2023c32d2f160962021d6cf087a14a431a9363258e15c425b84772dee023408b83d1053a0b5443b825b2b9100de19d88cd0182045431584b4803702fc1b08441039e4b42005c09513950026b8d85dd0d1618ac02c8042800b0254ba29637039201b400280090a5603f404a97451ae6027c0564009825a001404a81c92e8a58dc036800b2dde00240008ab3221100260048001156645f2004c0ef003600041c88ab306fe3b34000839701fa45b4006822d01de001c07e84851ea6054c0048779082615148b94009806e035c97c81370cd62ebc0049162803700045598e2880133f8c2c1863705210016096801b012a05240e480fd2e8a58dc0368005001208749df8e1e801302540c48f3d277e3d22002c04b003602542a585510292072407780d72e8a58dc036800b2dde05140028189089e05440048f3f277e3d2a004c037090a011c0ad84132d1a2024401822d044608a43b78f171e22029c1319560800b012c04a96ef00165d14b1b806d0392035c0778149003605142a880091b5236d40ad8da7045a011c04a800509ba07b46d693bf1b5500162098485008e050c6d0819909ce001445493708013)) (q (ReplayFast.packedGroup 6 0xe404e80a901a207fc06fce77057e112c78581951b9103468f38175012a0a940c18281280219ac2ef99552b263712054c4190a4e1384caa84ad062a5814b8b80a92eba02540ff409d8136182c0bd841901a2027453584ad062a3f047ae9717015e109c17b95a306aa446a068c17b0832149c06084ad0b8a29ac69580d916e903060bd83152c0a5c5c05782f701ee568c054814b07163f62054c119030a3bd201cc0a7000610648f380a52dee00b4123854d2bbe00e40bd8c0b150212b429b91ad32a206147af409d9cee0afc06d403999c62ee2016c4d329361404b3382d080075b3c20195df000602c47f388d9048d000e2018517014a5b3c2ad852b0a3e000cb0299432e2e023405781111346577ca2b802d108e0002016c07b0cd61374a2b80d1029a606c06583c907da23ec63382f503ae1e4401c80491ad64b0c2e48d391e25000e2018247014a0274016817b02f206442ad851f0a56100caef85190a2e5b3c04a80071c9635e40338d910cd613741c980d13036032c1e4838d000612b424280a91dd5000e6bc8539103620743c787f70006030425840d1a79607dc12a8b651b11032ec0d83c90bbd03066bc8dcf12a2569cc0d814d13ca2384726402d818202740bd84032bbe19acb6781b13072497401640c1813a05ec0bc81750ab614ac29284032bbe19acb67810b0196025406081b124b9032e4f999a9288e28ba060c2a5139a0c1c6b0409d813a6344914855b0a3e14ac20195df014a19acb6784dd0182032c22d8ecb2d0e0ea417c8bae8197024c26982b507e213d424e835904b210941c88dda818311f46c884a1022258644cf8d791c96071c29c840d103620743c787f712be12c204ec55b0a3e14ac20195df0a32145c05296cf09a6027498c86f930724e9406a850907f65e2c1bd80670131027603995df0cd6134c03380b9013a024c9af80d51b9e3f8c17c866304ea14546a08047021902e60338d7902220c2c58a84ad1721029633580a500d6106403240a7ad9e02b2052c66b010f5b3c04391c723ce05ec30581af1f9200b404381af238e004409d96cf09a60254192969d05a23f9c04bd4c71c45021e292852b083202c40bd851f002206b40d780bf30724c74759842317163ce4867407380e602b2035d6cf23ce0044a64886323d5019600894c90805018e10c8e5680bf5d74005405d809a0702028c6cd05fe0d5c37484af31d2639c3e587e310b60d241d783ad2d5e039c11784170b69013602687530ea20144031805d17762edc1ef83572a1a2b1403283a12606017a032c2a706e602b202ec06300a21d4c3a8835700ba5c8c541405d85fe1ba41ab86cd095e63a4c7387cb0fc6216c02e9517075a0ebcb57822f01ce105c3b498cb12a9018e026875308321d446238bb9189a0bfc30d80651672018c37c91c709a60c94178939a80cb3a8c620865f0dee326a031c753188e1d44626861b009a2ee417f8051150210640318a0b03724e6c65d86d305e22ba461c91e506e6092a031c051150230bc0268bb9181614cc0838a0a80a301343a9805100c6311c5dc8c411d462ce4c0c81bf1415018e02887530ea2042c0268063303201945dd8bb7174a2ed42248bb080cb01340319819037e1d4c3a88065049a2832032c1b31891018e028804d0ea61d4402f806301963122031c24d04d1017e5db813d161d01463a9875102160134981865f0dee0e7c035806317762edc1ef8b0f00be0b4c30d818d30620d5c374952b16ce5eb4028406380ca13743a88753009a197c37b9303073e01ac031824d166e25644aa82ce80cb1d443a9804d0cbe1bdc981839f00d606fc506806513ad01ae6238bb9189a326c59c4065895e0934616406398922eecbd88b3a80bf2edc5878ac50c360b4ccc08249042607f4437404d82f6018c106804d08324ba402693b500ca017c031834f06de1d4c20c9883012e01ac177808701220b44255876101820bbc54980ed0a662a9a043cc0920d901ae02f8097009a1064b7b820702fa01acc4193b500c61d4c33382c7010e082cb9785570122245a04bc419009a018c1a7836f0ea603a2032c04d0832037a02fc01102f6594c20c804d00c60d3c2a993030ea61544b7b9745014a4ed4b9b8097017258dc7778219160a179c17083fb2ca20c4403280a7137616441a7805f20c600e40a981891b2622b46b492c30f0a39ca053c04d00c6154c2a884190ea64c0cba296370bce5bdc05293b52e6e594404b80b91dde0fec10c834f05c22c1403280a705762b1c83140a7916e0472032c0a70b220d3c02f90630072054c6c988ad101201942278817193e37dcb1890c8814f0d5c5964097860a018c1a788c52ca6025c19e40a5841a018e0bd806301c20a94052804d276a15442a984190ea258dc05393d32e1a025cb298488814f231498196f72e8a58dc05c83fb27a6086428084bb014e034459440e180c60044031836502f601342a885530ea610643a88215260606dcb7b974501720fec28080d1097630645bb94c3182902e698195ff1f1d029e1fd850101a212ec8478c12810f199c92c4063810e564402680630172106405381911cca037ec41929e814f013405c817b0832267c3de894f28c61f4c442406380c6013420c817b25d20352031d6bf04621d4c02693032d7e02e40438751014e0b44255806301a230ac6168c31185e) (q (ReplayFast.packedGroup 6 0x76a004c0070a8e15342a991e72dee00b4004806b0eaa02fc9bf810f0136182c3098605009a12d400c802501ae0dec00d803f133e283c4dd88e713ed006601f804d133e283c4e5813114190026b6780070a8e3f9c2a6855323ce5bdc01681af035a05ec269810f04d602fc04d804d000600243aa869512d210ac00c8365041a0e4487640198c26060c17681e9206e076c1c981d8801305ec04b8d50800f5b3c269800700b2013420c91c702f60c7c0ba80190012145c28c85511bea577c1238095064a007437d969d00ce581414540678c1606d41d182e51ede1794810400980b200643aa800708320c7c0bd91e705a200440e28009034a5164a3594a720b2651c10690ec8033001c02c817b009a000c00c405980060164168855b0a16149429580670df264dc03a406780b2156c295800700f605ec033807b2d9e001ca9180590ab60b4428b852b02f6577c04181790746091c813925d001a02bc1d594572211020e175806c80f701642ad852b0a4a0b44285800300eb311c03a8c4880b3001c0d2952329de5b3ca43819109ba0162033cf0700d901668be916d1d9a38a407284850112528a003c007002200cea6482d0800f134c0038033259e479421e841924520e941d4843f070605f40bf866908f6116c21681cb0572076c02c82d10a0a161c36f4059800e134c01991e5083248a41d4847b15fe19a49c798d100ce58dc2024033800e016401980672e8a0022033c003188e019c1d283a90382027c03d406798521514c3740338006016400384d305a2019c01986f930ca0cb41b7836500f7245c246406f86f60002033c50b0006311c374804d0a861d5c0e091c70242302430293bf275e1cc443d89170d964f9a02cc0072d9e54841d283a900b20b4428b851905ca019c2a191c700464084aef93bf28ba23340ce971701b6267c1068c7e80cf54841d482d10a2e146417283a5070623bcb67855b1e0e1a7434f852b2e2e18ac051843f02fe1b7c23a80cf280201ec2024059800e5484ba2800900674efc000400989a6152c2a896f705ad001e02c8007000631d40048c471f360d5c60491048013001c0048067238e182c30296f709a65d14b1b82d70066154434e403380660b5a033c4d30a961514ba2963729360b5c9e98031042e395a004c4d30012479202cc04d3071002600180070a961514ba2963709a6526c9e980592ca6019c0044059988e179c02c400999ee059432d86310a0e00242024067800e594cb1b93d309a6526c0eb8e56800f000c1688519000e532cad3824528ae01bc03391c723ce620c8109359188e1e9c0c9406f85a2532c12285192b4e000c03791c7204229fa037c2d100061494295854330721a7c8be8a9f1812338454e400785a25b3c003854300de267c02280010e12577c92e406f85a2001c033c543050d00e67ca8fff032a4412003d8830ab60b4400387572d9e471c6fa809b0a32145caef803900ce01bc041896f110a1ef4175955e810739dc15f8e2280df08343e94067841a43f4881870b21fd00e68e3809b2dee005416895df067a5b3c1bb80391c46091a01cc2852e2d001e00181210eaa311c1368c09122e4412001c0070a32145c33580030c0a471c05884190a565b3c01c80672bbe181c302860131a25a44b21849f05f2177c049843b09ea34fc2bc83c307d204340bd801480cf19ac0018605238e02c400385452d9e029401c806f2bbe146428b860108324ad42958607048e019c041808d1a7e15f42bc857b013a2594244409d89a609d41e484930729023636f85df2722032ca0082750b6e02541fa80148107024c0bc80b880df5c5c04680af0c6e3f8a01cc0030c0a471c30084192d9e00e4b8b8279000100e60018605000e471c28c851701621064052803900de000c30280072bbe471c2a2860108324ad4058852b014a5b3c12380670916020c76780b881073b3c9b3406fad222bfc078818700de395a01cc0030c0a001caef91c70a8a10640588dcf048d001e00186010c0a471c20c80b10a56181c05296cf09a61374a4d85030a0251640079619290e594c01c8007013a319c0248082813b23140d18aff056206a472b4007aca6521c2809619163a19ac26e80070106027469f996f2e8d020e2088daf001a319c07186bb029e02b43b4822f192500e6b2994870c024ad430386050cd6107c2f3937704de47645b48cdb047e003469f81db021a05ec0be817f0396595c0d38d2514ea11bc16689252109000e052866b2d9e134c00194870072020ca4d8b1d0a06140403980b12c325cc45b4809d815a564c6494083810600e4b678003290e029426e85452bbe153c8f3965723623b948df8fcd090a066464a408380725b3c0019487014a1494b7b813500e6153c0b14073adee479c269949b0a02599c2aa4039ad9e000ca4380a50cd6134c02684190aa2154c8e391e729362c74280961923f65cc46a396530102020c039866b007202b404e87171232564c8d7844d23250276c8087572eba001201cc0ad2b2638b47b081891c79000e05296cf09ba000c0268419238e479cb7b860b013600b4aef854d1bea091c01c809d015a303c25680c118d5027620c804d013a2fac2568b8b02f6037c53b409d862a3f048d690411eba58146978e330a7500e6001841923ce0294b7b802d048e471cb678df50a9a577c04d84dd014e) (ReplayFast.packedGroup 6 0x13e02680008093000c0364035800617b40854025854a013c9da401389a609aa005c365015a083402c4003a432009402480030a56002cc6380132dee04d4056807d006a0e3c02e805f08a2079c8bc405f86f638a202ec37b22c50166706912b08a2443a024c0490049012e46f97812219012600580030a5602d40cf8a08807f001c5ef400b8026000c295800b0c761ca435c91e5007d01060038a02807f18ec397838b006a02d405689cb140a222c4478a0b13ae04040ef4025800614ac05a8a0e8027000cc55400ba6da000e0268755001600945e780250026002c20c804d0236000c01f8aed150a2ef4a5c8465170d00fe012800b009a0254bae8acc8007002c08d80250006002c0268a850016046c012804d2f3a2ef2012c01300161d54026811b004a0e2c1c4809518962e1c05b8aed150a0d74a0e82d9037230f41d987e7106e1edc30f80a12ef2099c2fc8342804b002c0098419009a397c0128141007e5d741828c3d015a0c4c576403f809a002c01281410832397c0098c3d170e0bcc2e3941d15da18ec12b8d452bb2303c04781dd0249009600581208027002c0268c4e8017002c3aa8c470026018400987550016311c00e8a810372001c37798fd2caa2bc200ec00704a1004e0058755083252e462386ef00260e2c0628095150206e493188810ebe08341d74013800e002c31d8d451416106400594b91706025454081b903563c32005c7550832004c00e800b297218ec012835d06ca001c6a28a09012a2a1c87a9591129632fa012c7550832002ca5c801d1701002e00e87550832004c005804d00ba2b24012803f157653f48f8403f8dc6002c00e87550832004c02e8025155a612c43d8d111cbe2b8c36783bf0f9a1b8c387896b02ee138c0038aee804b397c57185610dc61c3c1ab944f15ee009455d82fb007e16e4c7b889510b2472c3e492d324be1f048ea865109d6080c56e928d15dd00fe02c82fb06ae513c57b86cf0dc61c3c3e6882712d61f048ea940d09c6214a012cac91cbe2b8c1ab944f15ee198c14c86cf11aa1b8c69583052e9201ec30b8a3915de30241f081332caa554c43d88c302b206f428687cd0b9e0c0200ec05d0832004c72f801d297218ec012863b04ae508c4c3887b0f8e52e431d8e5f028257640ee831b16f900964eb8095004a2dac06c8a5c804b5c2c58782532845007620c80131cbe002c571803f0832004c72f800b15c6171c13e86e3130e21ec17e8ac48027002c20c872300265d74695805d1589000e00181be802701340e08013012a1c7c0058755083200744ee905f1369007600980950e461c7c0058419003a417c4d6820d2d8621ec42a93c315c5007600980950e461c7c005801d00be2ad200ed6c310f60d7442a93c313b5004e391871f009a00740098365074a017401286d106ba1914371870f2d860becaf283dd10f6215469e888313164c3416e82db278601240a784e3123a6322012c1e106ae5b0c1f289c680271d54012805d14be302400989dc803b1c8c38f800b0eaa10641b7905f0082007401f8ae280832aec4da8071147100fea7f81e510a9007600e803f2d86093c4d6403f86ae5b0c43d888127861d7cb558a32803b2aec4da8a39122e4f0c3f296aa80171d5402e88ff0082007438f87230712002c48b803f0096019c035404b80ce272a01fc04b007e01ae0358a50807f00fc54880719812004a025c9cb142e00fe038803f0f89002e04a800b30c226ec02587c7278601c450b404b8dc61f9443d977724be0b2492d81f8803b010447f805d04c61d5420c804d1cbe01cc1528d2b2a6a180400e807b02f647c402586cf1a56185c18286e3075230249d795531186105c2e78a7f275e22043af887b0f9a0a641ab85970dc65aac508889700e901ee37d971f116501d609996550a1e04aa025ce5f00962a441f0835711021d7c041404b9cbe098c025974905de2d2cb8b807b142d00763aa8419008201cc72f88ff0dc601d4632801d06ae192c94786a9110212543af8b4b2e922a44041d6ab142d01d61ab87550832010403982a52a6a23fc131944f00ea012cba482ef16a2287cb8b807b85961a6203ac755054a54d45fc841923e2098c02683a9152a287cb8b80a1037237fc04f8dd2803b1d5420c804100e634ac30b8e5f11fe1b8c632835727464a3c43e887b11021efc3af845506325d2454896ab003901ce3aa88ff00820174131817b14fe2e0460480131f8901ae0dc8c09197d019e9e1805990f60f82020c75511fe01340c7403fa3960f82016c35123c9009602e8b6c803b285caba82fc803701343ab4019950a2cd45404009870e0002003c0032d9e001c004801d0162479cc37817b1fce05d400c98cd003601cc6a881270a9e236200dc019010e007200cc007003a02c48e3831f02f6002426980190342030c0d784031ab60c9404a82468033132c26691c70c16184c30296f723ce134c03985190412006c00c86c108ae599c284401d800e02c400480072d9e471cc37935b00ca3f9c039854f2bbe00741d280db01310076004806500e6001c2a785172d9e479c00e829516c2133a00ec00900ca01ccaef80070a9e146428b96f7238e026c00a91e709a61334104801b004600741758ed1071e000200ec6053176115c1e783308037182c3098019317601046d8401986e23f0c11d85b10d82)))) (q (q (ReplayFast.packedGroup 6 0x7e01180dc8013095c1c392410012006c059801f00da035406093ad004a05ec15f807d01ba02fc01e805b041e169c030407d84ae0e1c065924080db002400d8387014a02a402d807d2996577c466405b84ae0e1c920805b075100ae849802a80d702cc069802901b1017e00d820d08a500fe01f816b0e0e069401fc03f016215640b791e72d3100fe00d80a680430dec00f4005a4460fcc010400181c602f404a804100be0004acc80912f1601acba2800502be01b4a43803f171901b60e6800301ae01b48f2949e80db1afc976806d0749035e06b80e503323bc40c48dbe81cb394c0c48d9481af453c70b91431e823af46b38fa8817b038c035821e811f001c9d283fc80c7035c0898661017900ee001808f171a00ea009c0c9021e004a000c0e300820244bc5806b2e8a001402f814702be0394021948707a6018c2a9800080c711f489b913522663e8c707913109ce018a072c06b0082038c048800502be000cb2b81f281c701ac048800301c62e6415f8e6281c70d94020806b08e202440849907240601ac731800280f7641c9ad808e80bf05b40024019941e04bc03d400381c62964037805f1502006400140e3933e017c0728c35150a038c51b80e501ce0dcc04f40e780be04bc02f82ff0be9039602f86cd1501038e02f8a810d9a51ea030c2df00c1000e0018060804f009c03040e18cd65d7a00fc01f00c100de01b8060805300a403040d381a6018206fd81100c1016e02d806081bb078c0304085810a018206dc16500c10366783806081af05cc03040d5b0ee0182068cf8900c1033e22c8060819b336403040cb91de0182062d52100c1030e6c1806081835bac03040bfad16018205ec66b0bcd006e335801a81731a0c03040b78cb6018205ac65900c102ce3188060815f18bc03040ab8c560182054c2e300c1029e25e8060814b0ba403040738cd601ca051c69f00c102560d180f4811f136c075404f809a30ca007c04f001d021612d80fe80db0134435406981ca02f2031c0e5081500ae0c8802a80c3023c6238007185a01842578bb680c3282400e801b188e00041ab8007185a29fc099837b0145010e294804302e1014657f80b2809f01340424045a202104c87f403f822e4d8a01dc2250075009e07e80fb01de05ca001c027009a2a1402f899f000629ac00380270cd600fc2f886270c4a188451b8045079a02b2001c007004e19ac32d843d06b6267c20c96f71c8a0d6400191130c2e017c366871500d90116371804511021d7c43e87fd00da29e453d8a3f26e6293c03498fa808b49d4c258a40807f29ac366804d2496219c8e5818b1509009e003805f004e2a0401f8a6b14f201445428045326e018402783a105c60252028c6cd088a000cc4c403f800e2a0402f86cd004e111425e8165133e000c318811f0e6e06dc4388795239228da013c05f1502009c01f98f1150900fe0138a69326e013c0288b96804f19ac01f81650c5e009a01fc06314d6029443391cb007d029603180032865018e535862f098a5b3cc07977d291e018a050c27b067902660cd8fb280db29fc05280cd00da026453c406d8ca225f4b25812f0c4e29f421b806d01410296066836f181229e42988099813221e43ad998101420d6c5354099b0960264292812f147e29f453597f71c890266a19886d104e49d4366991b281a29ac0db850b097a0b4203ec387013201f2050ca37014206e44d940a1946e0284003965515c102865768095812a027e007806f809a01bc0224095809a027c0244091812a010202ec05d00010216027886a80fb0b44201801f003501d60df804180fa282c02089d7018a0214ccc931900e902160268a0e80eb12bc50140418082021402680451376275c26e83a1006a4e9403a408593ae352c4dd98b513ad01d6257808480c74e74211400f8742003a02cc04d07ed011602692eb001f0134c1c800f0e92011495387470142018c0df8a0313f627744dd9967143d003e1a5804d3072018c007807500b2029409f400f80b20134050800f0a8a03543da4063809a60e43a380630e9201140df81391375018e0488063014b5d7c0304091809a60e402a4063809a60e4048800f00b30134762400f809a02840c880590e8e60e4058800f0e920114bc584012ebe3bfc211821b05ce2c9a02cc059287e003a027c04506f6013a022c04d25820114031836528ae4ed4bb640638dee01143f8817b009a019472b404582f6013437b86f9014a0114a20963700c50296026800d014205ec06a86f906ca515caa493b5254e48840888a4481474424aa48fb881430134b00409f809a4b0201fd275007d027602687448137026c7e38fbb1f95026e04d91b909da466a04dcfbb233d02660d293b480a7066402940038006052a04bc00301b9023e0018c48811b000c055408980062aca043c0030911006e001801a8107000c1c9407d8006283203dc00318a101d60018a9c80e7000c31f407180061b7a036c65703c501ae001839080cf01349d2406195020134006806114fe019c98c82d3147d019e001806114fe2a0c026800d14f20b4c51f84af25822962030c00315062a040308a592a4212bc53c4061809a4af437092c1274a003432c95210d9a29e453e8a3f06ae193c1658a370c6262a492385b914d60f8ca97405f80062a0a02ec003072d0166943943f0abd) (ReplayFast.packedGroup 5 0x1c005400f8002002400d805c80170074002800b0ace34dc168400b801e004400e800b0005004602680548017002c0088191277e002c731400f8016007400180110016398c0c8801f277d0036046837b01b20e9a005c01d253d001600e800f004e006c002801d0752009c002801d000e0094070800d0192594c4628003087a58dcba2800b0162026414f802f001200ea005c063175d0016003801d0086000c21e929f005a001423d91ff022202c425f8fe72c32594c005922122120d5c3bc8a0a8017594c0588fe7007e0e949df88cd001500160168007003a010c0138093018e00140148361087a0e949df800900ba01cc45981ef0b1211cc05d8727008d0016063801d057e024c0168007253e010c0018027087a0a1cb299221000a116c058807b2dee04d4004842d002a02ec0058d8700e50016b1b80c724425d140498031001205f412e8afb000a435a018c09300025e2c0248183328e10cc19e402d8036009e00e8007004e030c0198079270a00b427f80b9010200c406783fd042257d435f841923c900b601380c301261064b7b802c8067009c06180cf014e1064a7791e70782155a013c0a7003a00d4168802703920074019805d003a00cc053803505a2594c0b580db0156001c06480b700fe00e401b837b019e010cb0c8071010e033472b40398002020c01b4035803a001c06780a700720f040b6855a803b007401a40398186001c8499385014e033c049851d01b602ac845807100720acc2a2800300ae0a1a01cc0a301a216941f980150455006600c809b009d00d60bd8040806702cc06d400f803e01bc0268067001e016491497452f160ff476a80b108b500ae02580ac803f02d4026809d018a01bc9d286c1003e100c8459093299600cc04f95df1dfe5e2c000821732160cec067808326be00aa019c06f018a01d200fc0c50066094400f403380de5e2cb29809f016a0274360804d274a3bfcb1b97450002085c0479947019e020cb2b802b815262fa008c011032500a615b95f080473ed48b5916122ca053c1db84e92ce5007e0378040802f002402e400f809a00d4007401180a639a40cb8f78801305ec00f800906ca083401580030046004415f8017007203bc0e4814702da3e54796805f1c020414059806b00521064b2b90ff008a440c23e8068802f00ac004820d06ca007c008801700be02cc01480328023000c0ab80112efe3ab2011c0032406566401c401f803e06c4011401f82f60024044806f075200f400d80850196007a01ec00300120d94106802b0046019475c81991f4100ae004820d06ca43dc0449104804b000c20193dd0055008e1bd82bf00a1)) (q (ReplayFast.packedGroup 3 0x46007800b002202bc9b180df2e6a136cb28800903010046002800b2e8a5bdc007801f07a6005477f800700260fe400d96570aa200641d28010802b002ca4397452dee0f4c00a977b041a00aa00ac00b2e8a001c00a801b8116155200ac0052dee002cba2800707f203241e996532cae003c00f8551003200441bd80768023000c04c8097004645c2007c01102f6001c005800500065104b2b800f00363a7a007c01107020dec005800f2ca6651a008c0050016001c02081bf2cae5104001801b1d3e002c0038041037e58dc9e9801b00923bfc002965700020e941d0922b31b64e9410b98bf0d82594c05099468017) (q (ReplayFast.packedGroup 1 0x14b2b80b10832001c0648e9f041e1b0400699468003005c0004009803a003c00580052c6e5d14b2b80110aa624ac001801f1d3e0e94004802100b9) (ReplayFast.packedGroup 0 0x484190002002c007801f003a000c004851d2ca6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33656 : (runProg 6 (evenMask 217) (s33656,get4 s33656 0) p33656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h42 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33656 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,Z7438,(R u1 Z4 1)⟩,⟨Z916,(R Z4858 u78 78),Z916,Z916⟩,⟨Z1817,(R Z5706 u124 124),Z1817,Z1817⟩,⟨(R u117 Z2737 117),(R Z6830 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3886,(R Z7535 u31 31),(R u68 Z172 68)⟩,⟨Z1117,(R (R (R Z5018 u42 42) u106 106) u124 124),Z1117,Z1117⟩,⟨Z1982,Z5954,Z1982,Z1982⟩,⟨Z2895,Z6941,Z2895,Z2895⟩⟩,⟨⟨Z384,(R (R Z4274 u42 42) u106 106),(R Z7700 u31 31),Z384⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5190 u124 124),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2237 u111 111),Z6342,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3073 u64 64),Z7071,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4620,Z7797,(R (R u77 Z646 77) u78 78)⟩,⟨(R u77 Z1485 77),(R (R Z5378 u42 42) u106 106),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2601,(R Z6678 u111 111),Z2601,Z2601⟩,⟨Z3413,(R Z7199 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R Z7457 u31 31),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R (R Z4895 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z5745,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),(R Z6851 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z248,Z4076,(R (R Z7604 u31 31) u64 64),Z248⟩,⟨(R Z1151 u31 31),(R Z5054 u124 124),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2025 u111 111),(R Z6026 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2911,Z6975,Z2911,Z2911⟩⟩,⟨⟨(R Z466 u42 42),Z4406,(R Z7722 u64 64),(R Z466 u42 42)⟩,⟨Z1316,Z5249,Z1316,Z1316⟩,⟨(R u109 (R u77 Z2339 77) 109),Z6442,(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨Z3198,(R Z7109 u31 31),Z3198,Z3198⟩⟩,⟨⟨(R u77 Z732 77),(R Z4742 u78 78),Z7828,(R u77 Z732 77)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5530,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2645,Z6731,Z2645,Z2645⟩,⟨Z3471,(R Z7247 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3809,Z7475,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4928,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2806,Z6874,Z2806,Z2806⟩⟩,⟨⟨Z304,Z4122,(R (R Z7651 u30 30) u64 64),Z304⟩,⟨Z1178,Z5103,Z1178,Z1178⟩,⟨(R u112 Z2067 112),Z6122,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2938 121),(R Z6999 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4544 u124 124),(R Z7749 u30 30),(R Z543 u91 91)⟩,⟨Z1340,Z5281,Z1340,Z1340⟩,⟨(R u112 Z2491 112),Z6502,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3244,(R Z7133 u30 30),Z3244,Z3244⟩⟩,⟨⟨(R u32 Z772 32),(R Z4780 u78 78),(R Z7851 u64 64),(R u32 Z772 32)⟩,⟨(R u65 Z1700 65),Z5555,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R Z6755 u31 31),Z2671,Z2671⟩,⟨Z3547,Z7279,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3862,Z7501,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4976 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R Z5815 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2844 117),Z6904,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4198,(R Z7677 u64 64),(R u4 Z345 4)⟩,⟨Z1209,(R (R Z5148 u42 42) u106 106),Z1209,Z1209⟩,⟨Z2191,Z6210,Z2191,Z2191⟩,⟨Z2999,(R Z7031 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4579 u42 42) u106 106) u124 124),(R (R Z7773 u31 31) u111 111),(R u68 Z580 68)⟩,⟨(R u32 Z1413 32),Z5312,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6606,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,Z7161,Z3341,Z3341⟩⟩,⟨⟨Z882,(R Z4824 u78 78),Z882,Z882⟩,⟨Z1776,(R (R Z5666 u42 42) u106 106),Z1776,Z1776⟩,⟨(R Z2714 u124 124),(R Z6792 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3614,(R Z7414 u31 31),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,Z7442,(R u1 Z12 1)⟩,⟨Z940,(R (R (R Z4864 u42 42) u78 78) u106 106),Z940,Z940⟩,⟨(R u4 Z1827 4),(R (R Z5713 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z6836 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3987 u78 78),Z7567,(R u1 Z176 1)⟩,⟨Z1121,(R Z5026 u124 124),Z1121,Z1121⟩,⟨Z1998,Z5974,Z1998,Z1998⟩,⟨Z2899,(R Z6945 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4302 u124 124),(R (R Z7704 u31 31) u64 64),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1271 121),Z5207,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u111 111),(R Z6362 u30 30),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3077 u64 64),Z7077,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z670,Z4686,Z7803,Z670⟩,⟨Z1533,(R Z5387 u124 124),Z1533,Z1533⟩,⟨Z2605,(R Z6698 u64 64),Z2605,Z2605⟩,⟨Z3420,(R Z7226 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7461,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z4900 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),(R (R Z5755 u42 42) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),(R (R Z6855 u31 31) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z264,Z4085,(R Z7634 u31 31),Z264⟩,⟨Z1156,(R (R Z5063 u42 42) u106 106),Z1156,Z1156⟩,⟨(R Z2029 u111 111),Z6054,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2918 57),(R Z6981 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4416,Z7728,(R Z490 u106 106)⟩,⟨Z1325,Z5259,Z1325,Z1325⟩,⟨(R u112 (R u109 Z2376 109) 112),(R Z6458 u31 31),(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨(R Z3205 u125 125),(R Z7117 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z737,(R (R Z4748 u78 78) u124 124),Z7835,Z737⟩,⟨(R (R Z1604 u91 91) u96 96),Z5536,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2649,Z6737,Z2649,Z2649⟩,⟨Z3495,(R Z7253 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,(R Z7480 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4935,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1933,(R (R Z5784 u42 42) u106 106),Z1933,Z1933⟩,⟨(R u53 Z2810 53),(R Z6880 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z322,Z4144,(R Z7658 u31 31),Z322⟩,⟨Z1182,Z5111,Z1182,Z1182⟩,⟨Z2072,Z6142,Z2072,Z2072⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7005 u31 31),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4554 u42 42) u106 106),(R Z7755 u30 30),(R u4 Z548 4)⟩,⟨(R (R u27 Z1364 27) u31 31),Z5298,(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨(R u112 Z2495 112),Z6526,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7139 u31 31),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4787 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1734 u42 42),(R Z5574 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2678,Z6760,Z2678,Z2678⟩,⟨Z3572,(R Z7284 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,Z7510,(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),Z5001,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,Z5855,Z1966,Z1966⟩,⟨(R u117 Z2848 117),(R Z6908 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4216 u42 42) u106 106),(R (R Z7686 u64 64) u111 111),(R u4 Z352 4)⟩,⟨Z1221,(R (R (R Z5154 u42 42) u106 106) u124 124),Z1221,Z1221⟩,⟨Z2198,(R Z6230 u64 64),Z2198,Z2198⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7035 u64 64) u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4583 u42 42) u106 106),(R Z7783 u31 31),(R u68 Z587 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5331,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,(R Z7167 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z892,(R Z4840 u78 78),Z892,Z892⟩,⟨Z1789,(R (R Z5670 u42 42) u106 106),Z1789,Z1789⟩,⟨(R Z2718 u124 124),(R Z6809 u31 31),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3619,Z7423,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R Z7447 u30 30),(R u1 Z16 1)⟩,⟨Z956,(R Z4872 u78 78),Z956,Z956⟩,⟨(R u4 Z1834 4),Z5719,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R Z6840 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4012 u42 42) u78 78) u106 106),Z7580,(R u65 Z208 65)⟩,⟨Z1125,Z5043,Z1125,Z1125⟩,⟨Z2004,(R Z5990 u30 30),Z2004,Z2004⟩,⟨Z2903,(R Z6961 u30 30),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z427 65),Z4374,Z7712,(R u65 Z427 65)⟩,⟨Z1288,Z5226,Z1288,Z1288⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6398 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7083,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z705,Z4708,Z7810,Z705⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5416 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2609,Z6716,Z2609,Z2609⟩,⟨Z3427,(R Z7237 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R Z7465 u111 111),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4904,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R (R Z5759 u42 42) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2783 117),Z6863,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z277,Z4104,(R Z7640 u111 111),Z277⟩,⟨Z1161,Z5071,Z1161,Z1161⟩,⟨(R Z2052 u48 48),Z6074,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2927 57),Z6986,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u27 Z505 27),(R Z4502 u124 124),(R (R Z7733 u30 30) u31 31),(R u27 Z505 27)⟩,⟨Z1330,(R (R Z5268 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2418,Z6471,Z2418,Z2418⟩,⟨(R Z3209 u125 125),Z7124,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u77 Z745 77),(R Z4756 u78 78),(R Z7839 u64 64),(R u77 Z745 77)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z5542 u42 42) u106 106),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2661,Z6741,Z2661,Z2661⟩,⟨Z3505,(R Z7259 u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,Z7484,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),Z4948,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1942,(R (R Z5788 u42 42) u106 106),Z1942,Z1942⟩,⟨(R u53 Z2820 53),Z6886,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,Z4166,Z7665,Z330⟩,⟨(R u32 Z1190 32),Z5134,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R u57 Z2950 57),Z7010,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4567 u42 42) u106 106),(R (R Z7760 u30 30) u111 111),(R u4 Z557 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5303,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 Z2499 112),(R Z6538 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u112 Z3293 112),(R Z7143 u31 31),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4796 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R Z5584 u124 124),Z1750,Z1750⟩,⟨Z2683,Z6782,Z2683,Z2683⟩,⟨Z3579,(R (R Z7291 u64 64) u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,Z7516,(R u68 Z164 68)⟩,⟨Z1104,Z5008,Z1104,Z1104⟩,⟨Z1971,(R Z5860 u124 124),Z1971,Z1971⟩,⟨(R Z2881 u64 64),Z6915,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4242 u124 124),(R Z7691 u30 30),(R u68 Z366 68)⟩,⟨Z1231,(R Z5162 u124 124),Z1231,Z1231⟩,⟨Z2217,(R Z6310 u30 30),Z2217,Z2217⟩,⟨(R u57 Z3013 57),(R Z7043 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z595,(R (R Z4588 u42 42) u106 106),(R (R Z7788 u31 31) u111 111),Z595⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5353 u42 42) u106 106),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2576,(R Z6642 u111 111),Z2576,Z2576⟩,⟨Z3375,Z7188,Z3375,Z3375⟩⟩,⟨⟨Z901,(R (R Z4846 u78 78) u124 124),Z901,Z901⟩,⟨Z1802,Z5678,Z1802,Z1802⟩,⟨(R u53 Z2724 53),(R Z6820 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,Z7428,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R Z7451 u30 30),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R (R Z4891 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),Z5723,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),(R (R Z6845 u30 30) u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4034 u78 78),(R Z7595 u30 30),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1129,Z5049,Z1129,Z1129⟩,⟨Z2013,Z6006,Z2013,Z2013⟩,⟨Z2907,(R Z6970 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z440,(R (R Z4382 u42 42) u106 106),(R Z7717 u64 64),Z440⟩,⟨Z1308,Z5233,Z1308,Z1308⟩,⟨(R u112 Z2275 112),Z6418,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7097 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z723,Z4732,(R Z7822 u64 64),Z723⟩,⟨Z1593,Z5523,Z1593,Z1593⟩,⟨Z2623,Z6724,Z2623,Z2623⟩,⟨Z3462,Z7243,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3800,(R Z7471 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z4917,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R (R (R Z5776 u42 42) u106 106) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z6870,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z289,Z4114,(R Z7646 u30 30),Z289⟩,⟨Z1172,(R (R Z5078 u42 42) u106 106),Z1172,Z1172⟩,⟨Z2059,Z6094,Z2059,Z2059⟩,⟨(R u121 Z2933 121),(R Z6991 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z526,(R (R Z4516 u42 42) u106 106),(R (R (R Z7740 u30 30) u31 31) u64 64),Z526⟩,⟨Z1336,(R (R (R Z5274 u42 42) u106 106) u124 124),Z1336,Z1336⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6490 u64 64),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7128 u30 30) u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u32 Z761 32),(R Z4772 u78 78),(R Z7843 u111 111),(R u32 Z761 32)⟩,⟨(R u65 Z1689 65),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6746,Z2666,Z2666⟩,⟨Z3534,(R (R Z7264 u31 31) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3858,(R Z7488 u64 64),(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),(R (R Z4969 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,Z5810,Z1949,Z1949⟩,⟨(R u117 Z2834 117),Z6896,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4178 u124 124),(R Z7672 u64 64),(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),(R (R Z5138 u42 42) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6194 u30 30),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2977 121),(R Z7021 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4575 u42 42) u106 106),(R (R Z7765 u30 30) u64 64),(R u4 Z564 4)⟩,⟨(R u27 Z1403 27),Z5308,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z6566 u30 30) u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3319,(R Z7155 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z854 65),(R Z4817 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u106 106),Z5654,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2699,Z6787,Z2699,Z2699⟩,⟨Z3594,Z7405,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R (R Z7522 u30 30) u31 31),(R u68 Z168 68)⟩,⟨Z1110,(R (R Z5012 u42 42) u106 106),Z1110,Z1110⟩,⟨Z1975,(R Z5867 u124 124),Z1975,Z1975⟩,⟨Z2890,(R Z6936 u30 30),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z373 68),Z4252,(R Z7695 u30 30),(R u68 Z373 68)⟩,⟨Z1235,Z5185,Z1235,Z1235⟩,⟨Z2225,Z6326,Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z7049,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z4612 u124 124),(R (R Z7793 u31 31) u64 64),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1475,(R Z5370 u124 124),Z1475,Z1475⟩,⟨Z2597,(R Z6662 u111 111),Z2597,Z2597⟩,⟨Z3384,(R Z7193 u31 31),Z3384,Z3384⟩⟩,⟨⟨Z911,(R Z4850 u78 78),Z911,Z911⟩,⟨Z1813,Z5698,Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z6825,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3651,Z7432,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,Z7439,(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z4859 u42 42) u78 78) u106 106),Z917,Z917⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z6831,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3907,Z7540,(R u68 Z173 68)⟩,⟨Z1118,(R (R Z5019 u42 42) u106 106),Z1118,Z1118⟩,⟨Z1984,Z5958,Z1984,Z1984⟩,⟨Z2896,Z6942,Z2896,Z2896⟩⟩,⟨⟨Z387,(R (R Z4275 u42 42) u106 106),(R Z7701 u31 31),Z387⟩,⟨(R u57 Z1254 57),(R Z5191 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2238 u111 111),(R Z6346 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3074 u64 64),(R Z7072 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z663,Z4678,(R Z7800 u111 111),Z663⟩,⟨(R u77 Z1487 77),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2602,Z6682,Z2602,Z2602⟩,⟨Z3415,Z7200,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R (R Z7458 u31 31) u111 111),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z4896 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z5746,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R Z6852 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z249,Z4080,(R Z7620 u111 111),Z249⟩,⟨(R Z1153 u31 31),(R Z5055 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2026,Z6030,Z2026,Z2026⟩,⟨(R u57 Z2914 57),Z6976,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z469,(R Z4410 u124 124),(R Z7724 u111 111),Z469⟩,⟨Z1317,Z5254,Z1317,Z1317⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6446 u64 64),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3199,Z7112,Z3199,Z3199⟩⟩,⟨⟨(R u77 Z733 77),(R Z4745 u78 78),(R Z7829 u64 64),(R u77 Z733 77)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5531,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2646,Z6733,Z2646,Z2646⟩,⟨Z3472,(R (R Z7248 u30 30) u31 31),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,(R Z7476 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4932,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5781 u42 42) u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2807 53),(R Z6877 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z306,Z4126,(R Z7654 u31 31),Z306⟩,⟨Z1179,Z5104,Z1179,Z1179⟩,⟨Z2068,(R Z6130 u30 30),Z2068,Z2068⟩,⟨(R u121 Z2942 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4548,(R Z7750 u30 30),(R Z544 u91 91)⟩,⟨(R u27 Z1343 27),(R Z5282 u124 124),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u112 Z2492 112),Z6506,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3246,(R (R Z7134 u30 30) u111 111),Z3246,Z3246⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4781 u78 78) u124 124),(R (R Z7852 u64 64) u111 111),(R Z780 u48 48)⟩,⟨(R u65 Z1703 65),(R Z5556 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,Z6757,Z2672,Z2672⟩,⟨Z3550,Z7281,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3866,(R Z7502 u30 30),(R u4 Z157 4)⟩,⟨Z1076,(R (R Z4992 u42 42) u106 106),Z1076,Z1076⟩,⟨Z1962,Z5816,Z1962,Z1962⟩,⟨(R u117 Z2845 117),Z6905,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4206,(R Z7681 u64 64),(R u4 Z346 4)⟩,⟨Z1212,(R (R Z5151 u42 42) u106 106),Z1212,Z1212⟩,⟨Z2193,Z6214,Z2193,Z2193⟩,⟨(R u57 Z3000 57),Z7032,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4580 u42 42) u106 106) u124 124),(R (R Z7775 u31 31) u64 64),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5328,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6610,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R Z7162 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z885,(R Z4825 u78 78),Z885,Z885⟩,⟨Z1782,(R (R Z5667 u42 42) u106 106),Z1782,Z1782⟩,⟨Z2715,Z6795,Z2715,Z2715⟩,⟨Z3615,Z7417,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R Z7443 u64 64),(R u1 Z13 1)⟩,⟨Z944,(R (R (R (R Z4865 u42 42) u78 78) u106 106) u124 124),Z944,Z944⟩,⟨(R u4 Z1828 4),(R (R (R Z5714 u42 42) u106 106) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z6837,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4009 u42 42) u78 78) u106 106),Z7576,(R u65 Z202 65)⟩,⟨Z1122,Z5027,Z1122,Z1122⟩,⟨Z2000,Z5978,Z2000,Z2000⟩,⟨Z2900,Z6953,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z421 65),Z4306,Z7706,(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5223,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨(R Z3078 u64 64),(R Z7079 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z675 u13 13) u30 30),(R Z4698 u124 124),(R Z7805 u111 111),(R (R Z675 u13 13) u30 30)⟩,⟨Z1535,Z5407,Z1535,Z1535⟩,⟨Z2606,(R Z6702 u111 111),Z2606,Z2606⟩,⟨Z3422,(R Z7228 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,Z7462,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z4901 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R (R Z5756 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2780 117),Z6858,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z270,Z4088,Z7635,Z270⟩,⟨Z1157,Z5064,Z1157,Z1157⟩,⟨Z2030,Z6058,Z2030,Z2030⟩,⟨(R u57 Z2920 57),(R Z6982 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4474 u42 42) u106 106),(R Z7729 u64 64),(R (R Z491 u78 78) u106 106)⟩,⟨Z1326,Z5263,Z1326,Z1326⟩,⟨(R u112 (R u109 Z2377 109) 112),Z6462,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨(R Z3206 u125 125),(R Z7118 u30 30),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z739,(R Z4749 u78 78),(R Z7836 u64 64),Z739⟩,⟨(R u32 Z1623 32),(R Z5539 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2658,(R Z6738 u30 30),Z2658,Z2658⟩,⟨Z3498,(R (R Z7254 u30 30) u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3829,Z7481,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z4936,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1935,(R (R Z5785 u42 42) u106 106),Z1935,Z1935⟩,⟨(R u53 Z2817 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z327,(R (R Z4149 u42 42) u106 106),(R (R Z7659 u31 31) u64 64),Z327⟩,⟨(R u32 Z1184 32),Z5113,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2073 112),Z6146,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R (R Z7006 u31 31) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4555 u42 42) u106 106),(R Z7757 u30 30),(R u4 Z551 4)⟩,⟨(R (R u27 Z1366 27) u31 31),Z5299,(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨(R u112 Z2496 112),(R Z6529 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7140 u31 31),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z811,(R (R (R Z4789 u42 42) u78 78) u106 106),Z811,Z811⟩,⟨(R Z1736 u42 42),Z5575,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2679,(R Z6761 u111 111),Z2679,Z2679⟩,⟨Z3574,(R Z7287 u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R Z7511 u64 64),(R u68 Z161 68)⟩,⟨(R Z1100 u30 30),(R (R Z5002 u42 42) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1968,Z5856,Z1968,Z1968⟩,⟨Z2859,Z6910,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),Z4230,(R Z7687 u64 64),(R u4 Z353 4)⟩,⟨Z1224,(R (R Z5155 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2202,Z6298,Z2202,Z2202⟩,⟨(R u57 Z3010 57),(R Z7036 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4585 u42 42) u106 106),(R (R Z7784 u31 31) u111 111),(R u68 Z589 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5334,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,(R Z7169 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z895,(R Z4843 u78 78),Z895,Z895⟩,⟨Z1790,(R (R Z5671 u42 42) u106 106),Z1790,Z1790⟩,⟨(R u53 Z2721 53),Z6812,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3620,(R Z7424 u30 30),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R Z7448 u30 30),(R u1 Z17 1)⟩,⟨(R Z964 u91 91),(R (R Z4873 u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),Z5720,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),(R Z6842 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4016 u78 78),Z7586,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1126,(R Z5044 u124 124),Z1126,Z1126⟩,⟨Z2007,(R Z5994 u31 31),Z2007,Z2007⟩,⟨Z2904,Z6964,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z428 65),Z4375,Z7713,(R u65 Z428 65)⟩,⟨Z1290,Z5229,Z1290,Z1290⟩,⟨(R Z2267 u48 48),Z6406,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3158,Z7084,Z3158,Z3158⟩⟩,⟨⟨Z710,Z4714,Z7813,Z710⟩,⟨(R (R Z1550 u78 78) u96 96),Z5417,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2610,Z6719,Z2610,Z2610⟩,⟨Z3430,(R Z7238 u30 30),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7466,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4905,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),(R (R Z5760 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),Z6865,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4106,Z7641,(R Z279 u78 78)⟩,⟨Z1163,Z5072,Z1163,Z1163⟩,⟨(R Z2055 u48 48),Z6077,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2929 57),Z6988,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z512 27),Z4506,(R (R Z7735 u30 30) u31 31),(R u27 Z512 27)⟩,⟨Z1331,(R (R Z5271 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2419,Z6474,Z2419,Z2419⟩,⟨Z3211,(R Z7125 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z748,(R (R (R Z4758 u42 42) u78 78) u106 106),(R Z7840 u111 111),Z748⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5545 u42 42) u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2662,Z6742,Z2662,Z2662⟩,⟨Z3527,(R Z7261 u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,(R Z7485 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4949 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,Z5805,Z1945,Z1945⟩,⟨(R u53 Z2821 53),(R Z6891 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z332,Z4170,(R Z7666 u64 64),Z332⟩,⟨(R u32 Z1191 32),(R Z5135 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6166 u64 64),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2951 57),Z7012,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4570 u42 42) u106 106),(R (R Z7762 u30 30) u64 64),(R u4 Z560 4)⟩,⟨(R u27 Z1396 27),(R Z5304 u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 Z2500 112),(R Z6546 u30 30),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R u112 Z3298 112),(R (R Z7144 u31 31) u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4814 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),(R Z5585 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2689,(R Z6783 u30 30),Z2689,Z2689⟩,⟨Z3589,(R Z7292 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,Z7518,(R u68 Z165 68)⟩,⟨Z1105,(R Z5009 u124 124),Z1105,Z1105⟩,⟨Z1972,(R Z5861 u124 124),Z1972,Z1972⟩,⟨Z2882,(R Z6916 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z367 68),Z4246,(R Z7692 u30 30),(R u68 Z367 68)⟩,⟨(R Z1232 u96 96),Z5163,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2219,(R Z6314 u31 31),Z2219,Z2219⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7044 u31 31),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u77 Z637 77),Z4598,(R (R Z7790 u31 31) u64 64),(R u77 Z637 77)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),(R Z5360 u124 124),(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨Z2581,Z6646,Z2581,Z2581⟩,⟨Z3376,Z7190,Z3376,Z3376⟩⟩,⟨⟨Z903,(R Z4847 u78 78),Z903,Z903⟩,⟨Z1803,Z5693,Z1803,Z1803⟩,⟨(R u53 Z2725 53),Z6821,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,Z7429,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R (R Z7452 u30 30) u64 64),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R Z4892 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),Z5724,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),(R Z6846 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4037 u78 78) u124 124),(R (R Z7596 u30 30) u64 64),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1130,Z5050,Z1130,Z1130⟩,⟨Z2016,Z6010,Z2016,Z2016⟩,⟨Z2908,Z6971,Z2908,Z2908⟩⟩,⟨⟨Z461,(R (R Z4384 u42 42) u106 106),Z7719,Z461⟩,⟨(R Z1310 u30 30),Z5234,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6422,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7098 u31 31),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z726 u13 13) u31 31),(R Z4737 u78 78),Z7823,(R (R Z726 u13 13) u31 31)⟩,⟨Z1594,Z5526,Z1594,Z1594⟩,⟨Z2634,Z6725,Z2634,Z2634⟩,⟨Z3465,Z7244,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,Z7472,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4918 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R (R Z5777 u42 42) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),(R Z6871 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z301,Z4116,(R Z7648 u30 30),Z301⟩,⟨Z1173,Z5084,Z1173,Z1173⟩,⟨(R u112 Z2061 112),(R Z6098 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2934 121),(R (R Z6992 u30 30) u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z532,Z4517,(R Z7744 u30 30),Z532⟩,⟨Z1337,(R (R Z5275 u42 42) u106 106),Z1337,Z1337⟩,⟨(R (R Z2424 u45 45) u48 48),(R Z6494 u30 30),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7129 u30 30),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u32 Z764 32),(R (R (R Z4774 u42 42) u78 78) u106 106),(R (R Z7847 u64 64) u111 111),(R u32 Z764 32)⟩,⟨(R u65 Z1692 65),(R (R Z5549 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z6747 u64 64),Z2667,Z2667⟩,⟨Z3538,Z7274,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3859,Z7490,(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),Z4970,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,Z5812,Z1951,Z1951⟩,⟨(R u117 Z2835 117),Z6897,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4182,Z7674,(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),Z5139,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6198 u31 31),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2979 121),(R Z7026 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4576 u42 42) u106 106),(R (R Z7766 u30 30) u111 111),(R u4 Z566 4)⟩,⟨(R u27 Z1404 27),Z5309,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6570 u31 31),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3331,(R Z7157 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z859,(R Z4820 u78 78),Z859,Z859⟩,⟨(R Z1764 u106 106),Z5658,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2704,Z6789,Z2704,Z2704⟩,⟨Z3595,(R Z7408 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R Z7529 u30 30),(R u68 Z169 68)⟩,⟨Z1113,(R (R Z5015 u42 42) u106 106),Z1113,Z1113⟩,⟨Z1976,Z5868,Z1976,Z1976⟩,⟨Z2891,(R Z6937 u31 31),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z377 68),Z4258,(R (R Z7696 u30 30) u64 64),(R u68 Z377 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5186,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2230,Z6330,Z2230,Z2230⟩,⟨(R u121 Z3039 121),(R Z7050 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z4616,(R (R Z7794 u31 31) u111 111),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u77 Z1476 77),(R (R Z5373 u42 42) u106 106),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2598,Z6666,Z2598,Z2598⟩,⟨Z3385,Z7196,Z3385,Z3385⟩⟩,⟨⟨Z913,(R Z4855 u78 78),Z913,Z913⟩,⟨Z1814,(R Z5699 u124 124),Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z6827,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3675,(R Z7433 u64 64),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,Z7440,(R u1 Z9 1)⟩,⟨(R u27 Z922 27),(R (R (R Z4862 u42 42) u78 78) u106 106),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u4 Z1822 4),(R (R Z5708 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z6833,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3919,(R Z7556 u64 64),(R u68 Z174 68)⟩,⟨Z1119,(R (R Z5020 u42 42) u106 106),Z1119,Z1119⟩,⟨Z1986,Z5962,Z1986,Z1986⟩,⟨Z2897,(R Z6943 u111 111),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4290,(R (R Z7702 u31 31) u111 111),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5197,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z6350,Z2239,Z2239⟩,⟨(R Z3075 u64 64),(R Z7073 u31 31),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z665,(R Z4682 u124 124),Z7801,Z665⟩,⟨(R Z1495 u125 125),(R (R Z5380 u42 42) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2603,(R Z6686 u64 64),Z2603,Z2603⟩,⟨Z3417,(R Z7201 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R Z7459 u31 31),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z4897 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R Z5750 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R (R Z6853 u31 31) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,(R (R Z4083 u42 42) u106 106),(R (R Z7631 u64 64) u111 111),Z250⟩,⟨(R Z1154 u31 31),Z5061,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2027 u111 111),Z6042,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2916 57),(R Z6979 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4412 u124 124),(R Z7726 u64 64),(R Z487 u78 78)⟩,⟨Z1319,(R Z5255 u124 124),Z1319,Z1319⟩,⟨Z2348,Z6450,Z2348,Z2348⟩,⟨Z3200,Z7114,Z3200,Z3200⟩⟩,⟨⟨(R u77 Z734 77),(R Z4746 u78 78),(R (R Z7831 u64 64) u111 111),(R u77 Z734 77)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5532 u42 42) u106 106),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2647,Z6734,Z2647,Z2647⟩,⟨Z3488,(R Z7250 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3826,Z7477,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4933,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,(R (R Z5782 u42 42) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2808 53),(R Z6878 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z315,Z4134,(R Z7656 u31 31),Z315⟩,⟨Z1180,(R (R Z5105 u42 42) u106 106),Z1180,Z1180⟩,⟨(R u112 Z2070 112),(R Z6134 u31 31),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2943 121),(R Z7001 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4552,(R (R Z7751 u30 30) u111 111),(R Z545 u91 91)⟩,⟨(R u27 Z1349 27),Z5283,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u112 Z2493 112),Z6510,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7135 u30 30),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u112 Z791 112),(R Z4782 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1706,Z5557,Z1706,Z1706⟩,⟨Z2674,Z6758,Z2674,Z2674⟩,⟨Z3563,(R Z7282 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3868,(R Z7503 u31 31),(R u4 Z158 4)⟩,⟨Z1088,Z4993,Z1088,Z1088⟩,⟨Z1963,Z5853,Z1963,Z1963⟩,⟨(R u117 Z2846 117),Z6906,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4210,(R Z7684 u64 64),(R u4 Z347 4)⟩,⟨Z1215,(R (R Z5152 u42 42) u106 106),Z1215,Z1215⟩,⟨Z2194,Z6218,Z2194,Z2194⟩,⟨(R u57 Z3001 57),(R Z7033 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4581 u42 42) u106 106),(R (R Z7779 u31 31) u111 111),(R u68 Z583 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5329,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6614,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,Z7163,Z3352,Z3352⟩⟩,⟨⟨Z887,(R Z4838 u78 78),Z887,Z887⟩,⟨Z1787,(R (R Z5668 u42 42) u106 106),Z1787,Z1787⟩,⟨(R Z2716 u124 124),Z6800,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3616,Z7421,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R (R Z7444 u30 30) u31 31),(R u1 Z14 1)⟩,⟨Z947,(R (R (R Z4866 u42 42) u78 78) u106 106),Z947,Z947⟩,⟨(R u4 Z1831 4),(R (R Z5715 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R Z6838 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z4010 u42 42) u78 78) u106 106),(R Z7577 u64 64),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1123,Z5028,Z1123,Z1123⟩,⟨Z2001,Z5982,Z2001,Z2001⟩,⟨Z2901,Z6955,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z422 65),Z4310,Z7708,(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5224,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,Z6377,Z2250,Z2250⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7080,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z676 u13 13) u30 30),Z4702,Z7806,(R (R Z676 u13 13) u30 30)⟩,⟨Z1544,Z5411,Z1544,Z1544⟩,⟨Z2607,(R Z6710 u64 64),Z2607,Z2607⟩,⟨Z3424,(R Z7229 u31 31),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,Z7463,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z4902 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,(R (R Z5757 u42 42) u106 106),Z1865,Z1865⟩,⟨(R u117 Z2781 117),Z6861,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4097,Z7637,(R Z275 u78 78)⟩,⟨Z1158,Z5069,Z1158,Z1158⟩,⟨Z2033,(R Z6066 u31 31),Z2033,Z2033⟩,⟨(R u57 Z2922 57),(R Z6983 u31 31),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4476 u42 42) u106 106),(R (R Z7731 u64 64) u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨Z1328,(R Z5265 u124 124),Z1328,Z1328⟩,⟨(R u109 Z2382 109),Z6469,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3207 u125 125),(R Z7119 u31 31),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u77 Z742 77),(R Z4752 u78 78),(R Z7837 u111 111),(R u77 Z742 77)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5540,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2659,(R Z6739 u31 31),Z2659,Z2659⟩,⟨Z3500,(R Z7255 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R Z7482 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4938,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R Z6883 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,(R (R Z4150 u42 42) u106 106),Z7661,Z328⟩,⟨Z1186,Z5114,Z1186,Z1186⟩,⟨(R u112 Z2076 112),Z6150,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2947 57),(R (R Z7008 u31 31) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4556 u42 42) u106 106),(R (R Z7758 u30 30) u64 64),(R u4 Z554 4)⟩,⟨(R (R u27 Z1367 27) u31 31),(R Z5300 u124 124),(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨(R u112 Z2497 112),(R Z6530 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7141 u31 31),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4793 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5576,Z1741,Z1741⟩,⟨Z2680,(R Z6763 u64 64),Z2680,Z2680⟩,⟨Z3575,(R Z7289 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R Z7512 u30 30),(R u68 Z162 68)⟩,⟨(R Z1101 u30 30),Z5003,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1969,Z5858,Z1969,Z1969⟩,⟨Z2878,Z6912,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),Z4234,(R (R Z7688 u30 30) u31 31),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R (R Z5156 u42 42) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2207,Z6302,Z2207,Z2207⟩,⟨(R u57 Z3011 57),Z7038,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4586 u42 42) u106 106),(R (R Z7786 u31 31) u64 64),(R u68 Z590 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5336,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2560,Z6630,Z2560,Z2560⟩,⟨Z3359,(R (R Z7171 u64 64) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z897,(R Z4844 u78 78),Z897,Z897⟩,⟨Z1796,Z5675,Z1796,Z1796⟩,⟨(R u53 Z2722 53),Z6818,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3635,(R Z7425 u31 31),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3730,(R Z7449 u30 30),(R u1 Z18 1)⟩,⟨Z966,(R Z4874 u78 78),Z966,Z966⟩,⟨(R u4 Z1837 4),Z5721,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6843 u30 30),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4026 u78 78),(R (R Z7588 u30 30) u31 31),(R u65 Z213 65)⟩,⟨Z1127,Z5047,Z1127,Z1127⟩,⟨Z2009,Z5998,Z2009,Z2009⟩,⟨Z2905,Z6965,Z2905,Z2905⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4376,Z7714,(R u77 (R u65 Z430 65) 77)⟩,⟨Z1296,Z5231,Z1296,Z1296⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6410 u30 30),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3179 u64 64),Z7087,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z712,(R Z4722 u124 124),(R Z7814 u64 64),Z712⟩,⟨(R Z1551 u78 78),Z5521,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2611,(R Z6721 u30 30),Z2611,Z2611⟩,⟨Z3456,(R Z7239 u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3792,(R Z7467 u64 64),Z35⟩,⟨(R u68 Z1002 68),Z4909,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R (R Z5774 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R Z6866 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4112 u124 124),(R Z7642 u64 64),(R Z280 u78 78)⟩,⟨Z1165,Z5074,Z1165,Z1165⟩,⟨(R Z2056 u48 48),Z6078,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2930 121),(R Z6989 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z515,Z4508,(R (R Z7736 u30 30) u31 31),Z515⟩,⟨Z1334,(R (R Z5272 u42 42) u106 106),Z1334,Z1334⟩,⟨Z2420,Z6478,Z2420,Z2420⟩,⟨(R Z3232 u64 64),Z7126,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4764 u78 78),(R (R Z7841 u64 64) u111 111),(R Z756 u111 111)⟩,⟨Z1659,(R (R Z5546 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2663,Z6743,Z2663,Z2663⟩,⟨Z3528,(R (R Z7262 u31 31) u111 111),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3841,(R Z7486 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z4967,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1947,(R Z5808 u124 124),Z1947,Z1947⟩,⟨(R u53 Z2822 53),(R Z6892 u31 31),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z333,Z4173,(R Z7670 u111 111),Z333⟩,⟨(R u32 Z1193 32),Z5136,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2123 121),Z6174,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z7013 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4573 u42 42) u106 106),(R (R Z7763 u30 30) u111 111),(R u4 Z561 4)⟩,⟨(R u27 Z1398 27),Z5305,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z6550 u30 30),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨(R u112 Z3304 112),(R Z7151 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4815 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5586,Z1761,Z1761⟩,⟨Z2692,(R Z6784 u31 31),Z2692,Z2692⟩,⟨Z3591,Z7399,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,Z7520,(R u68 Z166 68)⟩,⟨Z1107,Z5010,Z1107,Z1107⟩,⟨Z1973,Z5864,Z1973,Z1973⟩,⟨(R Z2883 u64 64),Z6934,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4248,(R Z7693 u30 30),(R u68 Z371 68)⟩,⟨(R Z1233 u96 96),Z5182,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2223,Z6318,Z2223,Z2223⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7047,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4600,(R (R Z7791 u31 31) u111 111),(R u109 (R u77 Z638 77) 109)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R Z5363 u42 42) u106 106),(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨Z2582,(R Z6650 u64 64),Z2582,Z2582⟩,⟨Z3378,Z7191,Z3378,Z3378⟩⟩,⟨⟨Z905,(R Z4848 u78 78),Z905,Z905⟩,⟨Z1805,Z5694,Z1805,Z1805⟩,⟨(R u53 Z2726 53),Z6823,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3645,Z7430,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R Z7455 u31 31),(R u65 Z23 65)⟩,⟨Z970,(R Z4893 u78 78),Z970,Z970⟩,⟨(R u68 Z1853 68),Z5743,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,(R (R Z4039 u78 78) u124 124),(R Z7599 u31 31),Z228⟩,⟨Z1132,Z5052,Z1132,Z1132⟩,⟨Z2022,(R Z6018 u111 111),Z2022,Z2022⟩,⟨Z2909,(R Z6972 u30 30),Z2909,Z2909⟩⟩,⟨⟨(R Z462 u42 42),Z4397,(R Z7720 u111 111),(R Z462 u42 42)⟩,⟨(R Z1311 u30 30),Z5247,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u109 (R u77 Z2328 77) 109),Z6425,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨(R Z3183 u30 30),Z7107,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R Z728 u13 13) u31 31),(R Z4740 u78 78),Z7825,(R (R Z728 u13 13) u31 31)⟩,⟨Z1595,Z5528,Z1595,Z1595⟩,⟨Z2635,Z6726,Z2635,Z2635⟩,⟨Z3469,(R Z7245 u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,(R Z7473 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z4920,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5778 u42 42) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2789 117),Z6872,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z302,Z4118,(R (R Z7649 u30 30) u111 111),Z302⟩,⟨Z1176,(R Z5085 u124 124),Z1176,Z1176⟩,⟨(R u112 Z2064 112),Z6110,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2936 121),(R Z6997 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4520,(R Z7746 u30 30),(R Z540 u91 91)⟩,⟨Z1338,(R (R Z5276 u42 42) u106 106),Z1338,Z1338⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z6497 u31 31),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨(R Z3237 u31 31),(R Z7131 u30 30),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4775 u78 78),(R Z7848 u64 64),(R u32 Z766 32)⟩,⟨(R u65 Z1694 65),(R (R Z5550 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6749,Z2668,Z2668⟩,⟨Z3539,Z7276,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3860,Z7495,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),Z4973,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z5813,Z1954,Z1954⟩,⟨(R u117 Z2836 117),(R Z6898 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4184,(R Z7675 u111 111),(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),Z5144,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨(R u121 Z2981 121),(R Z7028 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4577 u42 42) u106 106) u124 124),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u68 Z574 68)⟩,⟨(R u32 Z1407 32),(R Z5310 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6594 u31 31),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3337,Z7159,Z3337,Z3337⟩⟩,⟨⟨Z864,(R Z4822 u78 78),Z864,Z864⟩,⟨Z1765,(R Z5660 u124 124),Z1765,Z1765⟩,⟨Z2705,(R Z6790 u111 111),Z2705,Z2705⟩,⟨Z3596,Z7411,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R (R Z7530 u30 30) u64 64),(R u68 Z170 68)⟩,⟨Z1114,(R (R Z5016 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1977,(R Z5869 u124 124),Z1977,Z1977⟩,⟨Z2893,Z6939,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z378 68),Z4266,(R Z7697 u31 31),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z5188,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z6334,Z2235,Z2235⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7052 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z4617,(R (R (R Z7795 u31 31) u64 64) u111 111),(R u109 (R u77 Z644 77) 109)⟩,⟨(R u77 Z1479 77),(R (R Z5376 u42 42) u106 106),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2599,(R Z6670 u64 64),Z2599,Z2599⟩,⟨Z3386,Z7197,Z3386,Z3386⟩⟩,⟨⟨Z914,(R (R Z4856 u78 78) u124 124),Z914,Z914⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R Z6828 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3684,(R Z7434 u30 30),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3692,(R Z7441 u111 111),(R u1 Z11 1)⟩,⟨(R u27 Z935 27),(R (R (R Z4863 u42 42) u78 78) u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1825 4),(R (R Z5712 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z6835,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,(R Z3982 u78 78),(R (R Z7565 u64 64) u111 111),Z175⟩,⟨Z1120,Z5025,Z1120,Z1120⟩,⟨Z1995,Z5970,Z1995,Z1995⟩,⟨Z2898,Z6944,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z415 65),Z4298,(R Z7703 u31 31),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5198 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u111 111),Z6358,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3076,Z7076,Z3076,Z3076⟩⟩,⟨⟨Z667,(R Z4683 u124 124),(R Z7802 u64 64),Z667⟩,⟨Z1531,(R (R Z5381 u42 42) u106 106),Z1531,Z1531⟩,⟨Z2604,Z6694,Z2604,Z2604⟩,⟨Z3418,Z7220,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R (R Z7460 u31 31) u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z4899 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),(R Z5751 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R Z6854 u31 31),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,(R (R Z4084 u42 42) u106 106),(R Z7633 u30 30),Z251⟩,⟨(R Z1155 u31 31),Z5062,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2028 u111 111),Z6050,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2917 57),Z6980,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4414,(R Z7727 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨Z1320,(R (R Z5258 u42 42) u106 106),Z1320,Z1320⟩,⟨Z2368,(R Z6454 u30 30),Z2368,Z2368⟩,⟨Z3204,Z7116,Z3204,Z3204⟩⟩,⟨⟨Z736,(R Z4747 u78 78),(R Z7832 u64 64),Z736⟩,⟨(R Z1603 u96 96),Z5533,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2648,Z6736,Z2648,Z2648⟩,⟨Z3489,(R Z7252 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3827,(R Z7478 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z4934 u124 124),Z1023,Z1023⟩,⟨Z1928,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1928,Z1928⟩,⟨(R u53 Z2809 53),Z6879,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z317,Z4142,(R (R Z7657 u31 31) u111 111),Z317⟩,⟨Z1181,Z5106,Z1181,Z1181⟩,⟨(R u112 Z2071 112),Z6138,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2944 121),(R Z7003 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,(R (R Z4553 u42 42) u106 106),(R (R Z7753 u30 30) u64 64),Z546⟩,⟨(R (R u27 Z1363 27) u31 31),Z5284,(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨(R u112 Z2494 112),Z6514,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R Z3259 u125 125),(R (R Z7136 u30 30) u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u112 Z793 112),(R Z4785 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1712,Z5558,Z1712,Z1712⟩,⟨Z2677,Z6759,Z2677,Z2677⟩,⟨Z3566,Z7283,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3873,Z7506,(R u68 Z159 68)⟩,⟨(R Z1097 u30 30),(R Z4999 u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,(R Z5854 u124 124),Z1965,Z1965⟩,⟨(R u117 Z2847 117),(R Z6907 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4214 u42 42) u106 106),(R Z7685 u111 111),(R u4 Z351 4)⟩,⟨Z1218,(R (R Z5153 u42 42) u106 106),Z1218,Z1218⟩,⟨Z2196,(R Z6222 u111 111),Z2196,Z2196⟩,⟨(R u57 Z3002 57),(R Z7034 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4582 u42 42) u106 106),(R (R Z7781 u31 31) u64 64),(R u68 Z586 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5330 u42 42) u106 106),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6618 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,(R Z7166 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z891,(R (R (R Z4839 u42 42) u78 78) u106 106),Z891,Z891⟩,⟨Z1788,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1788,Z1788⟩,⟨(R Z2717 u124 124),(R Z6808 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3617,(R Z7422 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R Z7445 u30 30),(R u1 Z15 1)⟩,⟨Z950,(R (R (R Z4867 u42 42) u78 78) u106 106),Z950,Z950⟩,⟨(R u4 Z1833 4),(R (R Z5716 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R (R Z6839 u30 30) u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4011 u42 42) u78 78) u106 106),(R Z7579 u31 31),(R u65 Z207 65)⟩,⟨Z1124,Z5042,Z1124,Z1124⟩,⟨Z2003,Z5986,Z2003,Z2003⟩,⟨Z2902,(R Z6958 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4373,(R Z7711 u64 64),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1282 u91 91),(R (R Z5225 u42 42) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2252,Z6394,Z2252,Z2252⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7081 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),Z4706,(R Z7807 u64 64),(R (R Z677 u13 13) u30 30)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5414,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2608,Z6714,Z2608,Z2608⟩,⟨Z3425,(R Z7235 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,Z7464,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z4903 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R (R (R Z5758 u42 42) u106 106) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2782 117),(R Z6862 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4100,Z7639,(R Z276 u78 78)⟩,⟨Z1160,(R Z5070 u124 124),Z1160,Z1160⟩,⟨Z2040,Z6070,Z2040,Z2040⟩,⟨(R u57 Z2926 57),Z6985,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4490,(R Z7732 u64 64),Z493⟩,⟨Z1329,Z5267,Z1329,Z1329⟩,⟨(R u112 Z2388 112),Z6470,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3208 u125 125),Z7123,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u77 Z743 77),(R Z4754 u78 78),Z7838,(R u77 Z743 77)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5541,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2660,Z6740,Z2660,Z2660⟩,⟨Z3501,(R (R Z7256 u30 30) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3832,(R Z7483 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4942 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1939,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1939,Z1939⟩,⟨(R u53 Z2819 53),Z6884,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z329,(R (R Z4151 u42 42) u106 106),Z7663,Z329⟩,⟨(R u32 Z1187 32),(R (R Z5128 u42 42) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2079,(R Z6158 u111 111),Z2079,Z2079⟩,⟨(R u57 Z2948 57),Z7009,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4566 u42 42) u106 106),(R Z7759 u30 30),(R u4 Z555 4)⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨(R u112 Z2498 112),(R (R Z6534 u30 30) u31 31),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3292,(R (R Z7142 u31 31) u111 111),Z3292,Z3292⟩⟩,⟨⟨(R u65 Z840 65),(R Z4794 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z5583,Z1744,Z1744⟩,⟨Z2681,Z6781,Z2681,Z2681⟩,⟨Z3577,(R Z7290 u111 111),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,Z7514,(R u68 Z163 68)⟩,⟨(R Z1102 u30 30),Z5007,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1970,Z5859,Z1970,Z1970⟩,⟨(R Z2880 u64 64),Z6913,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4238,(R Z7689 u30 30),(R u68 Z365 68)⟩,⟨(R Z1230 u96 96),Z5161,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2212,Z6306,Z2212,Z2212⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7042,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4587 u42 42) u106 106),(R Z7787 u31 31),(R u68 Z592 68)⟩,⟨Z1447,Z5339,Z1447,Z1447⟩,⟨Z2575,Z6634,Z2575,Z2575⟩,⟨Z3373,(R Z7172 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z899,(R Z4845 u78 78),Z899,Z899⟩,⟨Z1799,(R Z5677 u124 124),Z1799,Z1799⟩,⟨(R u53 Z2723 53),(R Z6819 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3637,Z7427,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R (R Z7450 u30 30) u111 111),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R Z4890 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5722 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R Z6844 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R Z4033 u78 78),(R Z7590 u30 30),(R u65 Z214 65)⟩,⟨Z1128,(R Z5048 u124 124),Z1128,Z1128⟩,⟨Z2010,Z6002,Z2010,Z2010⟩,⟨Z2906,Z6966,Z2906,Z2906⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4377,(R Z7715 u111 111),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1302,(R Z5232 u124 124),Z1302,Z1302⟩,⟨(R u112 Z2273 112),(R Z6414 u31 31),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7095,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z714,(R Z4724 u124 124),(R Z7817 u64 64),Z714⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5522 u42 42) u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2613,(R Z6722 u31 31),Z2613,Z2613⟩,⟨Z3460,Z7241,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,Z7468,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4911 u42 42) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5775 u42 42) u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2786 117),(R Z6868 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z281,Z4113,(R (R Z7643 u30 30) u31 31),Z281⟩,⟨Z1169,Z5076,Z1169,Z1169⟩,⟨(R u112 Z2058 112),Z6082,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2932 121),Z6990,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z523,(R (R Z4514 u42 42) u106 106),(R (R (R Z7738 u30 30) u31 31) u111 111),Z523⟩,⟨Z1335,(R (R Z5273 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2421,Z6486,Z2421,Z2421⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7127 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z758,(R (R Z4765 u78 78) u124 124),(R Z7842 u64 64),Z758⟩,⟨(R u1 Z1663 1),(R (R Z5547 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z6745 u111 111),Z2665,Z2665⟩,⟨Z3531,(R Z7263 u31 31),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3854,(R (R Z7487 u64 64) u111 111),(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),Z4968,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z5809,Z1948,Z1948⟩,⟨(R u117 Z2833 117),Z6895,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,Z4174,Z7671,Z334⟩,⟨(R u32 Z1196 32),Z5137,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2125 121),Z6182,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),(R Z7015 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4574 u42 42) u106 106),(R Z7764 u30 30),(R u4 Z563 4)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z5306,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6562 u30 30),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7154,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R (R Z5653 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2693,Z6785,Z2693,Z2693⟩,⟨Z3593,Z7400,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R Z7521 u64 64),(R u68 Z167 68)⟩,⟨Z1108,Z5011,Z1108,Z1108⟩,⟨Z1974,(R Z5866 u124 124),Z1974,Z1974⟩,⟨(R Z2885 u64 64),Z6935,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4250,(R (R Z7694 u30 30) u111 111),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),Z5183,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2224,Z6322,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z7048,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u77 Z639 77),Z4604,(R Z7792 u31 31),(R u77 Z639 77)⟩,⟨(R (R Z1473 u13 13) u31 31),Z5364,(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨Z2585,Z6654,Z2585,Z2585⟩,⟨Z3382,(R Z7192 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z908,(R (R (R Z4849 u42 42) u78 78) u106 106),Z908,Z908⟩,⟨Z1808,(R Z5695 u124 124),Z1808,Z1808⟩,⟨(R u53 Z2728 53),Z6824,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3647,(R Z7431 u111 111),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7456 u31 31),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z4894 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),(R Z5744 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),(R Z6850 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z243,Z4056,(R Z7601 u31 31),Z243⟩,⟨Z1135,Z5053,Z1135,Z1135⟩,⟨(R Z2024 u111 111),Z6022,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2910,(R Z6973 u31 31),Z2910,Z2910⟩⟩,⟨⟨(R Z464 u42 42),Z4398,Z7721,(R Z464 u42 42)⟩,⟨Z1315,(R (R Z5248 u42 42) u106 106),Z1315,Z1315⟩,⟨(R u109 (R u77 Z2330 77) 109),Z6430,(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨Z3197,(R Z7108 u30 30),Z3197,Z3197⟩⟩,⟨⟨(R (R Z731 u13 13) u31 31),(R (R (R Z4741 u42 42) u78 78) u106 106),(R Z7827 u111 111),(R (R Z731 u13 13) u31 31)⟩,⟨Z1599,(R Z5529 u124 124),Z1599,Z1599⟩,⟨Z2639,(R Z6728 u111 111),Z2639,Z2639⟩,⟨Z3470,Z7246,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,Z7474,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4927 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R (R Z5779 u42 42) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2805,(R Z6873 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z303,Z4120,(R Z7650 u30 30),Z303⟩,⟨Z1177,Z5087,Z1177,Z1177⟩,⟨(R u112 Z2065 112),Z6118,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2937 121),(R (R Z6998 u30 30) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z541,(R Z4543 u124 124),(R (R Z7747 u30 30) u64 64),Z541⟩,⟨Z1339,Z5280,Z1339,Z1339⟩,⟨(R Z2426 u48 48),(R Z6498 u31 31),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3242,(R Z7132 u30 30),Z3242,Z3242⟩⟩,⟨⟨(R u32 Z770 32),(R Z4779 u78 78),(R (R Z7850 u64 64) u111 111),(R u32 Z770 32)⟩,⟨(R u65 Z1698 65),Z5553,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,(R Z6754 u30 30),Z2669,Z2669⟩,⟨Z3540,(R Z7277 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3861,Z7499,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z4975,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,(R Z5814 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2843 117),(R Z6900 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4190,Z7676,(R u4 Z341 4)⟩,⟨Z1205,(R Z5145 u124 124),Z1205,Z1205⟩,⟨Z2190,Z6206,Z2190,Z2190⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7030 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4578 u42 42) u106 106) u124 124),(R (R Z7768 u30 30) u64 64),(R u68 Z577 68)⟩,⟨(R u32 Z1412 32),(R Z5311 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2506 112),Z6602,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3339,(R Z7160 u111 111),Z3339,Z3339⟩⟩,⟨⟨Z879,(R (R Z4823 u78 78) u124 124),Z879,Z879⟩,⟨Z1771,(R (R Z5663 u42 42) u106 106),Z1771,Z1771⟩,⟨(R Z2713 u124 124),Z6791,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3613,(R Z7413 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R Z7533 u31 31),(R u68 Z171 68)⟩,⟨Z1116,(R (R Z5017 u42 42) u106 106),Z1116,Z1116⟩,⟨Z1979,(R Z5872 u124 124),Z1979,Z1979⟩,⟨Z2894,Z6940,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z379 68),Z4270,(R Z7699 u31 31),(R u68 Z379 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5189,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2236 u111 111),(R Z6338 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3072,Z7070,Z3072,Z3072⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4619,(R (R Z7796 u31 31) u64 64),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u77 Z1481 77),(R (R Z5377 u42 42) u106 106),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2600,Z6674,Z2600,Z2600⟩,⟨Z3412,Z7198,Z3412,Z3412⟩⟩,⟨⟨Z915,(R Z4857 u78 78),Z915,Z915⟩,⟨Z1816,(R Z5705 u124 124),Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R Z6829 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3686,(R Z7435 u31 31),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33656 ok33656)
