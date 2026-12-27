import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33885 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 990895281644470286) (lf 90117)) (node (lf 7046832169) (lf 113254932512796) (lf 12616974396) (lf 7046832169)) (node (lf 122609573945543) (lf 963865983540707374) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175194319) (lf 131955757547606) (lf 16175194319) (lf 16175194319))) (node (node (lf 1646737) (lf 1026907585385365534) (lf 990906277163565076) (lf 1646737)) (node (lf 1080961229026295952) (lf 1135020364117164060) (lf 1818844) (lf 1080961229026295952)) (node (lf 16443482261) (lf 442420) (lf 16443482261) (lf 16443482261)) (node (lf 8523800663) (lf 124803965845516) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 1089588) (lf 936833390257618970) (lf 1204243)) (node (lf 68723570810909) (lf 918821190502891550) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162959) (lf 1135009369000722486) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293449) (lf 16845930564) (lf 3293449) (lf 3293449))) (node (node (lf 1279055281468424204) (lf 1080981567239487574) (lf 936839987327385638) (lf 1279055281468424204)) (node (lf 7047028807) (lf 117653515976748) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 9371954898024021098554) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309887) (lf 96766418878476) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 3391869) (lf 14765113358) (lf 1204359)) (node (lf 12550758563) (lf 1144009971319816220) (lf 936856480001851454) (lf 12550758563)) (node (lf 8781650092566125297806) (lf 112161863598126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507124990160) (lf 9298276023513268551766) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11476885643) (lf 113258623778860) (lf 990883187553255446) (lf 11476885643)) (node (lf 93091568007182266614972436) (lf 17046683676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881991) (lf 1008918473160097844) (lf 122610110881991) (lf 122610110881991)) (node (lf 113643491687329514818043960) (lf 1022401787874983958) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182728842672787832836) (lf 139647037456436) (lf 6936723459416915230756) (lf 10182728842672787832836)) (node (lf 12685090993) (lf 8855355976573503766558) (lf 12685090993) (lf 12685090993)) (node (lf 193520556769360) (lf 1026938369496236086) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293461) (lf 1859804) (lf 3293461) (lf 3293461))) (node (node (lf 122606218043535) (lf 16912523388) (lf 999900284157624368) (lf 122606218043535)) (node (lf 13893214411) (lf 1035940071326973996) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 123158993305676) (lf 614443) (lf 614443)) (node (lf 3490125) (lf 122055186432012) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1613957) (lf 2953019399) (lf 990882087907393556) (lf 1613957)) (node (lf 26941189349391) (lf 123151745204252) (lf 852030) (lf 26941189349391)) (node (lf 114912858316945) (lf 8412679163596036030510) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007267) (lf 136355548954736) (lf 2007267) (lf 2007267))) (node (node (lf 43433863667727) (lf 139646903238700) (lf 999902481436082198) (lf 43433863667727)) (node (lf 66524279136297) (lf 1135039055815114780) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061472918) (lf 1035945568885194804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347516) (lf 1022435873675477028) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1253401) (lf 12483354682) (lf 846766894060372004) (lf 1253401)) (node (lf 11953940561512800755716) (lf 139648580960286) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 843875) (lf 1144037459110920246) (lf 843875) (lf 843875)) (node (lf 3260711) (lf 6789068428839538032652) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 1117018060839911524) (lf 999913478297354288) (lf 1351717)) (node (lf 12249124496039062568972) (lf 1135024762163740716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023323630321834) (lf 9298194953222417596492) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375457) (lf 990873291411587086) (lf 3375457) (lf 3375457)))) (node (node (node (lf 335889) (lf 125351036682245) (lf 846758097967349780) (lf 335889)) (node (lf 8781442908838841073806) (lf 927853678659469340) (lf 122060556255302) (lf 8781442908838841073806)) (node (lf 1761491) (lf 8855464071760653877294) (lf 1761491) (lf 1761491)) (node (lf 8121131061) (lf 9371981942711529554020) (lf 8121131061) (lf 8121131061))) (node (node (lf 1140973581) (lf 1026916379263352837) (lf 10067181590) (lf 1140973581)) (node (lf 103916399648923) (lf 783713200205316126) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930391) (lf 1035953265466703924) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204310388959) (lf 1022420481854636088) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14564139161) (lf 1026932874152804428) (lf 990888686185218086) (lf 14564139161)) (node (lf 118211393167559) (lf 1008901980485435436) (lf 118211393167559) (lf 118211393167559)) (node (lf 1099004218327990436) (lf 8265069188806141919290) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375413) (lf 6125057699778824273932) (lf 3375413) (lf 3375413))) (node (node (lf 127005338443943) (lf 86864908501020) (lf 12348538936) (lf 127005338443943)) (node (lf 130306960629901) (lf 1144040757645852716) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 136353267253326) (lf 15906676941) (lf 15906676941)) (node (lf 3178857) (lf 738668411193950222) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 548871) (lf 3473779) (lf 120955809021966) (lf 548871)) (node (lf 12416524455) (lf 126450682658844) (lf 999907981544439868) (lf 12416524455)) (node (lf 122609573945487) (lf 1080959575597170734) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911023) (lf 8486511197877514797142) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454317793767374980) (lf 1116979577932939294) (lf 14765162516) (lf 7379454317793767374980)) (node (lf 3959873587) (lf 1026938369496236060) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269854691476) (lf 139646432886836) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986667575) (lf 124804100063246) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 125351036878855) (lf 999907979262738458) (lf 10134659219)) (node (lf 16912982202) (lf 1008893184392478750) (lf 16912982202) (lf 16912982202)) (node (lf 140202833862815) (lf 13690830902) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244301) (lf 16845946950) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 15301640197) (lf 11140579366) (lf 17044242358287)) (node (lf 5973352521) (lf 139646432886828) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738601) (lf 9372026955618059157562) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195205) (lf 990893082486964236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3506557) (lf 6936651393026784149524) (lf 1597579)) (node (lf 26941055131661) (lf 113254932578332) (lf 120959567183934) (lf 26941055131661)) (node (lf 53331750412365) (lf 9150503890549486485550) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124760752) (lf 136354475212896) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 24740957888523) (lf 360455) (lf 6789194535126662774806) (lf 24740957888523)) (node (lf 34638441930775) (lf 1135030259721961500) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1117004865827602484) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905708437688) (lf 124809334931478) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 47832447049751) (lf 123154228576310) (lf 7674638258362913259556) (lf 47832447049751)) (node (lf 12617973936) (lf 9371873817837565493278) (lf 12617973936) (lf 12617973936)) (node (lf 123710025212121) (lf 1135024762163740726) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227927) (lf 1859688) (lf 3227927) (lf 3227927))) (node (node (lf 1843359) (lf 17046741118) (lf 990895283926171696) (lf 1843359)) (node (lf 13893197963) (lf 1144026463994478636) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 136353133035596) (lf 2056429) (lf 2056429)) (node (lf 3457359) (lf 990906276626694156) (lf 3457359) (lf 3457359)))) (node (node (node (lf 581639) (lf 9060122652) (lf 7231871355800711905300) (lf 581639)) (node (lf 34637770711055) (lf 136347495350300) (lf 999913479639531588) (lf 34637770711055)) (node (lf 132505178579145) (lf 9298122879135705120814) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 139654620758136) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044522893318) (lf 95666437521454) (lf 122055857520662) (lf 81605370723245044522893318)) (node (lf 11511308765289750265880) (lf 1144052852273938460) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769431) (lf 15033172020) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104127525053) (lf 16845668388) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 936838887815757860) (lf 3825410069)) (node (lf 15369576645) (lf 9150611968144450551838) (lf 15369576645) (lf 15369576645)) (node (lf 1859747) (lf 1144046255204073526) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 666609717644263436) (lf 3457325) (lf 3457325))) (node (node (lf 88253503491431971867082756) (lf 1144039658738401380) (lf 14765391920) (lf 88253503491431971867082756)) (node (lf 114912724082829) (lf 15435874348) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 117661569302606) (lf 7584194637) (lf 7584194637)) (node (lf 3490145) (lf 6124994650483552600078) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869320014184452) (lf 136348368306204) (lf 103364025614356) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1035940071326973980) (lf 972891875701358672) (lf 1450033)) (node (lf 14430134419) (lf 9150620984139798331438) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 9372063007504822370404) (lf 16980582645) (lf 16980582645))) (node (node (lf 5435957261) (lf 1116988374025961518) (lf 90170288537626) (lf 5435957261)) (node (lf 1126003273486385306) (lf 95668115193886) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16711950553) (lf 1144039658134208564) (lf 16711950553) (lf 16711950553)) (node (lf 140204511707358) (lf 1022435875286089788) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 102815008776339) (lf 963883579015348302) (lf 6936804525309719674918) (lf 102815008776339)) (node (lf 127007486173379) (lf 1144009971319816236) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 8855401027962940342330) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 7674584201973245181964) (lf 3522869) (lf 3522869))) (node (node (lf 1035920284480454790) (lf 927828389891653660) (lf 114361557975096) (lf 1035920284480454790)) (node (lf 8707854109071898132620) (lf 95661135921198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 8855446074954330406990) (lf 7584211047) (lf 7584211047)) (node (lf 3309929) (lf 999890386271125518) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 7674728318260832927758) (lf 286739)) (node (lf 828759099802173604) (lf 139646432804892) (lf 114361826410556) (lf 828759099802173604)) (node (lf 122609439694991) (lf 7527109347266800336942) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762097385646) (lf 8855464093750886432854) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812062219) (lf 8925904940) (lf 999883789738131478) (lf 1812062219)) (node (lf 33538930286629) (lf 1135024762163740700) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 1008908577555300404) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 1022407285298987028) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 131948911951877) (lf 936833391868379162) (lf 10403111059)) (node (lf 34638576082975) (lf 7600896314765679738910) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699514015) (lf 1080976068271767606) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211535) (lf 13959454800) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 15436128358) (lf 114360350015526) (lf 10671579287)) (node (lf 14027399367) (lf 1008908577555300396) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 113263388508236) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162439) (lf 7969840193544191967244) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 693635710636474388) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 125351036878876) (lf 114356189265982) (lf 33538124849165)) (node (lf 53331750395977) (lf 113261375242286) (lf 53331750395977) (lf 53331750395977)) (node (lf 958515) (lf 131956697071716) (lf 958515) (lf 958515))) (node (node (lf 81000833945388945089052676) (lf 125351036813317) (lf 6936804516513626652694) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 1117018059967332380) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1008919572671742004) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 1022425977399590938) (lf 1024123) (lf 1024123))) (node (node (lf 84023517546408279848181766) (lf 126452897726518) (lf 96768029491236) (lf 84023517546408279848181766)) (node (lf 13356277955) (lf 9150548917749667250206) (lf 13356277955) (lf 13356277955)) (node (lf 15101321433) (lf 16107044918) (lf 15101321433) (lf 15101321433)) (node (lf 3162395) (lf 6936615359831718608908) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 1026943869269082208) (lf 936845484885524528) (lf 1335331)) (node (lf 44535388921869) (lf 1035941170838618156) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056431) (lf 8855446073854818779212) (lf 2056431) (lf 2056431)) (node (lf 3424599) (lf 999917873928011788) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 102263641554972) (lf 990888684977258516) (lf 1630343)) (node (lf 97318524510375) (lf 927843783054671900) (lf 118760409858116) (lf 97318524510375)) (node (lf 132506252353681) (lf 131953073193006) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 9371972933313251541088) (lf 2056403) (lf 2056403))) (node (node (lf 113810124955787) (lf 95661135872007) (lf 108861718052886) (lf 113810124955787)) (node (lf 1531963) (lf 837756396002181150) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438467608) (lf 16643981364) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1139548160517701820) (lf 15235072038) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1253527) (lf 1080966174076698682) (lf 114360215797796) (lf 1253527)) (node (lf 47834058006599) (lf 9372062969021915398174) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 112162668904506) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 675616914080448524) (lf 3408175) (lf 3408175))) (node (node (lf 1026913085091496068) (lf 1144040758115811430) (lf 7674692312553558081592) (lf 1026913085091496068)) (node (lf 130306155323589) (lf 17046683692) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 8855401038958056620110) (lf 7315693613) (lf 7315693613)) (node (lf 3424613) (lf 6125012664882062114830) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384583) (lf 86870344433694) (lf 122055723302932) (lf 1384583)) (node (lf 91882494582086001678942224) (lf 1144026463994478620) (lf 122059750178896) (lf 91882494582086001678942224)) (node (lf 14832836805) (lf 9372026949020989390894) (lf 14832836805) (lf 14832836805)) (node (lf 2072821) (lf 9298276032309361573990) (lf 2072821) (lf 2072821))) (node (node (lf 11879456911) (lf 1144009971924451374) (lf 990888685379911706) (lf 11879456911)) (node (lf 33539064504365) (lf 9371729702649489375262) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930377) (lf 1144050653250650164) (lf 136904298930377) (lf 136904298930377)) (node (lf 3416479) (lf 124807857881150) (lf 3416479) (lf 3416479))) (node (node (lf 102265185853586) (lf 1026933973664432206) (lf 990893084231794726) (lf 102265185853586)) (node (lf 8486430125394151096454) (lf 117653515960364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 126456320278586) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3309881) (lf 7674593209172499939340) (lf 3309881) (lf 3309881))) (node (node (lf 2751782949) (lf 1116979577059786780) (lf 14765457464) (lf 2751782949)) (node (lf 44535523106831) (lf 963865983540690990) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 8855464089352839921742) (lf 8523735143) (lf 8523735143)) (node (lf 3457387) (lf 7674638246268285353998) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 108861181181966) (lf 1204357)) (node (lf 3959808043) (lf 11677319196) (lf 14765490236) (lf 3959808043)) (node (lf 131406606491791) (lf 8855274920576303972398) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992432) (lf 9150621006130030886998) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624254603) (lf 102258474057733) (lf 999889287296352278) (lf 13624254603)) (node (lf 64324987297813) (lf 15435874332) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713690646) (lf 1144016568389681204) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66527500640313) (lf 124804502372372) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 138547391594548) (lf 14765211674) (lf 14161240211)) (node (lf 69823216672815) (lf 8855274911780210950174) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621381278) (lf 13825065014) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178773) (lf 124809469689944) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 16643981317) (lf 11140923430) (lf 14966579351)) (node (lf 14564335817) (lf 1144016568389681196) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 9371873843126332932172) (lf 909411) (lf 909411)) (node (lf 3375437) (lf 103363488743436) (lf 3375437) (lf 3375437)))) (node (node (node (lf 565253) (lf 3539327) (lf 6936714443421567451156) (lf 565253)) (node (lf 90673421238057828838834188) (lf 112155286749212) (lf 14764802110) (lf 90673421238057828838834188)) (node (lf 101553901350691461298454544) (lf 8855364992568851546158) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 131956831289446) (lf 679987) (lf 679987))) (node (node (lf 918813498284261508) (lf 131948911886341) (lf 999900282412793878) (lf 918813498284261508)) (node (lf 1515577) (lf 1117019159478976540) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1135020364117164084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 1022408385884373028) (lf 2089211) (lf 2089211))) (node (node (lf 7895918115861830975622) (lf 918836583665713157) (lf 7674674287159932289060) (lf 7895918115861830975622)) (node (lf 8338874188302428700867) (lf 126454441230366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 1026943867054456886) (lf 15101305041) (lf 15101305041)) (node (lf 3227941) (lf 999877191997177868) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 1144037459580928096) (lf 7674728336952530599984) (lf 12013838499)) (node (lf 12249124497688531386436) (lf 1008923970718318636) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859755) (lf 9150611993433217990732) (lf 1859755) (lf 1859755)) (node (lf 3211609) (lf 14765096972) (lf 3211609) (lf 3211609)))) (node (node (node (lf 139269) (lf 117656804573212) (lf 7674674278363839266836) (lf 139269)) (node (lf 131403519221903) (lf 1026922976333217820) (lf 13154189380) (lf 131403519221903)) (node (lf 8855446076609906966672) (lf 8412724199592309817390) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1728691) (lf 9372026976508780085344) (lf 1728691) (lf 1728691))) (node (node (lf 7600842263877932630150) (lf 918829990421299246) (lf 118757322850326) (lf 7600842263877932630150)) (node (lf 94905178124558541550665754) (lf 1116979577059901470) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272279) (lf 1035951066443415604) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529086) (lf 936845487771353136) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 927853682484691020) (lf 14899511332) (lf 12416393365)) (node (lf 98531217785703672605851654) (lf 918829986595848236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497435301) (lf 9150503897146556252218) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178801) (lf 693631312589963276) (lf 3178801) (lf 3178801))) (node (node (lf 1368103) (lf 1135043454465704056) (lf 936849882932035640) (lf 1368103)) (node (lf 130306155323533) (lf 1080989262411497516) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 123159127523406) (lf 16175177957) (lf 16175177957)) (node (lf 3359079) (lf 84671925010446) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384581) (lf 963857187447488519) (lf 882786897804951572) (lf 1384581)) (node (lf 11879702673) (lf 1026933971449659420) (lf 14765719640) (lf 11879702673)) (node (lf 14564237461) (lf 102258474139700) (lf 14564237461) (lf 14564237461)) (node (lf 8121147495) (lf 9372081028500401651824) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 112155286732805) (lf 846761396502233114) (lf 14026940557)) (node (lf 68723570860077) (lf 1080950779504132126) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 1008908577555300406) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 14898978878) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025429) (lf 1135020364721520718) (lf 990895283255083046) (lf 33537051025429)) (node (lf 1646665) (lf 131948911951916) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 139650460008506) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473723) (lf 792710504392294412) (lf 3473723) (lf 3473723))) (node (node (lf 3288670245) (lf 3490021404) (lf 972880879511126076) (lf 3288670245)) (node (lf 12322920481182758518798) (lf 1116988373152989230) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735087) (lf 9372026966613175435342) (lf 8523735087) (lf 8523735087)) (node (lf 3375473) (lf 96766553096206) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 999902480899211278) (lf 155653)) (node (lf 7046897705) (lf 117653515894812) (lf 7969876248729490063420) (lf 7046897705)) (node (lf 131405666967751) (lf 11677384750) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194287) (lf 136353804124246) (lf 16175194287) (lf 16175194287))) (node (node (lf 1384601) (lf 1035914784640122910) (lf 999913476418306068) (lf 1384601)) (node (lf 1466419) (lf 1144027563506122780) (lf 1802344) (lf 1466419)) (node (lf 16443285653) (lf 123151745204276) (lf 16443285653) (lf 16443285653)) (node (lf 8523800631) (lf 15234859020) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 123151745187845) (lf 120956614328346) (lf 1543675923)) (node (lf 68723570745373) (lf 927828389891850270) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862871) (lf 1144016568389681206) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 124809469542470) (lf 3326217) (lf 3326217))) (node (node (lf 10478020865789331144716) (lf 15033171973) (lf 120957419634726) (lf 10478020865789331144716)) (node (lf 5436416069) (lf 442412) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 8855464078357723643962) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 828739301411323916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3416479) (lf 122055320993806) (lf 1335431)) (node (lf 12550758539) (lf 3624304668) (lf 120959432949822) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 8265060175009817395246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507124990128) (lf 125359358771296) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 13624369291) (lf 117653515894791) (lf 999890386807996438) (lf 13624369291)) (node (lf 93091568025196665124454420) (lf 1026943867054456860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653084887) (lf 1026932871938015284) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905775325369) (lf 1022407285433204758) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182836929063844724740) (lf 112155286749189) (lf 747687702258040868) (lf 10182836929063844724740)) (node (lf 1548473) (lf 7896134291938117009438) (lf 1548473) (lf 1548473)) (node (lf 23623114840) (lf 1035945568885194806) (lf 23623114840) (lf 23623114840)) (node (lf 3326229) (lf 2056412) (lf 3326229) (lf 3326229))) (node (node (lf 999886538786652302) (lf 16912449543) (lf 828759095439196208) (lf 999886538786652302)) (node (lf 13758980291) (lf 1080976068271767596) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 125358016593996) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359055) (lf 9395748876) (lf 3359055) (lf 3359055)))) (node (node (node (lf 122887) (lf 95666437472284) (lf 738671709728833556) (lf 122887)) (node (lf 34637904994343) (lf 125351036895260) (lf 999907982081310788) (lf 34637904994343)) (node (lf 132505178595529) (lf 8486466139891008454702) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007251) (lf 138554572243056) (lf 2007251) (lf 2007251))) (node (node (lf 81604190059559036492267526) (lf 139646432804871) (lf 103364159832086) (lf 81604190059559036492267526)) (node (lf 66524279136281) (lf 1144046255204073500) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 1080981565829988404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756220) (lf 124809469263908) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1677910037) (lf 1008908577555300357) (lf 7674692301558441803812) (lf 1677910037)) (node (lf 13490495683) (lf 9371954882630858309662) (lf 13490495683) (lf 13490495683)) (node (lf 1876195) (lf 1080989262411497526) (lf 1876195) (lf 1876195)) (node (lf 3375405) (lf 666609714825691148) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 1117018059967332359) (lf 936845486496284720) (lf 29140078370853)) (node (lf 12249124497688531337228) (lf 1144031961552699436) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941613) (lf 9371981929517390020684) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 999880490666328078) (lf 3408225) (lf 3408225)))) (node (node (node (lf 598033) (lf 125353251864604) (lf 7674692292762348781588) (lf 598033)) (node (lf 1071953480082866318) (lf 13690830876) (lf 14765572166) (lf 1071953480082866318)) (node (lf 1728707) (lf 9150611976940543574062) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 9298240002412830916708) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 1026916381478387758) (lf 6125057707475405668378) (lf 3288473615)) (node (lf 103916399583387) (lf 6862972508620426952734) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043081) (lf 1080989262411497524) (lf 136903762043081) (lf 136903762043081)) (node (lf 1148555360443678942) (lf 124806918291512) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1269787) (lf 1035940073407561804) (lf 999895885439959078) (lf 1269787)) (node (lf 127007486189767) (lf 1035923578652311596) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 8855364999165921312826) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 6789140486433576091660) (lf 3391797) (lf 3391797))) (node (node (lf 127005338427555) (lf 86865042718748) (lf 999907981276004408) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 1135039055815114796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 138552290541646) (lf 16980484301) (lf 16980484301)) (node (lf 3211625) (lf 90169483231246) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 122055320649742) (lf 155659)) (node (lf 11879653541) (lf 131948911886364) (lf 108864268189756) (lf 11879653541)) (node (lf 131405666967695) (lf 1116988373153005614) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 8855446079352376918102) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 1144001175697211422) (lf 122055723646996) (lf 1138699)) (node (lf 12550824099) (lf 1035945568885194780) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070428668052) (lf 918836583665713204) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114800375) (lf 15234875406) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 125353386082356) (lf 108861986488346) (lf 10403094675)) (node (lf 34638576148527) (lf 1116979577059983390) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699579599) (lf 1008918473160097846) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260685) (lf 122059750137936) (lf 3260685) (lf 3260685))) (node (node (lf 34636696870935) (lf 15301910628) (lf 999907980068044838) (lf 34636696870935)) (node (lf 7047094345) (lf 918836583665713196) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 9372062984415078187066) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 101164465455116) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3539325) (lf 675621312126959636) (lf 1335443)) (node (lf 33538393350181) (lf 117653515960348) (lf 122059078811710) (lf 33538393350181)) (node (lf 62127843434573) (lf 9298077843139431333934) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506990543024) (lf 138553498501216) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 42333143965709) (lf 1105964) (lf 6936768487716607623190) (lf 42333143965709)) (node (lf 31339772698647) (lf 1144037459110920220) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1144026463994478644) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521802424) (lf 124809469149206) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84022336846697872777953286) (lf 123154362794038) (lf 990888686051000356) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 117658348077086) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 15033172022) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 2056296) (lf 3277079) (lf 3277079))) (node (node (lf 1843353) (lf 17046683655) (lf 999902483180912688) (lf 1843353)) (node (lf 927853687049044106) (lf 963883575726948396) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941707) (lf 138552156323916) (lf 1941707) (lf 1941707)) (node (lf 3490127) (lf 999913475881435148) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171591) (lf 3624108037) (lf 91269397528596) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 138546787041308) (lf 936856481612562500) (lf 91277957943850287122169894)) (node (lf 132506252353741) (lf 123156980039726) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 139654889193596) (lf 2023635) (lf 2023635))) (node (node (lf 96216999387275) (lf 95666571739182) (lf 10066837526) (lf 96216999387275)) (node (lf 16711622825) (lf 783713199668428830) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348761) (lf 15301640244) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139548161054703836) (lf 936839988602601510) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5972893717) (lf 1035930177802911802) (lf 122056797044772) (lf 5972893717)) (node (lf 15369609413) (lf 9150620975343705309214) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 1144050653250650166) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 81373255860236) (lf 3506477) (lf 3506477))) (node (node (lf 88255274414894044026257412) (lf 1080990363332509798) (lf 14899609648) (lf 88255274414894044026257412)) (node (lf 112713566560397) (lf 16107044908) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 8265105228598277226574) (lf 7584194605) (lf 7584194605)) (node (lf 3514795) (lf 7305586271203111387150) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1106053) (lf 138547391594524) (lf 936830091722735636) (lf 1106053)) (node (lf 26941189365777) (lf 1080976068271767580) (lf 118761215164496) (lf 26941189365777)) (node (lf 14832836819) (lf 9298194936729743179822) (lf 14832836819) (lf 14832836819)) (node (lf 16712114405) (lf 9372081021903331885156) (lf 16712114405) (lf 16712114405))) (node (node (lf 5436219409) (lf 1135002772535476270) (lf 747682204699901978) (lf 5436219409)) (node (lf 9224218816401005428890) (lf 8855220868584682405918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272217) (lf 1144040757645852724) (lf 15101272217) (lf 15101272217)) (node (lf 1148555360443678942) (lf 15235252284) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 102815008776331) (lf 13825064965) (lf 828753595062485030) (lf 102815008776331)) (node (lf 127008023044291) (lf 3624304684) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 9150548933142830039098) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 90169349013516) (lf 3424567) (lf 3424567))) (node (node (lf 1035923583082487942) (lf 10603446300) (lf 118759604551736) (lf 1035923583082487942)) (node (lf 8707854107422429315212) (lf 837765192095268910) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523751535) (lf 9298167932724164952142) (lf 8523751535) (lf 8523751535)) (node (lf 3359083) (lf 747675610448707598) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 999906878945787918) (lf 548883)) (node (lf 1400875) (lf 95661135872028) (lf 118759872987196) (lf 1400875)) (node (lf 131406606491847) (lf 102266258800686) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 9150611998930776129622) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 9060122668) (lf 84672461881366) (lf 9597722763)) (node (lf 33538930286613) (lf 1144031961552699420) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587207) (lf 1026922976333217844) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783959) (lf 1022408384810631188) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 131950321729588) (lf 114359544709146) (lf 12013723795)) (node (lf 69823216705583) (lf 7896044219945569435678) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621446862) (lf 1117004865827602486) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244303) (lf 15235416144) (lf 3244303) (lf 3244303))) (node (node (lf 10671579279) (lf 16107044869) (lf 122060555993126) (lf 10671579279)) (node (lf 14564270279) (lf 1026922976333217836) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 8412643151291691417676) (lf 909421) (lf 909421)) (node (lf 3211591) (lf 990895281510252556) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106501) (lf 3441023) (lf 693635713455046676) (lf 106501)) (node (lf 90671650296583557193433100) (lf 131948911951900) (lf 13959299134) (lf 90671650296583557193433100)) (node (lf 62128917192781) (lf 8265069182209072152622) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 136354743648356) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 125353251864620) (lf 828744798969462806) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855654) (lf 1135032458745249820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 1035941170838618164) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 1022431474957811738) (lf 1040507) (lf 1040507))) (node (node (lf 118207768879251) (lf 131950321729590) (lf 6936804524210208047140) (lf 118207768879251)) (node (lf 13624713411) (lf 9298122870339612098590) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 16643981366) (lf 15101321425) (lf 15101321425)) (node (lf 3277083) (lf 639588117061419020) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 120958090723376) (lf 2617548835)) (node (lf 42336231399437) (lf 1080977167783411756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 9371954907919625748556) (lf 1958091) (lf 1958091)) (node (lf 3473751) (lf 118756651761676) (lf 3473751) (lf 3473751)))) (node (node (node (lf 204807) (lf 112155286536197) (lf 999895884231999508) (lf 204807)) (node (lf 97318524510351) (lf 963872580610506780) (lf 122060556238916) (lf 97318524510351)) (node (lf 8855446076609906966728) (lf 136351119769646) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056371) (lf 8855473106447699329120) (lf 2056371) (lf 2056371))) (node (node (lf 113811198828687) (lf 95666571755566) (lf 999913476552523798) (lf 113811198828687)) (node (lf 34638710399003) (lf 963857187447603230) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691900403601495359512) (lf 16912449588) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9335178535360133824700) (lf 16845684774) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393367) (lf 1135009369605242938) (lf 122060555976740) (lf 12416393367)) (node (lf 56630151028807) (lf 95661001654316) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280612) (lf 8265060181606887161914) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 999881590043754508) (lf 3440943) (lf 3440943))) (node (node (lf 1026913085091496068) (lf 1144040758250029158) (lf 990895284463042616) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 1080987063388209196) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 9150548944137946316878) (lf 8389501005) (lf 8389501005)) (node (lf 3457381) (lf 693632412101591054) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646727) (lf 783713205641134110) (lf 81370840285204) (lf 1646727)) (node (lf 11216124826914795094032) (lf 963883575726948380) (lf 14899871824) (lf 11216124826914795094032)) (node (lf 16443482329) (lf 9298276001523035996206) (lf 16443482329) (lf 16443482329)) (node (lf 2007269) (lf 9372063008604333998182) (lf 2007269) (lf 2007269))) (node (node (lf 14026940559) (lf 3624304645) (lf 96767358402586) (lf 14026940559)) (node (lf 33539064504349) (lf 86865042898974) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904298930329) (lf 1144052852273938484) (lf 136904298930329) (lf 136904298930329)) (node (lf 3514795) (lf 114355853721662) (lf 3514795) (lf 3514795))) (node (node (lf 102265185853578) (lf 1035941172919189582) (lf 828753597881057318) (lf 102265185853578)) (node (lf 8486466154191170060422) (lf 426028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846502) (lf 131953878499386) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359035) (lf 990883186882166796) (lf 3359035) (lf 3359035))) (node (node (lf 3288670247) (lf 1134993975837704220) (lf 122058139566136) (lf 3288670247)) (node (lf 12322920481182758551622) (lf 11677368366) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927759) (lf 9150611994532729618510) (lf 7449927759) (lf 7449927759)) (node (lf 3506539) (lf 990888684574605326) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 114358739402766) (lf 1335429)) (node (lf 11745452195) (lf 1008901980485435420) (lf 122058408001596) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 9150422825756193669166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 9298194958719975735382) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403045515) (lf 102263507337260) (lf 90170020102166) (lf 10403045515)) (node (lf 93089501971846011145191444) (lf 16107044892) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104419007622332438) (lf 927853678659469364) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164312) (lf 124809469132820) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7748434236364146507923) (lf 138547525812276) (lf 14899429402) (lf 7748434236364146507923)) (node (lf 69823216672799) (lf 9297996769550045495326) (lf 69823216672799) (lf 69823216672799)) (node (lf 9371954918370892693662) (lf 1008919572671742006) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195157) (lf 124809066119256) (lf 3195157) (lf 3195157))) (node (node (lf 14966579343) (lf 16644087928) (lf 6936804530807277813808) (lf 14966579343)) (node (lf 972891882211819716) (lf 963882476215304236) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 909387) (lf 117661435084876) (lf 909387) (lf 909387)) (node (lf 3391821) (lf 936825693676224524) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155205) (lf 9060122629) (lf 738671706910261268) (lf 1155205)) (node (lf 90673421238059478307602444) (lf 113254932594716) (lf 1802302) (lf 90673421238059478307602444)) (node (lf 101553901350691461164236816) (lf 9371873826633658515502) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111830139851395718072385586) (lf 136354877866086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112159649513604) (lf 131950321729580) (lf 101165136543766) (lf 112159649513604)) (node (lf 31339772813353) (lf 1135033558256893980) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191327264458147414166) (lf 1144027563506122804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 1022418281489170468) (lf 2056379) (lf 2056379))) (node (node (lf 963853893275631750) (lf 918836587491065914) (lf 990893084097576996) (lf 963853893275631750)) (node (lf 1613893) (lf 131951999451166) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 1035951066443415606) (lf 15101272273) (lf 15101272273)) (node (lf 3260709) (lf 78074720927756) (lf 3260709) (lf 3260709))) (node (node (lf 11476983971) (lf 1144037459715145824) (lf 107763951239216) (lf 11476983971)) (node (lf 12248998395249496195084) (lf 1035945568885194796) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056395) (lf 9298185946023162839116) (lf 2056395) (lf 2056395)) (node (lf 3277145) (lf 14899314700) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204805) (lf 229381) (lf 990893083023835156) (lf 204805)) (node (lf 131403384938639) (lf 1080966172666970140) (lf 936857581124190278) (lf 131403384938639)) (node (lf 8855446076609906933904) (lf 8855446057362144362542) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056518695862450) (lf 9372081019704308629600) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7600842271574581174406) (lf 11678031918) (lf 122060555862038) (lf 7600842271574581174406)) (node (lf 94905178124558541550600218) (lf 1134993975837818910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 1080987063388209204) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832141374) (lf 1022435874480783408) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14563877013) (lf 13690830853) (lf 11006705700) (lf 14563877013)) (node (lf 98531217821732469624815622) (lf 927837185984806956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099008066820260036) (lf 9371864826031473524794) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211569) (lf 990876589812301836) (lf 3211569) (lf 3211569))) (node (node (lf 56628540203047) (lf 1144052852743716988) (lf 120958627594296) (lf 56628540203047)) (node (lf 130306960629957) (lf 1080990361923141676) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980517101) (lf 125358150811726) (lf 16980517101) (lf 16980517101)) (node (lf 3408231) (lf 6936714440123032567822) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646725) (lf 10604290078) (lf 107762072190996) (lf 1646725)) (node (lf 16174686383) (lf 1035941170838618140) (lf 14899937368) (lf 16174686383)) (node (lf 16443449493) (lf 112155286749236) (lf 16443449493) (lf 16443449493)) (node (lf 8121147479) (lf 1022425976460066828) (lf 8121147479) (lf 8121147479))) (node (node (lf 1450129) (lf 112159112134708) (lf 990895282449776666) (lf 1450129)) (node (lf 68723570860061) (lf 1134993975837884446) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 1026922976333217846) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211529) (lf 15235530814) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025421) (lf 14362001413) (lf 846767996390572070) (lf 33537051025421)) (node (lf 4899528773) (lf 139646432870444) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 8412724206189379584058) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 7674638245168773726220) (lf 3506491) (lf 3506491))) (node (node (lf 3825541157) (lf 3624239132) (lf 120958896029756) (lf 3825541157)) (node (lf 12322920480632667160590) (lf 1144009971319865390) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 123159664394326) (lf 7449731119) (lf 7449731119)) (node (lf 3408241) (lf 999900281875922958) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 846754802251038734) (lf 548869)) (node (lf 11342766245) (lf 360476) (lf 999906882032795708) (lf 11342766245)) (node (lf 114912858267791) (lf 1008901980485500974) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 138552827412566) (lf 17114718439) (lf 17114718439))) (node (node (lf 1646745) (lf 1080950779503951877) (lf 114359142055956) (lf 1646745)) (node (lf 3691421747) (lf 14362001436) (lf 1818728) (lf 3691421747)) (node (lf 1098999269854691524) (lf 131948911968308) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986798679) (lf 936826794463068174) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 125351036878853) (lf 122056125956122) (lf 1812111379)) (node (lf 11658900734477227950124) (lf 963857187447685150) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 123710025162911) (lf 927853678659469366) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178765) (lf 124807858159686) (lf 3178765) (lf 3178765))) (node (node (lf 1279055281468375052) (lf 15033475168) (lf 122056931262502) (lf 1279055281468375052)) (node (lf 5973286981) (lf 123151745204268) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 9371972912422530613306) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 7231952416195958210572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3441021) (lf 14899331086) (lf 1204363)) (node (lf 837765199679471754) (lf 102258474123292) (lf 122058944577598) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 8412634127599762243630) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1085498367919390896) (lf 126458870415456) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7453250302387237781643) (lf 360453) (lf 747680008495218710) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 1035951066443415580) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 1035940071326974004) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641107641) (lf 1022408384944848918) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182836931263069331460) (lf 113258623778870) (lf 91270471270436) (lf 10182836931263069331460)) (node (lf 1548465) (lf 113260301500446) (lf 1548465) (lf 1548465)) (node (lf 23623114832) (lf 1080981565829988406) (lf 23623114832) (lf 23623114832)) (node (lf 3162391) (lf 1859806) (lf 3162391) (lf 3162391))) (node (node (lf 1302681) (lf 16912539772) (lf 101166881374256) (lf 1302681)) (node (lf 13758980235) (lf 1117004865827602476) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 126457528238156) (lf 1958125) (lf 1958125)) (node (lf 3408207) (lf 7969885229540465754124) (lf 3408207) (lf 3408207)))) (node (node (node (lf 188423) (lf 95666571690012) (lf 90169885884436) (lf 188423)) (node (lf 26941189316623) (lf 126450682740764) (lf 108864805060676) (lf 26941189316623)) (node (lf 132506252353743) (lf 8855401021365870575662) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007219) (lf 139654083887216) (lf 2007219) (lf 2007219))) (node (node (lf 81605370651179753903570950) (lf 139647037456428) (lf 936831191234363414) (lf 81605370651179753903570950)) (node (lf 66524279119913) (lf 1135043453861691420) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 1117010363385823284) (lf 1777753) (lf 1777753)) (node (lf 1711436586065690684) (lf 124805576458276) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3825410071) (lf 1008908580038639674) (lf 999902482375606308) (lf 3825410071)) (node (lf 13758931139) (lf 8486529181489698734110) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 1144039658134208566) (lf 1892579) (lf 1892579)) (node (lf 3391789) (lf 7231790286609372577804) (lf 3391789) (lf 3391789))) (node (node (lf 55528357437477) (lf 1135032459349426276) (lf 114361021104176) (lf 55528357437477)) (node (lf 114912724082885) (lf 15033172012) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 9298239989218691383372) (lf 7584194661) (lf 7584194661)) (node (lf 3440993) (lf 666610817155891214) (lf 3440993) (lf 3440993)))) (node (node (node (lf 598041) (lf 126452897726492) (lf 990895282047123476) (lf 598041)) (node (lf 1071953480082833550) (lf 1008918473160097820) (lf 14899789894) (lf 1071953480082833550)) (node (lf 1728659) (lf 9371972905825460846638) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 9372026978707803340900) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435957263) (lf 1035923580733145134) (lf 6936714446720102334490) (lf 5435957263)) (node (lf 1126003273486450858) (lf 7527055295275178770462) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 136903762043033) (lf 1117018059967332404) (lf 136903762043033) (lf 136903762043033)) (node (lf 140204511772910) (lf 124806918635576) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 32437673631771) (lf 1080976069681348684) (lf 792724800862027814) (lf 32437673631771)) (node (lf 127008023060679) (lf 1080959575597105196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 117660227125306) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 6936714439023520940044) (lf 3424565) (lf 3424565))) (node (node (lf 783718705347707014) (lf 837756396002066460) (lf 999913478834225208) (lf 783718705347707014)) (node (lf 8117504253868195217548) (lf 1144046255204073516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399366860) (lf 139651802185806) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3228009) (lf 7674593210272011567118) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286731) (lf 3539315) (lf 78072305401870) (lf 286731)) (node (lf 12416524453) (lf 136347495268380) (lf 990906279847919676) (lf 12416524453)) (node (lf 122609439695047) (lf 1135002771930923054) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718383) (lf 9371954913417183887446) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 95666437472300) (lf 14899380244) (lf 1006739467)) (node (lf 12550824083) (lf 1080981565829988380) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269451923604) (lf 963872580610506804) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130791) (lf 16845488142) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 126452763508788) (lf 990906277566218266) (lf 12013707411)) (node (lf 34638576148511) (lf 1134993975837900830) (lf 34638576148511) (lf 34638576148511)) (node (lf 122609976598687) (lf 1026932871938015286) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293453) (lf 124809469624400) (lf 3293453) (lf 3293453))) (node (node (lf 34636696870927) (lf 15301927012) (lf 108862791794726) (lf 34636696870927)) (node (lf 7047159881) (lf 927843783054671916) (lf 7047159881) (lf 7047159881)) (node (lf 108807751456828358694338600) (lf 9372080998813587701818) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 846753699920838668) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3359103) (lf 82473304375316) (lf 1597587)) (node (lf 26941055082509) (lf 426012) (lf 13288128574) (lf 26941055082509)) (node (lf 62128917192783) (lf 9371864819434403758126) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 139653010145376) (lf 974965) (lf 974965))) (node (node (lf 42334217805837) (lf 123151745122309) (lf 999895884366217238) (lf 42334217805837)) (node (lf 65424767508503) (lf 1035953265466703900) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976631495) (lf 963883575726948404) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708208312) (lf 124804636934166) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 84023517438318590189256710) (lf 125353251864630) (lf 999895885305741348) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 8486466131094915432478) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 15301640246) (lf 15101321437) (lf 15101321437)) (node (lf 3293463) (lf 6051171644292049518604) (lf 3293463) (lf 3293463))) (node (node (lf 1843345) (lf 17046757502) (lf 846773493948710960) (lf 1843345)) (node (lf 1679437) (lf 13825065004) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 139651667968076) (lf 1941675) (lf 1941675)) (node (lf 3244369) (lf 936825695286984716) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 9060139036) (lf 792714902438805524) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 139646432886812) (lf 114362363281476) (lf 91277957943850287122169870)) (node (lf 132505178579089) (lf 125356003328046) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 8486529217773582450784) (lf 2023603) (lf 2023603))) (node (node (lf 96217938927759) (lf 95661135872005) (lf 107762206408726) (lf 96217938927759)) (node (lf 16711622809) (lf 86864908615710) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769417) (lf 15435874356) (lf 66526963769417) (lf 66526963769417)) (node (lf 1139548161054703804) (lf 124809469280294) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5973155865) (lf 1035930177937129530) (lf 11006361636) (lf 5973155865)) (node (lf 8412634141899923931268) (lf 9298239963929923944478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 64328477483077) (lf 1144052852273938486) (lf 64328477483077) (lf 64328477483077)) (node (lf 3522861) (lf 6051207673089068548108) (lf 3522861) (lf 3522861))) (node (node (lf 88255274414894044227608580) (lf 1117019160351539302) (lf 11812012080) (lf 88255274414894044227608580)) (node (lf 121509793849485) (lf 16643981356) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 8412679181188222074958) (lf 8389501029) (lf 8389501029)) (node (lf 3375461) (lf 999881590177972238) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1187975) (lf 139646903238684) (lf 972858889278570516) (lf 1187975)) (node (lf 62125695688749) (lf 1117004865827602460) (lf 122060556337232) (lf 62125695688749)) (node (lf 14564352197) (lf 9371981913024715604014) (lf 14564352197) (lf 14564352197)) (node (lf 2040053) (lf 9298240003512342544486) (lf 2040053) (lf 2040053))) (node (node (lf 9731956877) (lf 1144009971790233646) (lf 91269800181786) (lf 9731956877)) (node (lf 1126002723126591642) (lf 9150368773764572102686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885001) (lf 1135039055815114804) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 12617474108) (lf 3195139) (lf 3195139))) (node (node (lf 837756402512576650) (lf 13825515598) (lf 7231952430489609371686) (lf 837756402512576650)) (node (lf 127008023109831) (lf 112155286732844) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 123157785346106) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 6936723446222775697420) (lf 3473719) (lf 3473719))) (node (node (lf 1035923583015338118) (lf 1008893184392282140) (lf 122060556140600) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 918829986595897390) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 9371954909019137376334) (lf 7584211023) (lf 7584211023)) (node (lf 3391851) (lf 91268994875406) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 107761669537806) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 918829986595848220) (lf 122060556173372) (lf 3154485291)) (node (lf 122609439662223) (lf 8264979110216524578862) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129454063665) (lf 9371972927815693402198) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403029131) (lf 3624239109) (lf 6125057705276382412822) (lf 10403029131)) (node (lf 31339638464533) (lf 15033171996) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 1080966172666970164) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 1022418280415428628) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 136348368306228) (lf 118757591285786) (lf 14161207443)) (node (lf 69823216705567) (lf 102265185058846) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926440472734) (lf 1144026463994478646) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260687) (lf 13959651408) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 16107217008) (lf 14765309990) (lf 14966579355)) (node (lf 14027399365) (lf 1080966172666970156) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 8855365009061525962828) (lf 893003) (lf 893003)) (node (lf 3260743) (lf 999902480764993548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 172037) (lf 3473791) (lf 84672327663636) (lf 172037)) (node (lf 90673421238059478307651620) (lf 139646432870428) (lf 14496235582) (lf 90673421238059478307651620)) (node (lf 62128917192777) (lf 8412643134799017001006) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 138553766936676) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098436) (lf 126452763508780) (lf 7674674279463350894614) (lf 81000834017453136398098436)) (node (lf 93696104703966975552176150) (lf 1144039658134208540) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068439) (lf 1080977167783411764) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007675) (lf 1022435873004388378) (lf 1007675) (lf 1007675))) (node (node (lf 118208171532435) (lf 136348502523958) (lf 828752495550857252) (lf 118208171532435)) (node (lf 13624729795) (lf 123155906297886) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 16912449590) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391773) (lf 7674485122781442850828) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 1135030260326170720) (lf 122057602351152) (lf 11208532131)) (node (lf 44535388872717) (lf 1135020364117164076) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 8486529206778466173004) (lf 1958059) (lf 1958059)) (node (lf 3490135) (lf 122060555780108) (lf 3490135) (lf 3490135)))) (node (node (node (lf 335879) (lf 112155286536199) (lf 96766955749396) (lf 335879)) (node (lf 97318524477583) (lf 12482723868) (lf 14765555780) (lf 97318524477583)) (node (lf 8265082710607389065360) (lf 138550143057966) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 9371981940512506298464) (lf 1859795) (lf 1859795))) (node (node (lf 6420178585566483398790) (lf 837765192095219717) (lf 936831192845123606) (lf 6420178585566483398790)) (node (lf 33539064422427) (lf 10603560990) (lf 33539064422427) (lf 33539064422427)) (node (lf 103972048137830297584074776) (lf 17046683700) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089087) (lf 124806381420592) (lf 2089087) (lf 2089087))) (node (node (lf 14563877015) (lf 1144016568389681157) (lf 120957285761060) (lf 14563877015)) (node (lf 56630687948871) (lf 95661135872044) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598382910851810972958756) (lf 8412634134196832010298) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3457327) (lf 82472767504396) (lf 3457327) (lf 3457327))) (node (node (lf 125355399856260) (lf 1135039056419192944) (lf 999902483717783608) (lf 125355399856260)) (node (lf 130306960662733) (lf 1135030259721961516) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389500973) (lf 9298122896727891165262) (lf 8389500973) (lf 8389500973)) (node (lf 3506533) (lf 990876589946519566) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1187973) (lf 927828393583034398) (lf 9932619796) (lf 1187973)) (node (lf 11216124826914660876304) (lf 13825064988) (lf 13959495760) (lf 11216124826914660876304)) (node (lf 14832836757) (lf 9372062977818008420398) (lf 14832836757) (lf 14832836757)) (node (lf 2023543) (lf 9372081023002843512934) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 8925921332) (lf 990893083426488346) (lf 1187981)) (node (lf 68723570860085) (lf 837756396002246686) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150593986187843141784) (lf 918836583665713206) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3547567) (lf 124809065988158) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 1080977169192976462) (lf 101166210285606) (lf 102264984453258)) (node (lf 8486466157489772093574) (lf 123151745187884) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108012517094375590) (lf 136351925076026) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391803) (lf 91268860657676) (lf 3391803) (lf 3391803))) (node (node (lf 3825541159) (lf 1144001175226662940) (lf 14899675192) (lf 3825541159)) (node (lf 100949364581849158054887438) (lf 1008901980485484590) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927727) (lf 9150621001731984375886) (lf 7449927727) (lf 7449927727)) (node (lf 3539307) (lf 999895883829346318) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 118756785979406) (lf 1597573)) (node (lf 12550791339) (lf 1026916379263352860) (lf 14899707964) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 9371783754641110941742) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191877809) (lf 9371981935014948159574) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476787339) (lf 112155286667269) (lf 6936723451720333836310) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 16643981340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110882003) (lf 963882476215304244) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164280) (lf 124804502716436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220629) (lf 139646432870405) (lf 10335617050) (lf 1220629)) (node (lf 69823216607263) (lf 9371783745845017919518) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144036915261587614) (lf 14362001462) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3227925) (lf 15235530972) (lf 3227925) (lf 3227925))) (node (node (lf 122606218076311) (lf 16643981319) (lf 7231952435987167510576) (lf 122606218076311)) (node (lf 1663051) (lf 13690830892) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 8855401037858544992332) (lf 909355) (lf 909355)) (node (lf 3440973) (lf 972854491232059404) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1220741) (lf 2953019397) (lf 7231862348601457147924) (lf 1220741)) (node (lf 1433647) (lf 117653515976732) (lf 14899019838) (lf 1433647)) (node (lf 123709085573325) (lf 117659421818926) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 138553901154406) (lf 2023669) (lf 2023669))) (node (node (lf 112159850864772) (lf 136348368306220) (lf 846759197478977558) (lf 112159850864772)) (node (lf 31339772813337) (lf 1144040757645852700) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 14362001460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 1022420480512458788) (lf 2072701) (lf 2072701))) (node (node (lf 963857191877664902) (lf 12482723845) (lf 828752498369429540) (lf 963857191877664902)) (node (lf 11953832472922519257092) (lf 136350046027806) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714764496) (lf 1080987063388209206) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309861) (lf 6051198665889813790732) (lf 3309861) (lf 3309861))) (node (node (lf 12013854883) (lf 1035953267547095140) (lf 999907980739133488) (lf 12013854883)) (node (lf 100344827885064449117683724) (lf 1080981565829988396) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056363) (lf 9371972922318135263308) (lf 2056363) (lf 2056363)) (node (lf 3342681) (lf 9396092940) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335877) (lf 1089564) (lf 999900282278576148) (lf 335877)) (node (lf 792729753094504590) (lf 1116994970222805020) (lf 114362497499206) (lf 792729753094504590)) (node (lf 8855446076609772716176) (lf 9371954891426951331886) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389599349) (lf 9150621013826612281444) (lf 8389599349) (lf 8389599349))) (node (node (lf 7600842271574514024582) (lf 11678048302) (lf 14765178902) (lf 7600842271574514024582)) (node (lf 94905178115550791936065562) (lf 1144001175226777630) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885015) (lf 1135030259721961524) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884832075838) (lf 124809469362224) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1515673) (lf 13691297868) (lf 6936768496512700645414) (lf 1515673)) (node (lf 98531217821735768226848774) (lf 963865983540641836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820260004) (lf 7896134307331279798330) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244337) (lf 693631315408535564) (lf 3244337) (lf 3244337))) (node (node (lf 88858040197222780681601030) (lf 1144052852877934716) (lf 122058139222072) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 1117019159478976556) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 126457662455886) (lf 16175177933) (lf 16175177933)) (node (lf 3424615) (lf 7674584203072756809742) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1253521) (lf 10604306462) (lf 999907978860085268) (lf 1253521)) (node (lf 16174686377) (lf 1080977167783411740) (lf 14496366680) (lf 16174686377)) (node (lf 16443482309) (lf 113254932594740) (lf 16443482309) (lf 16443482309)) (node (lf 8121147447) (lf 1022435872064864268) (lf 8121147447) (lf 8121147447))) (node (node (lf 1712273) (lf 113258623778868) (lf 846761399320805402) (lf 1712273)) (node (lf 33538661785629) (lf 1144001175226843166) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353229) (lf 1080966172666970166) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 1859646) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 14362386518) (lf 103365233573926) (lf 33537050976269)) (node (lf 5436416071) (lf 102258474139692) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498665) (lf 8855446063959214129210) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522875) (lf 990888684440387596) (lf 3522875) (lf 3522875))) (node (node (lf 7046766629) (lf 102258474057756) (lf 122058407657532) (lf 7046766629)) (node (lf 122609573945547) (lf 837765192095285294) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175194343) (lf 125358687682646) (lf 16175194343) (lf 16175194343)) (node (lf 3441009) (lf 828740403741523982) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 103363622961166) (lf 90119)) (node (lf 11879653543) (lf 123151745122332) (lf 107764756545596) (lf 11879653543)) (node (lf 131406606508239) (lf 1026916379263418414) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040911055) (lf 139652339056726) (lf 16040911055) (lf 16040911055))) (node (node (lf 1646761) (lf 1080950780913909790) (lf 122060555845652) (lf 1646761)) (node (lf 3959857203) (lf 1008923970718318620) (lf 3959857203) (lf 3959857203)) (node (lf 990910679371776148) (lf 138546787041332) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986798647) (lf 124809334865934) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 125353251864628) (lf 10335272986) (lf 1812127763)) (node (lf 16980091067) (lf 10603642910) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862863) (lf 963882476215304246) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195149) (lf 15235334214) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 15033491552) (lf 91266444935206) (lf 1302559)) (node (lf 7047028805) (lf 138546787041324) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 9298239979323086733370) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178821) (lf 7674674273965792755724) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3473789) (lf 9530310670) (lf 1335435)) (node (lf 33538393350187) (lf 112155286732828) (lf 13153894462) (lf 33538393350187)) (node (lf 1712209) (lf 8855355985369596788782) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 131956428636256) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1155085) (lf 1089580) (lf 91269531746326) (lf 1155085)) (node (lf 34638441930791) (lf 1080987063388209180) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 1080976068271767604) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708437720) (lf 1022418280549646358) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 83572884127876) (lf 1089590) (lf 6789194542823244169252) (lf 83572884127876)) (node (lf 1515697) (lf 9150512888952648220702) (lf 1515697) (lf 1515697)) (node (lf 193520556769360) (lf 1117010363385823286) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211543) (lf 2056414) (lf 3211543) (lf 3211543))) (node (node (lf 1302673) (lf 17046683653) (lf 846773491130138672) (lf 1302673)) (node (lf 13893198019) (lf 1135019264605519916) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 131955086458956) (lf 1941731) (lf 1941731)) (node (lf 3440975) (lf 108861046964236) (lf 3440975) (lf 3440975)))) (node (node (node (lf 319495) (lf 8925904924) (lf 747678906165018644) (lf 319495)) (node (lf 34637904994319) (lf 131948911968284) (lf 7969930296323065118788) (lf 34637904994319)) (node (lf 132505178595473) (lf 9150548926545760272430) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056439) (lf 138555109113976) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723237347941498886) (lf 95661001654277) (lf 120956345892886) (lf 81605370723237347941498886)) (node (lf 11511025036863824265240) (lf 1144050653250650140) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348809) (lf 1135024762163740724) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 15235055652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893719) (lf 1026922976333217797) (lf 103365099356196) (lf 5972893719)) (node (lf 13758963909) (lf 8855464062964560855070) (lf 13758963909) (lf 13758963909)) (node (lf 1859779) (lf 1144040757645852726) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 7674512144379207122956) (lf 3440941) (lf 3440941))) (node (node (lf 55528894341157) (lf 1144039658604183652) (lf 118759067680816) (lf 55528894341157)) (node (lf 121510062301387) (lf 15301640236) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389533805) (lf 9372026965513663807564) (lf 8389533805) (lf 8389533805)) (node (lf 3473761) (lf 81373390077966) (lf 3473761) (lf 3473761)))) (node (node (node (lf 598057) (lf 131950321729564) (lf 846758100785922068) (lf 598057)) (node (lf 1071952929991475342) (lf 1026932871938015260) (lf 13288407110) (lf 1071952929991475342)) (node (lf 14430134467) (lf 8855473078959908634670) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 9298276031209849946212) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473613) (lf 1080959577006932014) (lf 990882088310046746) (lf 3288473613)) (node (lf 1126003273486450842) (lf 7895990176750040891422) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101272265) (lf 1135032458745249844) (lf 15101272265) (lf 15101272265)) (node (lf 140204511772894) (lf 15235219512) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 85231410240267290920763402) (lf 1144026464464650316) (lf 96768163708966) (lf 85231410240267290920763402)) (node (lf 118211393151171) (lf 1135002771930857516) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 8265105217603160948794) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 7231862344203410636812) (lf 3473717) (lf 3473717))) (node (node (lf 8486285992611741450374) (lf 918821190502694940) (lf 936849884542795832) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 1144052852273938476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 8412724217184495861838) (lf 1957999) (lf 1957999)) (node (lf 3260777) (lf 990883187016384526) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 9529966606) (lf 548875)) (node (lf 12416589993) (lf 138546786959388) (lf 936852083566051388) (lf 12416589993)) (node (lf 113813078204559) (lf 1144009971319881774) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 8486529212276024311894) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812045835) (lf 3490021381) (lf 9932963860) (lf 1812045835)) (node (lf 102266595197074) (lf 1117010363385823260) (lf 102266595197074) (lf 102266595197074)) (node (lf 1098999269854576788) (lf 12482723892) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712130775) (lf 1022399588717477908) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 126452897726516) (lf 999913476820959258) (lf 14161191059)) (node (lf 69823216705591) (lf 1144001175226859550) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579551) (lf 1035940071326974006) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162383) (lf 124808529248336) (lf 3162383) (lf 3162383))) (node (node (lf 34636696838159) (lf 15435874309) (lf 936839988938145830) (lf 34636696838159)) (node (lf 13490512069) (lf 12482723884) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 7896134317226884448332) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342661) (lf 7674692288364302270476) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 3383707) (lf 6789095454835348815892) (lf 1597603)) (node (lf 33538393350157) (lf 123151745187868) (lf 120960238354494) (lf 33538393350157)) (node (lf 62127843434513) (lf 7896134300734210031662) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 126459138850916) (lf 958563) (lf 958563))) (node (node (lf 80999653353768227677749252) (lf 123154228576300) (lf 96767089967126) (lf 80999653353768227677749252)) (node (lf 34638307680279) (lf 1080989262411497500) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211661586583) (lf 13825065012) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905573990584) (lf 137999044558874) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 84023517546404981246148614) (lf 125353386082358) (lf 792723701350400036) (lf 84023517546404981246148614)) (node (lf 5570601027) (lf 8855401012569777553438) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179345) (lf 15435874358) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 6124958620587021942796) (lf 3326231) (lf 3326231))) (node (node (lf 123155906756752) (lf 1026943867054456837) (lf 103365904662576) (lf 123155906756752)) (node (lf 44535388921925) (lf 1008919572671741996) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958115) (lf 8412724216084984234060) (lf 1958115) (lf 1958115)) (node (lf 3342673) (lf 114358605185036) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 102263507337244) (lf 7674638249566820237332) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 918836583665713180) (lf 972885278631592004) (lf 91277957943849737030778894)) (node (lf 132506252353737) (lf 126455514972206) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 8855464099248444571744) (lf 2056419) (lf 2056419))) (node (node (lf 113811198713999) (lf 95666437537838) (lf 999907978994302998) (lf 113811198713999)) (node (lf 136351858360472) (lf 86865042833438) (lf 136351858360472) (lf 136351858360472)) (node (lf 66526963769369) (lf 16107044916) (lf 66526963769369) (lf 66526963769369)) (node (lf 1139548161054572732) (lf 124805710676006) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10268893333) (lf 1080966172666970117) (lf 107763145932836) (lf 10268893333)) (node (lf 1630279) (lf 9372026940224896368670) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 7600977394952135344186) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359023) (lf 6936651388628737638412) (lf 3359023) (lf 3359023))) (node (node (lf 92370051022980) (lf 1135033558995271782) (lf 846777889176649784) (lf 92370051022980)) (node (lf 121510062301381) (lf 16912449580) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 8486466157483194499150) (lf 7315693645) (lf 7315693645)) (node (lf 3391845) (lf 82472901722126) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253511) (lf 139646432673799) (lf 120956211675156) (lf 1253511)) (node (lf 11215841098488869093392) (lf 1135019264605519900) (lf 14765654096) (lf 11215841098488869093392)) (node (lf 14832787653) (lf 9298239972726016966702) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 9372026979807314968678) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187983) (lf 1144009971319816199) (lf 792718200973688858) (lf 1187983)) (node (lf 1548349) (lf 9297942726354516951070) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1144046255204073524) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 16845865020) (lf 3260675) (lf 3260675))) (node (node (lf 86871821664394) (lf 1008919575289135182) (lf 7674674288259443916838) (lf 86871821664394)) (node (lf 7896134315035445444742) (lf 113254932578348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 125356808634426) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277113) (lf 747674508118507532) (lf 3277113) (lf 3277113))) (node (node (lf 1384489) (lf 1080950779503951900) (lf 120958627938360) (lf 1384489)) (node (lf 1695823) (lf 927837185984856110) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 8486529207877977800782) (lf 7584210991) (lf 7584210991)) (node (lf 3441003) (lf 6936768483318561112078) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 999907978457432078) (lf 1138821)) (node (lf 3959791659) (lf 927837185984806940) (lf 120958896373820) (lf 3959791659)) (node (lf 131405532684431) (lf 8412553062806469427246) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 8855473100950141190230) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476770955) (lf 8925921324) (lf 6936714444521079078934) (lf 11476770955)) (node (lf 33538661720085) (lf 15301640220) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 1135009369000722484) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 1022420479438716948) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 136347495333895) (lf 122060555894810) (lf 12013756563)) (node (lf 34638307647519) (lf 8264979101420431556638) (lf 34638307647519) (lf 34638307647519)) (node (lf 1144037465621446814) (lf 963883575726948406) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326223) (lf 124809335472216) (lf 3326223) (lf 3326223))) (node (node (lf 10671546511) (lf 16107233392) (lf 14899527718) (lf 10671546511)) (node (lf 14564270277) (lf 1135009369000722476) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 9150512914241415659596) (lf 892971) (lf 892971)) (node (lf 3342663) (lf 846753702739410956) (lf 3342663) (lf 3342663)))) (node (node (node (lf 303109) (lf 3506559) (lf 6125057704176870785044) (lf 303109)) (node (lf 90673421238059478307651596) (lf 102258474139676) (lf 14899970110) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 8486430111093989425198) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 139653278580836) (lf 811059) (lf 811059))) (node (node (lf 79174300680324) (lf 126452897726508) (lf 990893083158052886) (lf 79174300680324)) (node (lf 93696104730988573316399126) (lf 1080990361923141660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 1117005965339246644) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 124809469181978) (lf 2072827) (lf 2072827))) (node (node (lf 711652314142883974) (lf 138547391594550) (lf 7231952429390097743908) (lf 711652314142883974)) (node (lf 14161600707) (lf 125354929586206) (lf 14161600707) (lf 14161600707)) (node (lf 15101305049) (lf 17046683702) (lf 15101305049) (lf 15101305049)) (node (lf 3490077) (lf 990869992742436876) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 1135030260460388448) (lf 11811668016) (lf 11476967587)) (node (lf 59928551661581) (lf 14362001452) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859787) (lf 8855464088253328293964) (lf 1859787) (lf 1859787)) (node (lf 3178841) (lf 120955675148300) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598023) (lf 113258757996572) (lf 828743699457835028) (lf 598023)) (node (lf 131403519221927) (lf 1008908577555300380) (lf 14899773508) (lf 131403519221927)) (node (lf 8855378520966094717072) (lf 139649654702126) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859763) (lf 9298240000213807661152) (lf 1859763) (lf 1859763))) (node (node (lf 7600770206283894702214) (lf 837765192095219719) (lf 114359276273686) (lf 7600770206283894702214)) (node (lf 94905178124558541550665770) (lf 1080950779504066590) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900407449987383320) (lf 1026943867054456884) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1720444884832141422) (lf 936845486160740400) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1253525) (lf 1144016568994218042) (lf 14765293604) (lf 1253525)) (node (lf 98530627489893313900199942) (lf 837765192095219756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 8855355991966666555450) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522863) (lf 6789095450437302304780) (lf 3522863) (lf 3522863))) (node (node (lf 125355601207428) (lf 1144046255673950320) (lf 103366441533496) (lf 125355601207428)) (node (lf 121510062301325) (lf 1144037459110920236) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 9371909873022863589454) (lf 7315497005) (lf 7315497005)) (node (lf 3539301) (lf 999883789201260558) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1253509) (lf 963857187447488517) (lf 7305793440084505690132) (lf 1253509)) (node (lf 11879702697) (lf 1008919572671741980) (lf 122060556402776) (lf 11879702697)) (node (lf 16443449541) (lf 9372080992216517935150) (lf 16443449541) (lf 16443449541)) (node (lf 8523817079) (lf 9298276037806919712880) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 102263507337268) (lf 101165404979226) (lf 11879456909)) (node (lf 33539064438813) (lf 10603626526) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305037) (lf 12482723894) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 16846127166) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 1117005966212005966) (lf 846767993571999782) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 125351036878892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 138550948364346) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 6789194529629104635916) (lf 3440955) (lf 3440955))) (node (node (lf 7046766631) (lf 95660598984732) (lf 12348883000) (lf 7046766631)) (node (lf 12322920481182758551566) (lf 1080959575597154350) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 9298239990318203011150) (lf 8523735119) (lf 8523735119)) (node (lf 3285391) (lf 792711606722494478) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 122060555796494) (lf 1138823)) (node (lf 11745452171) (lf 1035923578652311580) (lf 12617318460) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 7600977388355065577518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057660081) (lf 9298239994716249522262) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624270987) (lf 112159112134700) (lf 7674593214670058078230) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 16912449564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 13690830900) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466033208) (lf 15234924564) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83417800140907063963435012) (lf 139646903238708) (lf 6789149506826970382372) (lf 83417800140907063963435012)) (node (lf 11732412989545260630046) (lf 112160789856286) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 1008923970718318646) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 15235514472) (lf 3277077) (lf 3277077))) (node (node (lf 122606218076303) (lf 16912449541) (lf 990893084902883376) (lf 122606218076303)) (node (lf 5302231115) (lf 1008918473160097836) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 9371909871923351961676) (lf 811051) (lf 811051)) (node (lf 3457357) (lf 120955674804236) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1351813) (lf 8925839388) (lf 7674584206371291693076) (lf 1351813)) (node (lf 26941189349415) (lf 442396) (lf 1818686) (lf 26941189349415)) (node (lf 132505178595533) (lf 8265105211006091182126) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056437) (lf 139653412798566) (lf 2056437) (lf 2056437))) (node (node (lf 1171471) (lf 138547391594540) (lf 990895282181341206) (lf 1171471)) (node (lf 66524279136309) (lf 1117024657037197340) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 1008923970718318644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065756268) (lf 124805576114212) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963857191810515078) (lf 12483338298) (lf 101166076067876) (lf 963857191810515078)) (node (lf 11953940559313576148996) (lf 138549069316126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827491) (lf 1135030259721961526) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 6493920523659648335884) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 1080989263820882020) (lf 108863462883376) (lf 12013887651)) (node (lf 12249124497688531386380) (lf 1117010363385823276) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1663147) (lf 9150621000632472748108) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 7674512145478718750734) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598021) (lf 1105948) (lf 101165002326036) (lf 598021)) (node (lf 1071953480082866342) (lf 1144016568389681180) (lf 118760544075846) (lf 1071953480082866342)) (node (lf 1728595) (lf 8486529190285791756334) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 9298194966416557129828) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 1008901983103090734) (lf 14899396630) (lf 1187857)) (node (lf 103916399648939) (lf 783713200071098398) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384921) (lf 1144037459110920244) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 15235153968) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1777817) (lf 13690830855) (lf 792724798043455526) (lf 1777817)) (node (lf 127007083520195) (lf 11677319212) (lf 127007083520195) (lf 127007083520195)) (node (lf 1062975421309026468) (lf 113262180548666) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309873) (lf 84671790792716) (lf 3309873) (lf 3309873))) (node (node (lf 88859811084653856798556166) (lf 86864371630108) (lf 101162049585208) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 1135033558256893996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 131955220676686) (lf 16980484325) (lf 16980484325)) (node (lf 3457383) (lf 999889286759481358) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384593) (lf 1008893186875850782) (lf 108861583835156) (lf 1384593)) (node (lf 16174686353) (lf 1117005965339246620) (lf 14899970152) (lf 16174686353)) (node (lf 14832672917) (lf 117653515976756) (lf 14832672917) (lf 14832672917)) (node (lf 8523800679) (lf 124809469067276) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 425989) (lf 103364428267546) (lf 14027202705)) (node (lf 68723570810925) (lf 837756396002263070) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295948) (lf 1116994970222805046) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260681) (lf 15235317828) (lf 3260681) (lf 3260681))) (node (node (lf 1279055281468424212) (lf 1008923973335646294) (lf 882796790993633318) (lf 1279055281468424212)) (node (lf 5973286983) (lf 112155286749228) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642343) (lf 9298167921729048674362) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309885) (lf 792710507210866700) (lf 3309885) (lf 3309885))) (node (node (lf 3825606697) (lf 112155286667292) (lf 103361072840764) (lf 3825606697)) (node (lf 114912858300559) (lf 918829986595913774) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734831) (lf 126458199326806) (lf 17114734831) (lf 17114734831)) (node (lf 3457393) (lf 101164599672846) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p33885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dca9d8c28f0cb54ebe35a821906160b5a9d6c83926654eae14e87d38fa620043b353a98fa2205c3a351738b6a189a6a6c7550ef107c60f88ece816b01a46a680b4a0f318042228620a0ef17fc3725049807a010482490770ace41e28b6c03f0082447c8b9854f22d94e9e2fe8572a74b00f4020848b098a14829d1c68f09c21a9a9d0c60304f6188a9cfc5430cd6156a9cec4dd09714e5e40087d28dfb203c37e8068887310e49cb8068a7371f4440b882490371edc392c81b0e4913ce2798088921f057448748059046201431d4f09892e25a2780c7b90e37207438d4ed385ea2e42764cb7b05ea2e626a6c7070df52e4e081812c96ef055409b445188a202224e9c8170ed5201e40b88070c751d8e41187628e1f206c38749cf86163532383c81d0e0d25360af890f81f6022245bc30f0626303231fcb771726193c32385b10c7e188c31086a9273a083c07f88b7121e022497380510ae63b4c4e748b7916e243e01f80411e563b242a78f00916f03fc31f86470d52083c9ce86b90c9e16c435d808925ce008c028857306424e6c769894d13a6243c49888b7038e0bd418791409da73cac76985671e112dde5c9864f0c8e16c431f939d16ee188c310855b0d52157410780ff00820224011939b841e073a5c9c6470b6218fc31083990d4d2dde9cd86bb1c6a3bbc5bb8b9319252dde17a8b7699cf03f40444b7799ce0be45bb539d8c8e18fc35381610d512e4e17f8b92931b26344c58088a7371aec184539989ae1bfe03486ff0f754e5e37e880f0f594e561908622a727012c1334739901e1ce24e4c9c7139202220b9c161011105c60b9802502e14e4613f827d0111123e3018262890f121c321848ea71f0cdc1988484a71b0a34145932aa5931ae4964538b8d721a4430286e4a7131ad418787c8856f1a2415b52fd8d6e4bf29b0d3610dc91ec640b87b0a70f153c8a853858bda10ac2d187ed07e51eae3e587aaa707058410780ff01114e063c2877ca6ff1db49bec8010fbd4dee284928ea6031ad41879300a6f31ad4144830d05ad20b641687730db31acc36c863505ad4dde95d881ea56b1aec95a53758f364dce41187c28f4720bc3d152f98a824be29b8c67f0be21b5a9b7c0f101ad0ade09482b6a6db0d542b4536b833e026c0b752b5a56a0b92366c5db0d994ade2eb80ad256d4da621f841ea6cf109c310473190361cc29b2c6ff00d11fb63f688230f491dc63df87708dd31aec37446f78dee1d0a9b1c5dd0c414d8632682e4a6bf17ac36b535d82ba0b3a9adc6030c4d1fc63f885a28dc717fc37153598c06097a9abc6930dc51bc63788820a6ab1aec10e82e8a6a708742e0535181a610829a7c34b07c54d3623084bca697191432c84888dbb1acc36e5349810202140d753478c021882955c6bb25554d162ff86e888b311643d147c98d061b6a379c6f30f914d0e088813ea68317ac98e533f83b6461299ec4ff25014cee3388488a61b1754986533988c6119401844c18d761baa176c6bb05d912ee260864b09754cde2fc86b30d060c6436c533587520e9c01853338d6619fc2f886d8a66315042b6532f9f4205f48fe532d840a15723f5c6f70fd6168a275c4eb01114cae1d283a300614ca6016816ea64f15e42b553258fba20ca991c5470a9200c2990c6810dad1e7e400879ea63f13ec2f186d0a63b1a0c36b531b8c324c6641088230ff54c5e94587f88e9f172c98186190e9e20bc3fc53158bd64c4e35986d8a62317842e0530f8a8619bc2ef855ca61b1b1440f930b8dee20b436b530981a64c1e10e8262a60b09b430d4757a5f620b237ac6f50ead1d4e3a987dd902e1f72981c21504da092a948d2910b454be61aa856c8dbf1b7c97c824aa6030a2416b52ff8b2e168430d824107ed1b5e35986d6a5fb13e433886caa5f720bc40f475590021d5297cc755100220d297bc1e50c1207a297ac04f03ca182496952f3859201a43b786ff8fee1bfa978c33106e1074601f820503a1043e087810d0cb502de30180bd016e177404c821f0b814bbe326865909714bb624e84a30cb507460da81d0a5d7014419a83a106dd4ba630383a10b814b7602792dca5cf013c1048088a5cb042c09352e383fe0b1a970c00d000207ec0e452df8216056409352dd83d200bc1b944ad896212b432d52db8722100422d52d98a8a1ae4348865aa5af00ec05b52d5864e46da968c04f25a14b4e102804f036a07a2968c1e900360222967c04f040e07aa003c00f000e000403483570df21e4640d8790a59b1ae434592c8a5971bdc40f86c6a593183437252c78d6e177c33786cca58b0b2c1668088a5871acc341831b0dbd1e763a3879d25834a742d083c0a57f1e842d186f30fe54af63078424a57720bc3b952b9a54a148222cc82f0f81114e229808108b14ade214839f077d4ad632286cca5670d9c01852b18852149294ec5d725394a5e29f86670ba24a5a957c6bb060e1b342d682e4a55b150c2ad52ab85ce0ba432285ad0da54aa6394880f0e254a9e1cb86a6a54b4a2c3e046cf8d6e1b3a951c5430696158a950c6650baa0bfc360529f90621dd64118774a53b02b411c529b850e0b5a94cc6b70d994a5e0e38556a52b10a429052938d6617e410a86d90b4620c4948c8230fd94a3e35c86e8a51b0a2c0f4528b905e20b2944c0ad03014a1e1cf835507e5) (ReplayFast.packedGroup 6 0xe7c9c248178bf64bfa36fc6b30dbd205602593ce901f1ac4986474f84da1d3a05bc03b016d156e2a1855a901b1a149b6480b8d724d82404c5f3250d20061e393c28fff15049e047f78d6a4a6a3fac04517251f9e107890e8fcb17bc98147c98d661f2216dc6b505b5154629f8550823f00d408f45698a8215a20e5c0370395072601b81c8867b00e419e433f80720cfa059c033016502be01980ae816300cc058412f808a04ba096c045025904c60228130825701140954123806a048a061c0430185031e02180c6818b010c06240c9808603220efc04703bd077602381dc824b00d4092434180720d020e6c0370399048601a812086b301241ac435b80920d6a1abc04906ad0d76024835c8db71acc36d456b8a8215aa3a2c8230e891cd641187348f37208c3cd47cf90461f3a3ecc82f0fb100563fb80148f1b1fdc3c647418fee1d0239dc7f70e751c2e3fb870a8f971fdc3f347158fee1c523cac7f70f291e2e40787e48f0b203c3c5473f901e1cfa394c80f0e511c76407871c8ed31e143b4474d8f0a1d323dac7cb0f691e863e587a08e6f1f2c39b47f190021fc23f4c8010ffd1f4640b88148ecb205c3b2478f902e1f423c1c7830f1d1ef63c187bc8f5f1e0c3d747978f061e5a3dfc7bf0fd11e063df87808eff1efc3bf475f8f7e1d7a39ec7bf0e791bb640e86ec8f1320743c4463b901a18ea3f9c80b0c751fbe404863a8b471fd42d147038fe6168a380c7ef0b4501a638180688df71c0403446f98df601a2377c6f900d1005637780148ddb1bb400a477d8efa1e1441c9312a64f17a42a0932685af1ad416b42d98d6a0b6216ec6b505b91afe35886be8d8b1ac436245538a7e154a2aac53f0aa9155e29f8556866b014419a53ad80964eb288fc547223d2dde0268b76a7731ae49dc50778d7241da9b7c04b26dd438e21f90e2a08f1774823463f8d6e18fa9a2c6b926891b3635b86cc8dc71ae437146e98c1a1ba29abc6b926ad4bd610292f4a5ef013c97b53d981ee4b5a996c54326594bc602892f0a613183c9845343809a4d0a98fc6b7263d4f5e2fb9320a5bf00f496f52e5807a4b929eac09525ad079602781e483cf013c0f341e9809e07a20f6c04f03d90dce028837286ef01441bb437180a20dc21b7c05106dd0dd602883748dcf1ae437346e58d721b92375c6b90dd507ae02781eaa51b013c94640bb807602ea19cc5470671049e01e812681b3012c06c40dd809603722bbc5450aed04e602681388277013409d413f809a04fa09ec04d0279036e02580da81ab012c06a40d78096035a05cc03b017102f601d80bc826f013409b455d8a8615722b0c5430ac115d62a285748ae715142b945718a8a15c20e7c03f039d075e01f81d683a700fc0e941d5807e07521a6c04106990b9635d82e485cf1aec17342e98d760ba2175c6bb05d54a8635892a08abf150c2af45638a86158a369c6b70da51b4635b86d08d971adc36553bf80964efa9e9c5d9273d1fb63f685a2a7a308bc1158f6a887303ac1be8438a79f035404e809f813e17029e6c4c921b14f2e8e691c70d3246929e4c65b02364f129e3c46708d200c29e2c5b90b6e029499153c387fa14ac22a53c18be215aa9dfc0f307fe4eb219ac33506e14ed632086490d4d4eb604f80d6a6e7012c0278260a59719ac35352a78ba2071c11a527f80a212ea929c39f08520fda8bfd00f048a46228b5d27f22a6153c929455b8cd64a9c2ad515f8d1e12f432186aaa2471a3c33684dd0d551abe230848a8d5b1ab431e86aea23f0e4c1cb833889e713c4279446f8cda11bc32d50e38c020e84210507da1063f0c1f8907ca12b065429e5049803e00840b750478c0210fc31350378cda13b43534f618c02111c31344438c02110c310406ba74201aa471c77d0f0a4eb2467c6b1259522d694587cc9117225c446830b11351f7e2a085f50d0e1f7a3b9c66304320c4c3b9406b8c7e01ac4d0482d8a4e20869b988208fbf076c2b547738bf21dae358882c8def052497946c7807a01049da456d8dee1dca035c06b00f2006c0f293a7007e00ec020939f27721f7c2b686c705fe232448f890d0632076c89182311edd1b1e01e803f111a230444888b50632076c8918297208d15b603580790036079401d803f008215b444586830d8e2324483890d0bf2085418c853f03b645fc8918f6f0a9e08b42b587538ea6092a363c06b00f2006c0f2803d007600fc36388e3137a0c640ed912322ee3dbc823822d052a457c190916a8d8f17540e382850cca01ac03c801b03ca00fc3b586c7053a0a9c89246c78d621da43c2882b0d8d222e01e803b007e23b448f89c713a2071c0ed9123224240dc7b08317111621b40bb90e303220c8c84a82a9223d15b6358803f111a230444888b3116a17e418c86830cca17340ed856d22451f7e49688f5119e225c2e681c7042a0bfc3ef8235119e01ac03c801b03ca00fc3b5824322491f7e358874d0f0a20ac950476b807e4532360c761053a0ae4354456d8d820a1429f8827104a200440b87df0ed615b42b582b3069e153c14a9048a77b198c2e693bb8d621b029d3c545274d4ee634590768ecf1d9c3a4c8010e914ede8a39069052a475a9dac4e9090d1b0e35886c2a537086494d53a78d1a4e9a9d9c5fd0c454bee0e39130905b1b0497d882c8f5320043d452cba596)) (q (ReplayFast.packedGroup 6 0x77aa97c15304120b3aa96c03301d21bbaa95c5ad0b7e0fa2477c02b004e05d246bc7890682152c0eb475f8f2e1cba211c32d0679107620e842284e31bec3af827091a323bc46b830f11a154a604184f4aa4f03fc22e552580fa13d2a91c3d708b954861e4845c802304ac00881dcaa3f18f43258488aa3b16942d983e88e471e0c391551b82be13d2a8cc61525094c6e043807f08b50f662e3931a87930f241ec85c08e7b07ec01b8045028a4d92390c4f50cda1a3432d447788da11dc32d470d822e196a0e4c1030241019e0dc81d280cb08140f2406380ca018c03381c90e7a1c843869517823e002c0575515895204eaa89c10502ee0482a88c40109660dbaa87c09501715436050816eaa17023406280b10e231c1c3885509823e537409655078d261b92063c08d018d541604980ed01ad1b6694592bb0db1540e3f88779106a1b6231bc6330c6e540698994ffa53e0b5a959d3c729de12e409a92b2a9fb082c0e9531ba6361afa009d36500d21cac3cb812f00260d5aa7dc7d10d3953e62fc8c4aa9ef4e6c2a846358c6a0b5aa7ac091018953ce394812aa9e31bec3df8590a9df4f1c25e4823871e208aa76c7d1106553ae9528524a9d30c0ca73c5d50d8953963ab86c4a9c703d405e54e182a204f2a6fc0ef01b5537638d8726a9b702540b7547f81da02f29fdd3fb28fe391454d83071a620c6c9008ccf05fa2f2a9fdce43030e4feaa6cc5f9262551fea3d947ea9af1d9414f4d9d88523672a6ac1fd26c951fe0c3947ea9a7087496494d18c9a0bb2a67c65d0d85533617382e90c9a16d437254cb843a0bb2a62d3652989532666d8e4f038e2f4aa63c6770db553163dd84d2a987174c3624d63822204e26abcd630852355aa60c5b505d952fe26286a6a97b070419d8562a97719dca5146df8bf21b7aa5cc0ad078152de303869506da15c2a5ac1c70cce154a3e4c31b0f9152ce18e86daa9630c742fc86dca8f70c1ca3c947b253152be33c8806a95b03ec0d754ab838e0a72a4cc5d3293152a634584e90d4d529e65384291969529637893ba8deb0b8432d45a381820e7c12786f50b45528e35f87570db54feea3f8b3b1a624fec722831b247d4fee59d93fb062e1ba462853fba942390433e8ccf17960a1415f92a1104a274c94782b30c164fea9b0c4dd0cda11843479123097a196c1669360a8ef1b9c947864d28ed51063359440a9431a2c373533f862e4cfaa4fc60d0dd552762ea86bea86b1994a1a52c38bee4b0aa3fc52d28fd4fee9c58e3903b2076c628860d25920874326826704be4fec176547fa8fe2ceaa4dc14f026d51fe721947f1a62391418d87c910621bc454d948f199d52662ea8ba2a92f4c943ef54958d2a15ca9bfc68703b61f7c9bf82b2a9270c346c4549184460ba2a47c3010cca1b0aa46c7d10d3d51fea3f8b3aa9171bf438954878cba4fbaa3fcd3109fe390c54d947f290e35cc0b8830d02ca441aa43ce410cba4e2c71c8679290e0bbc3618ccf104a0afc3e8941d29134fb47185487953651d46288317199e0c04900548582aa04f26c3c0f507cd33b6a428ced05e6361aa42c30105f63252a41c20903d5520603f8083035d51fe345866d0dca182c28a947d89ba1a9aa3dc5a50b5a202aa3cc63d0c8a1b94a3bc5b505c951d6306821d10152f8ea3a830105fa2f8aa3acced06062de2a39c15d035e01fc16754718ce60d32a37c461091151b624b9260a8d701f422e42d982ca0b62a34c151026d0b6e10b82daa8cf183c2e05465891a057c1cb84f4a8c717c4181880ea8c32084291545f90621bc435f545d8b9a198c35f545b85c205c206ec09d01b9516611082232671515e04b92d6a8831a34a2054559052514e39b8180a8a35134291544f8d221814375544d8f861f04378928b0d7e164c36b544b869e15c2a20c5710aea1694304932d28820792a24c7572775511e3048570a88b19a434685df26da157416581b9039d510e2f285c0a88306d42ae543f86620dba9fed3ef085220b227dc4fb27f950f63028691072615c2a1dc6050d2215c2a1cc4610909032e10f80cb04c550de9ee834d091605660ac940ea86b0c049dd5433867a1e0c03454318bbe19bc365542f8cbe1542a16c80d28571a6ca14c7d91021509e10e8266a803177ca00542581360352a11c6f1102550860168370a83f10a4939541d8cbe15ec34e541b84c6099410d81e8a8331d7c37d541782b2049aa0ac21d05c9504e0e386c0a823026c06e53eb8bc24faaa07c10f024d503637d875f04e520be4179284a81717549dd5409840607d43ff54078dda1c42a02c12f0e4a1bbaa01c6732559500633792aca7ff1394356534f8bc24d3a9fec5e30d954fee04d936ea7f3026c06b53f78d161baa9fac4e90d594fce13c827701114fc6306928ea7df174c35f53ed8bc219cc9f5c34b25594fa634992c8901310a440453e7860e4b1a9f2c5df25f94f8e2bd9284a7c3178c94c53578c164d5a9efc4c924f54f762f184fd0d954f6e07e81aea79f128427a53c38de614829e0c60b0a0e1baa979c1ff25e54e1610581d6a6db19a43545361822604da986c111026d4c0e07582758df61d7c13a52ff89921a6a94dc20b039d4a1e3458b938c161baa487c0f101b510762d9841c905f47d434c927a90470cc41b946c18cce1b0221cc049087102d601980b4903b) (ReplayFast.packedGroup 6 0x1784951561b81c202c2b0cc5e10ab9585e01c838326c958561c98088abab0244aea4e4f9c9e38e2352c6a30d4a043ab09c18d2ba958460cc81aeac1f10540cd95049e03048478084d2ac1b1d7c1ad560ba55204aab04c15f2b95581e2b281e8ac0b009496b55fb82ee57eab01c02100320e54673560181ea4b5aaffc3d308a957f6306938b2b36097aafdc08f016157e60a282032bef04acafac2c92b831dc439655b382865704ad94d638322358aaf9c08d01c20312af8c5d90c4557be1c9836eabdb182c94755eb873214ec27a55e98032008404455e7802e007c04455e5873203f422a433386660d32402c8050fb64cc2af1c1270cda043aaf0c68f0d1a0dcaaefc049065a50caaeec6070ae5576e04b80990b81576612480c2abaf08149ee55d587e20312ae9c189048a030aa7ac18929e956c601a95b0aba300d40a583892b61573e27c954aab9b118426155cb807603d4044440b87fe102c2e055c986f60cb41ab833d0f121e4a9abc65d277541e62859356882f176483c440f881e105c2e0425384a609642e0423b892e04b2119c2330b2e08eaae3c52d035d535601b8147008a0e34a6a53ad88224eb2ae2c41527f1570e23084dd0cda122aae0d4dd024100163ca9365000a0d5aadfc09d04a60362adec38f082a50faaddc25503ce009c06c55b980720e149b24ee18122030a75dc5530f9e1f6a748ce911d763b8414b8e94ab6f0a4c0a4811eab6b050cad9c103025556be2bc8dbe83e356bc0f88ec4ab634d9438f8120a9fb03b404980d49d2f150c2a494fc9d2356c474b82911d2156c614982951d7956be0fe81f71d71545e37e86f90e121c6ca8b55ad803e01b405c55ab81260362422c393108956a655f8f289d13091474455498b8a552255fc5430a8a2afaad3c5390d95567639b877a903704b440d84d0957f2afcace8aad8afe161455655a581c24d924e1c14f1385568e38780c2ab43150c2a489089c9f15ec2bf8e4e8ec34aec3b0559f8c9219542a28547097e12f42008370ab3b150c2a29595956e15ec557553d8a8a15240f448458a8a151c25083729087210c4228088aa5f0f3ca91c39506992afe2a1854515732ac455f857915714b76288850f0732549422d434180d21e0c1a04eab872a03e41e9845c9d1b03e4a91491787261a9a484c20d03a51bfe333854f053912de7818f19092e3aaa21cc3f1087112be07f845a890717ac33b931280a701140298fce80af1bfc26840558b4a16b413140539d1a3a2c024804720323fb4257856f0906014c35386a9095254f2029ce8b1d1a011c7f68049203212bc2b78483022a014ca8a901c80a712dc2a580471fda54bc7ff8e8b1d1a012480c84af0ade120c08a90270aca015c02a86990b1a1f2c3dd805302a204ea25bc0471fda54bc7ff8e8b1d1a012480c84af0ade120c08a902703a23f8c25b901d0d32245caca8295024e3f1a25bc0471fda3a2c7468049203212bc2b78483022a5452241c0492032011c7f684af204e15bc7468e8b0c8a19b4339952f03a23ffc7f18483203a11dc23d9015096e3f1a257c0471fda012480c8e8d1d1656740f4802b037a242425792dd027524260249019008e3fb4ace81e90056545480e92d31fc619b4a978fff204e120e339866d12121a6480a891709060a547e3551582aa5452acec0471fda4b4c7f180492032021c041959d203a12a41b9802d027556760238fed04123ffc8138083098a1a643568917052a3f1c4e1c109024d014e024901900a6015c24884a909a64072484c6990a9e270a3c6c78d0f7512de14a854f121112be25784b70cb54b76042808325b9566e10481e8ab3304240a7813aab2f15bc3535595829e054c7e382951ffd4f760da81ce9edb19c49ee4f4f9eda0ac47a7559385160884172512182ae049a872c433085a307a81cd0e51eca05dc81c5097a28244841589096ab23056c97245518cbe15428d5c68b0dc945167ca9145045a46aa6c3c0fd1b0d563e07a83e8ab1b03bca12461f8c3e18742e0558b809a012c0d1548da91a20caac4c6292b0f0c9c3565585a58a1ab2985c683262520469858810ab07122c1ee8488ab03512436b462ba72218a631585a50c5120362a0880caaff19a436644c18c161444260557da8461a6aabdc6930dcd50b62f685410afe50b2abcc153027955de3ec881eaaeb209c3f48616aae7161434d55718ce24a62ab7c4fd0da155b604a82e8a5d31514974556b86aa4342ab4c66d27b9559e40f928b26e14a8e33992a2aacb204c2a9556390261a6aab0c69b285215a2aafd3130b3a0b5aaaec69d0fa21ff2aadc5fd0c411fbe0e387ef272e154a3eac7a10fa95566a0b86aaaaaf0d549eb88350f520fcaaaac33b0771554e2f585c90866185aaa8c21705ad553e10b89f6aa9b0d2c9e955498bd619dc2c29548aa9719c43675549aa7e4c4aaa3c5c70d895516aa288348ff71f3c3fd54fba9f620ca2a8c5850aa1204e3e7881290071d3440155458fd21862aa1c5c70d7d4c5e98b86d6aa83171c33286beaa7f4c5c30b54ef88a611740798424826700ac012813329dd54f60a986a50d4654ee09d8115822a044c32d4797812603b496b47178f2e1c5aa9cc1e30c12097aa9bc10302450fb62d285b307cd0f961f685ab07c954d61f083cd0b8154ce145822105d554c61bd832d02421c8c19e41df8ace))) (q (q (ReplayFast.packedGroup 6 0x558e2c295630aa15c6635a821720a30e7c828571783b65ac2b8ac2bf23c15c4e33b935eae2317ac990570f8ba21c0ab86c27b208d4ea62e2826d296a4ea4953570b838e52d43e9c7d305451d861438217038e0b743b082a2ae130bcc17b8b74ae0f0c54aa8535b84f64d6ab82d6db1f655c0e14386772a030c4c2fc82192a015c061369544adff172c2e48b9eadfb16fc13147ef8cee1acc29f85850fdd1b462ed86d0adf70b743e6d2bb0f995be641887752aa15bde2fd839f0fd55bd637286e70c161452948c39f25215bce2ea96f18bf2574ab77c5d52ba55bb6073940c8fff15ec3ff56eb8af652d2b74c5f12661536618994d89c9b161472656e78b8a1fc2078c20701e15b9607780d6adbb5b7465056e3a426487c34c91d6adc319bc2ae56df815a3e02b6eccdb085632c2b6dd65b2d2a189ab6cc6930cb54dde2ed86ca9f23085c9bb4ee9a5161d0a0a7cee92d763e4209cc14f02715b5e2fc9448adab034c12e56d38fa25aba31dc6b30c75167e3bb859e8c77166431d88072702167e419955e8b33167c2cc53538c064d4ab68c64309855b3e28786e6ad9b0b8c2e056cb8bba10fcb4e56c9866e0dbab63c43f2d8b0e841f34b938a222e4a5eccbd90af62f6ab60c6930c1a5b02b61c511289d5b0628786eaad7f010401f8562a95f1504a5756bd8ed220aab5dd5db01755ae60b28aa0ad6f1a342b856b583ba1d0439556b383b61f92b58c5e90afe19e42b553f9a7f2098ab57c57f0cf21a72b56c5e10abd4ec6016802f27615aae2159632ad5315042f987f09007200c30d4119823205d2b53c5c50b0a185ab52c7810e591fee3fd8616ad47082412e47018f1e1c02736c3a11cd95a860b28a9e87630ec430d569f887a5a761d083e8ad3702b42eb8236a1e30e7c1e050efa09a43bc0bb8f78a0a3175c3f84e7783b61fca736c43d0841398e73b8e630af639b2738c5851ce10f7e82890f102ee3df21e5c3cb07be1702b4cd5db01715a5e2e285850aa21fec30c569581ee02f2b49c5a50b660f8a994c5ef0c3143d63468572a0b700a499447afabb64f6221bc0690f5e10da7c4d05b21ea05dc7c4569180a20dac018568f81f24f5273ac5791ce91f663ec87f8ad1b097c12e860f27f139862bf8e60a6df097c9b7826696ef4bbc5bb84c2900b0a2cb3782ec8fe719e42f4857f0ad650a434e47b58b9608da344c6890a820d5440287f305621ed424d568ba6fa4cc2b44c22d22954d463079350ad0f025405d568584320a240ed82b304965a0e3aa876cad0345341188fa2acff4e5c3f485530456186209cc10902714de62e686630aa54dde9dd937726f159f6b379532acf71614a7dd4fb09051d4e0ed87532cbd59e62ed90770c7a4a62aa2c5eb0b8a120c2c29544acef085495356758af61f7ab39d2a10eae52c2b38c6670b0a5952b37c027005605bab36c5a52cd718f4372555daaba1862ab6c5d10cce1614b2a881329693d9605682fd1ec9025e05d80972ad959a62c296689d7717142bc8ebb2cbd59a618c96552ccf53b4241566585fe085413692a12cc74a9c3a6c74d10555126a24931288a3113c228565f8af21f7ab2ec28705e60b62aa8c28705e25542b2ac2bf0cfa1a722d1c5fb0b4520162a08804aa4303e4a9047218a8a1c82959c50d2565517e2e3945eac8f171cb2e400586fe0012780c14b1e01577e1bd95dea85b1a14a16481d8b9220723bec6830ef91e361bf878cac430534b2a5613871a591ab05c1892c1557ae0729612aba719dcb1055578122574a099c0770265526e084949a8c6f17dcaab45998b3218da3a7c5ef0e9d5796144965e824b05240924ce7809a339aaeac0e52ba908ee0a3823aab770654ae340f181e256eaa85c0e12a15108e1bf8422aa6f051ca9b41df83ee077aa0ec679283957160af95eaab7f14ecaf245518b8a15420cfc19f2b8920362f9880cab471764aad551187225442063c0e1018d502633f9408a933171ca4c53eb8cd64faa3ffc67f0ffd1fd60a187f48eb3038c13995a30eb156ae07895be80a7010c02940ed81da56aaab7c5e32add50fe1c7943e8c7f16a431f52f5836a4bd2978c38f25e1598630780d304cd1df6187877d2601597e10b830f05ad517ea2f930aacbb512498545978d161b8a2c9c5930b2e54020b9c20f02e51e360a3832d092e0cfc3c684d2acb703e405e56598ce61582b2bc39108020dd2b2ac6990591004e34a8574800b012424b8013000a000c395812eaca701140a386fcaca319ac2ae425b843e096c04f564f89ee1462b26c0f30812067c9fc564b8b561082b24c60f083d591e1019645829a1bf2004c0390f0a1bf4004833cac8703dc9ea56418b6a16fc2124125852a0492a87c0f907ae543a051c0a301421702b1fc0fd08b958f699681e8ac77128428a4065836a0192b1cc0f308a958de30083a12c6b17742e04ce782a2339a40ac69320ed094e12980f1102958ce1cf83b8ac63190c32586aaa5fb176c97e560ba9ea041cb0555258e1e1c94062800b02550996040952484bb09942da825cac5f1994ac0480b8c1a08741318325101558b641393970aad58ae0a8930cac534ae49af562781de4fe2b12c27b091d588e07a93d4ac431974ac0561fa5ae0f92ad9c1032b6507260a181c8ac3b12cc09c44d5a6ca1eec26a470d8bb2157208cc1190e19586e046961aa547) (ReplayFast.packedGroup 6 0x76c6a6824ab0070a2c11082eca8ab515495052f98be64be2c00c5d328695ffe2ff93628fdb15ec40645cf8a7e173c3f69252aac319ec1aa85f32ac14bfe33d92feaffb17f42b8571b8d6a5c6abfdc16505b953de2e694f728b95fe6310862301fe1152bfbc5bf07c55fd68dd854f2261589e0c99626a6af508c9ab57f38b0a17bc13683d8afe30c6c5ff56678cee599abf7c2c11a2d5fb668c82c11abd599eb339572aac315ecab057eba5164cdabf4c31928915f9e1899544afcb08e40738234afc714ec93957dfafbe35dabf0c0ad1f715f7e1608d34afbb0c7458657db863a0c644f1550385ee2e1a8d4c6f128b945e633b971329da55ca800c681151d306e8d49001048a45e236dcc0b061e306a31ac6dd0db6167431a54b1906a52c23d9c6b30bee0e7ca81449b8f66126abecc30f1a652d2e2bc8b4aafaf17ac36e57d58af22032be9c0ff08ad5cee341973aafa30d9c26157cf863233eabe6d37d0ad155de2e396b12aee1afabe5c5090dcd30ee2f685ef1875399e2bf85791ccd5f2633585ff0d16156abe3d71308664ae2be2c39306e55f0e2f5953f26bd5f0619d84848ab71764af892cb0ab618849c1d3830d515efe09490dca50f144494357bd885a171c29088210d7d4dee2ff937aaf7719dc36b57b98ce61572bdbc15f01120e4c1cc841caf6b5474bd9c47107d95ec620d841f01a6145abd7c207037609440f243fb8f520fea008c7290e7e0042bd6c08d01855eae09e81370d1e0452bd4c6690d955e9e0ab92e4af4b0a3417657a38e3e048a3cec0ad0bae1e72bd0c3a1087e0f8abcfc02500fa049a9d5c2fd27555e7626493fcaf3700543998166af331774a658657271a4d4a974c21d25d15cde95082ff038e5cdc4125467843a519a9bcd37927365172bc0c5dd2f015e5e243846306995e5608195b0add71744b7553538d764d4a402c221100958861019620abd70244af5555781c6555a099c06f026552f62ec94bcae7b1a04b9e56e98cfe5ba2b63c5dd2d8d52d62e894b4a95319b4a5454378c9a50da9d5c5d1296a071c9d557938bba188abc8c5d10af652d4409941caf1f15ec732578d85e60bdc5bd572385125c8c9d7578b861a2bc2371c63d0dc55e261cc8454af0f1b9c947863d2f0b169494c566b8bfe59ac27d554f8432553abc1d0470a295e0622586269f2317547c8577f8252432abbec1bb03d95dee306937a99c715fc2bd8ce2aef3177cb5f57778b0a5db29bad3750a415dd6186859eab3b059416c959d25115dce2b6929caee3034c95e576f8d26140c37342d985120c3416c576d8bda10b430b576b8bd2185abb4c30b17f54d9e9b385208fdb0e7c3f65767a8ba55dcb3a576586765002b67c6932d9d4ebe14493aeaa13040ca8456a78bda10b4b53574586620d3250ec42908a648ca160d389143a0b04ba257638c02107ababc39904ca1152b70c42d0c3559ee21985c90c3559562f58616ac6717dc8284dc5885a3712a5ec5fd0c49206e0a3881a89d719cc2468489069213aa50eca1d05f6281417c8a1c900f16cc1f5459f8cbe0a2415f81c72aa20bc4b9b877685871984b2a42c1861e0b0c24188370de620d43f4879f0bd6167cae786712ade0b0454a8a630b9210cc30b95490afe2a5c54c85df255a0cecb198a75296e5b8454242c1861e0b0c2418835272e167cab788072cf652f4aa48551086600e44af82c0acf7167c96354bd861e0b0c24188310eea5ca45e34807861e0b0c24188310eea5ca42cf8435ab9e2f12197d4bd25390b0e2cf86710d9a2a6c5e597572e510b061878483106a4e5c419867d05121ad429f865f2a8a59ecaa48551100e03ac16182c1086a0cbca19576188661492ab9c65f2ae55d7e21684331b255d762198c9a94630bdc518575b872e1232bacc33b091914f626c85010a792de6bac8b7905e6282abacc2f105ee28caa5cc6710d99167e1778a1d0b3e52e49c45751a5e212fab70c4c90a4152e6418877505de5d426dbd2f10915287633e865d2e7518ee2bf880c8b3f0bbc2cf86612eb1167e177830f051219f42cf87d10eca18ec22f86712eb20afc14f829d0d3e04740e084c50912122c36484fd06765b8450e97531b6e2f2cb388bc69b6f19f4144830f0b26085cb7c95e5038e1df43bc8aaf297236da50ec289061e164ca808b5f042e57940e3877d0ef2309450e94b98b361e7ca5c575996e65794babd38110724e22b90c6012e415d562168520aea7176c9d05453842e514aba8d5e5179d5cf62fb9312ae770a24187859327765cecb9e54538bd61df23bdd4530ef55d3e34a86090ae55d3603f807d059d5d2e2da8570ae931a542fe83650ae15d1e17b8bceae8b20c43ba8bcf2e522a7aba1c5bd04c55d0617e973f842a09b4b4d47b584320bdc056826d05ae15b43da573d8b265122b9dc81f0b3a4aec980474f8afe076c3a757398b2651242ce88cf919e0b5a7c8c2f91f21591e2f59646ae6f1d9414e57358b4a54741f5839508b5168e18b85410b455cce03e8280ae633324713956d17895cbe1b38338ae5b17ac2fb8de8ae5705740d754d7a9ae2092b7cd6f909055ca617b95e4ae4f18f483b5725842e1df2b91c1db0eee274c159544b873e512c1f940cd80fe0334a0d46898be61a22b90c43f26c55c7e08a813e8f675a2c3d9571da7de1d5c9eb571b84325bda2d1c1db0b45)) (q (ReplayFast.packedGroup 6 0x4e562969610a56716bc2d386208883150c2a38085010601f40af9395069904ce2dc85b7014a010432486550cae193c2a185a70a8a15242a3864100a20e3c41193c5069a0fa421e8441080204cc0d78135256611e49e4413382be04cab5cceff1e1b03d47868f20ad0b4aa43fa553d8c9216bca7bc6e50a254e5632a8641068e12240ab95e9024d3c361ee80bc9dcf0aa4afc4e758a86151c1ca8e7496a72d4c7924ecf9e1a0fc47814e798cc653da6b1c1511ac52d4e7678eff0caa19045a9952f091239ce297819501fa39ae0af81ae96a73b3c05f8eff0b5e19542dc85430a8a15242a38641032a3b9c978838f104621141a685012b0605c4a40984506460c9473581d304c661047398e7916a53b9e0ca80bf0b5e16dc20f962b1dcd4e4e296853109113b9e0ca86490caa150c2a386411dce0d349c984bf091214b428a53938b6e169c238853102be0fa477ec0f5035d3b9e32a8641010202141cb95bb09113b7ea4d84be9da3055c0ca93da9d9f3bfc23f8f209d9306440d747118e2202ba469c2b111a53af612387588edf0e6427a47418b4e3af20eec1450556077416487410edd068632486550a32144c0d084be9d7b19043654eb981f20f5c05e4e6f81de06ba735c5af0b7215142a4953d2902064c13181ec83bb07d415581dc98db099c63682629cc316bc2d398490c452f6e2f585f117b533be2bd85791c8123c62d785b90ecf012c0278266841f083c7738d371dfa0a9c2a2854911e21d9a675c61926326012478c8f11e5133a632486410d5131b62a28549040e07a2632cc65009e16bc2dc939318cb195cc2949dd8b8e17347324921ad722d02478c20f0c92169c32093a10d523982467c217119d2316462830105e63632462cac905ea297a3b3c1ed1da1083e79498550b5e150c2d3854519d21d9c10786231cde35240ed95a11d9e3ae2107c76719d2319415c85b90cae151413482e5041e39bc6a48d890d0e17d41859684841f083c6758161059e195c63285b905ca09a432085a725320ae42d785430c4209fc0358399272227244ee88c5309a24823b3cce918da195c63285b905ca083c13486410b4e4a6467581610572150c74b8edf059e23c47328d8919de0bd43b38be491e319042d38c65253233ac2d78621274209fc035839911e24b12636cce90c82169c632929930aa16bc2a185490c4639846368c710596616c0e98cef1b120bd47678ebc99d333a42a186410b4e319494c8e6b0b72195c2a282e51d920bd4c128d849d933bac632cf2930aa6164190939518ca39e67688ec91df931b67358e7898cb150c2a28c6d18e215e46324ceb8c9219043538ceb2f1d61662d785b930b1616e2d785b90cae5054c2cc32104bd33ae2a485430b4e16bc311827d03a6195c9ca85b905ca19043668ceab0af13a49da578f9e52398673085430a8a3904bc78e6eaa5f150c2a3952eac5b1734331962d28b961562a285492b35614e99194ca9cd7150c2a28e6ab0a33ca477f854f1d8d4c8e0b4816b26453b3e7328ecf19dd61162dc865705c95da6bb48c989dbf150c67998451b193b261218ede99d73bac6758ec692af255c7648be692af255c6c6830314bd255e17c82f715911f36a5a87cd2aa12486490876712ad613eaf392d6a72b16bc2d3939499d7613c6758cf2b09f3b24c26c2ff05f23262c25c5af0b4e189a9abd3570d3961262a2854904fa09ec0f358478c9219043554e7587a60d32735ce751cd561166758be705e23af2675ce6b038e2f9a674c5430a8a33a42bc8ceab0870a1c17a829cb0833b1c76f822d1d0539ce7638ee7052a3a7a734c43317ad39862a28e610b0a15e47394e618a8615147308e68a857185476f4ecf838e2f923b3c2870cce085c0e392a70ece0a722b5c6790cbe15eca15856a9d133a2476753a9842a4ea2c1fc5ad0b6a188ac1ed07520aa091c7e3583ba2b2472c1168fbab0734dc499296e88ea3065494047458e8a1d42c1bc2150af24ea2c1ad1c522a208b47d7564b8b4a592ac19c86b05fa2462c18c461267560bea6b93bab05b174c32e857f2aea4fba80fd26d203e0fc4930582ba4e649941f89024b05310b493953698c02014402583a126d118de1cf8636a7873ebc8898177210920669e18818b04f17dcbdd58258af235c21fec6010b560ff4310582387260e6420d5809a6a26024bb858218a0e4fc2c0fc30130095af6180948f2d7a0a8a7c3c02d06dd3dc67b88f8704120792c0ec04d00a2130ac0dd49b09792dde3268b76b033125c86f561580a25852605c3a1068a5cba3bdc77b06360c64576477b98160c7458542db85ee02b43bd82daad070adcb41824e85b70bdc16d581790621dd44198765106a1d249cb85d1042e0a1c1788667038e52d49808235053a5f941518557070e080437b5815860e573ac09d2f109753b362a481ed1d9935362fa8d4c8c630be410b83130bf218c2c08c5d506064eeac07c215253960360568f94a84b0354a129490900717242f7826d10065a6ac05c5ed2e1f1e84b87580987220dca97cc68525f15c8e343972287530ea40688424adcf14fcb73482b8ce21b2a2cac81f0d890f0e9c0882b0d890eee1e18595077553febf5881e8ed74e5ca5a46318ed6602431894feb0134c4c316876ab00f0be4af258058b8e4eeaaafc6832abd5c3e29f86b5042e5c3a6a6c30b275e) (q (ReplayFast.packedGroup 6 0x15242a383e9038a14c426c882308363a2c02580932a0a068401841c581ea057c2a485471d16012c0498031035e068632a8657032e064c08d4133833603bc324854525e2036c96481a0824b1884ad4410996a604942a28eff07de4bc432485af0b6e19542a185a70a8e0424767813308f2055c23f81c5069a0fa407a81d32c2212fca7b41d38a8a0fbc97892b330ae074a0e2c54507de4bc40e2859725662afa2cbc649206d04ce2a283ef25e23b3c32a86410266122429685971d6a14622cbc54507de4bc476780bf0082192432a86570c9e19040cc81950e0a165c369806f27911c1632486550cae193c320806d01ea4f22369c5b90cae15141f792f11d9e065417681330caa19240cc84bf017e010432786410b2e4f24039807110ca21444788859108621341aa830b1de1165e2a283ef25e219543208133091219242a1854707ba0d3495981c5206e2afa099c54507de4bc47678531026654f426e81d3957e071678783f11e0904ce2a18547072e0d342d7936282133bfc08486552a5e19042448133072a03f41f7853b08b6150c2a3834d1cea074c0e241f1828654220e9c0fd07de195432084890a76116c32485af20ee083c2cb81d3064a5e4a0e9c8f100e216e432b85430b4e152432086d305ca25040e98e9103e1165e2d785a7064e188a0f8c8cb1126246c48585d105f21dca0e2c6130caa1904244815f017e010432486570c9e02249e481ef272211040c38195038a39fc76e81df811a1d62099c39501fa0fbc29d845b02be39d4a978ec9009a150c2a3834d075a0fbc05f8041278a04cc73f961b0e0a1c3c39881df026a11020efc0e1011a0fbc09980bf009a4f14080815f09ea165c107813d030e5eb475b8efb0626059a0e2c0bf0b5e16e42a282631dba0914766413383323a82084ceff1cea15141f792f1017e01040ab8133009a042476193c482673bfc23c85430a8e0e541a683ad1cea03f42a283ef25e2192432a84bf02661c24b0d81c51cfd04ce77f84790a8a0fbc97883951cea01040ef8f031cfe04cc78c41df88f2151497886550c9212fc1ca80fd038b14cc22d90770a2506ce2998ed082670384019815701fa010c1bf81332ca639f475395a125ce3a8c75281b31d4a1cfc75681df048a0924747413382ae03f42a1854903de022402781d303e104965a981251dfe150c2d385450a8e07141ca952f01fa39d41a683ad026639eca85818708825a7c2258a7b14f2615c6778f048267150c2a38395069a1514978843f087a208c1d68e7501fa54bc05f84410266061c0c8950b2b3e137455f8e80838b3bfc05f85af0b6e071420f8f050b5e150c2d3854514f63c2453c46eb8e1602ba0e2c5af0b6e169c2a292f10842211431093b52b5104965a98eff038a049478944b79bea33bc6f941258a86151c1ca834d075a3aa4b0d950b0e121c1438e870f018e3a2425b86eb1d1e3b5474c8ee31d2e049475f46eb8c9216bc18e86e5041d12de75485430a8e0e541a683ad2c361c1438780c72a16061c07e952f0c9216bc25b831d041e1bac2998440896f3a2425b8ee31d1f0c9c76a44b788f23aa42a18547072a0d341d6961b2a16061c38480e100660d3c0208e8f19ce12da747c04303de39f477a4e899d52150c2a38395069a0eb4b0d87050e1e031c11e87090e3a542c0c3870701c200cc02180bf0a8a15241228e8f1d12079c104820503de3b947628e7d024a3c6c23c8e9c9d1f03f4a97834f0caa19041c082010df23a3c08e84890a761102747ce75008215142a48e951d1e01349e2810903da3a4a747ce8f08f212de1ca959f0a86151c1a68e7501fa54bc2d384412d3e14cc25b4e958282150c2a38395069a39d407e952f0b4e4c34747847908825a7c2998e9a9d1f15142a48e931d1e079c10481451d293b0e6b180fd0c92195423c84b90a663b22760c1432f293aa673a8e82888311040d74e7d86fe59120e2ceff1e1a3bfc5a985b7069e16bc05f8427083e19240e28e7d08e23a6c0ca852d0dca146274dc6490caa12e46b184b7896e29ca73ec54514f6150c53c85af0b4e3c2478f41c58b6e0d3c2d780bf084e107c77f88570082169c9e28ea9038a0fa4b2741c59dfe0d3c2db85af017e109c20f885700824f1475486490caa190432b864f2792280408080e5008611c40e28e7d1e3205442a1854903324e54296948101f6074c76d822d1d8107160a88a010a8615240e28199272a14b4a4080fb03a661020e2ca010a8629e42a48e9b2ba207bc0e281d31d853aa61a786490caa11e408484bf14e611fc78b84971d51593e32a85430a8e19041a6839709113c262bc862114f93a86252851496a72d4c77f96b91e4211fc7504eb19e5250ac7894ea19dfe02fc7908eb11d423c242db952f0b5e107c324964f0a5a53dab27ce9b02ee39fa784c5b72a5e16bc758841f08e2192432a85430a8e12e425f81990a5a4d241a6964f1d6b1924759c5af0dc93ac6a9780410b5e16dc32a86570a8a01449788823278a108423f84b302353a8677f8f212a5e3acc2388eb5017e010432485af0b6e195432b864f0a86151c320841f1d620fc423f978f069a609425f93c91e123a82c12c4f70b6e3bfca9785af083e11c402086490caa01349e29825097204d4372964eb04b3adc0cc8514af1f3bfc02086490caa195c327864100e6020404293c91d6e) (ReplayFast.packedGroup 6 0xf0eb2c89c48167229c00e88750baa1fbc44188310166601c17c83c2816721d444385f70bce010401f854b0eb6596405989bf12e209ecb5b8263080a18a2443d31d10e9220e05980410de24a8444193d3120d1fbe00e87ef110d22860228ec0910f00fc0209659120d1fbe43a85eb0baa1a0c17f962e8a9702cc02085ad043a4e7c4a4401d8a961fbc00e48718d1a1a9a3f7c0b30d8e13e4a2e89a0803b152c4938985008200f400e88370de651744d08f6d10e2121c262895d0a42109c3f748719eda25744438871256225b2443c0b30cda109c9d2864b08d61a9a438c60f01663db44ae866d0a4a10cc4ca85db0c4e0c9494c47ef8a4210cc4ca85db26b500763ad860910ea1a0c0598041007a570c00e807b27121f2436b935f0bee1fbc43888832d6e09ec9d0836f0c52101402a488393aa4a844894871816600ec01f95692ea6254443383071226071c7b289649027198c9f747ef914221c444d89b11175152e43a89270d06229c0598041007a570c40f928b0eb6152c9af88750d06207c94588270e9226049eb897527121f2436b8951110e1674984826912264a9c17e88668eb701dc03a807900f64b4443a86830dae4dc43ad85f712e51d6e43a93890f924dc4441894b0dff0874b30454b924e01ec00e8041016600f4ae186032d6e0dbc43a881f25164e2449f827b0f924c2443d445f8b8e5602137c03b007e010489b8f85045a4672059c8a7016609bc73e867308be27140e3854b10d602b403b803b007e01e416789d91ec509be480826f114e02cc22f83090a9619cc01d803f1316222442e426f843a02cc322854b114e505417682ef02c6240442e80ad28a9089e13192f704b902ce22f89a1114e266c32e80b325422402059c0b310ea266c33b88250fa239ec34e40b381661bfc2a588a70bae21d44cd86770d6600fc02096590eb61974137898b12fa09ec29f86292fea11144b685f727ae560441a822720a11d6e22f89a08dff00f4020846109b2122a22fc99b016639d497e84f908be22ec37f88b288bf02cc43a899b0a96175c020803d09f219c4246845f25fa39d4c0a898b132a240449f865f050e1fba37fc5852505152e059895d007a00ec02084f7090e0f94213852f2fc502ce059895d13361d6c2a588130dfe5d4c13746ff8eb6266c409857b0dfe25dc05984fe92ef01dc01e804100f6121c27a94b71321249615f8285053923f602294048dff1d6c4cd8813130a02cc03a807b08aa21d403b803f00f223f437f88bf12f2071c21482cf13b244e237fc875290e209c412881f272e1d94945982711420bfc94b892512ee0a1437f48fd91fa2464c138757290d204e4cd875b114e249c48094b510260b0a747d2951d034a94c134e7d8ce224624d8c27b261124b637f92969103207c94597128eb702cc03b8075007e010403c807b2cb225844d889c10eb626fc22e8433125a241c16782bf23d11d6e020803f2cb2270405989610eb65d4c4e2475ba90e207c945827b10ea609c4b88875125a0b043e4894926122202059c0b313361d6c01f92a304dd26d62fb95808eb717749d047398afe26f2137c9950b0a262a059c875016609bc4cd43d985fe574a137c03f25463db401d80412d8e09bc4c5803f254639f432e86bf26f2207c94598271142071c47e426f938a22fc4bc9827106a4e5ca5a89188167266c4ca803f22b600f4847803b1f7a3db405989d9136902ce43a85eb0cee0eb411e865d0b8e2514aa183d9104a08b407381f904de1f443ae875b0d3a1ce438392e1016526d603b8079059e47da4a2c65d052e0a549ab4563807e010433985d90ac521d643a89a8915f3a041f54889838e3d9243ac8af10ea4b3474a887f172621ea43fc077007a010403d863d1d1d21d674a92cd1336261474889a110ea0104325803f2cb226d243ace931d22268496688af00ee00f4020807b0916131427a96c10d26222443a887f0cba5ef44a24e939d222684966863d0ce626144cd89b5931625b4a2e88270fd21734bbb90771329251683b8886915f22bc03b851f00ea061c0d74929892e5722457c8af29a6061c00c801702dd22be74a8945115e26d474a92cd1c5219747c88928936b3a4c74a8e9113693a5601e804125924fc431e864b1d133a24294848a9d27147c4d08e91a59a01dc01e804100f619c49648e8f8c961a4c27a848a9d1719642464e89807a0104743c63d0c961232740c3a108b539fe118889092a7252473a8952926f24b473a89369cfb17342ea88b29cf7249c48082bf133525de4928977057e23f24ecc93712320afc4ec48cf8baa233a388c08d01c21c44bd647eb8a7e1fac3a192a69ceb19bcbbc4df591c655426f9c38f2e892d4e0b4828d29952afe01980432b49294e122826e923718541c5940c9217063477048f181ca585a465d24907e2490a449c2ab2bf121961eb84fe90b3066c0d7485182ae06ba426c1572b8d210eb0687f48ee70b4c51b473f865a0d5a38ed6b502551c161c093648da74aa4ada464f820a56c22cbc6672e15068651e82c114a504ce17b8c788213042477f841b034219242d786551d1603bc792819b026606bc20a8151097e1106372851688373c840e9c52d1e490716a158f28834311e4238964f038a068429d8e870882066c78e41c58b6e169c07e958e834311c423c964f008216bc2db85a70a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x21b41fa8e85069e5bdca1d823f03ce3f92436c42b0b92007400d807904820914b7b81e51d95092e2df83e680ef09b4b3b4019849601ac00c89d7120221b403b89b9118202cc12589db0b8e007447685ef2542599441389c70fd2186c2198e9112cd21b6125801d11da09b446040778166092c00c89db003a23b4480807700ea00ec020807900f621b44b3843d07420f9c46085e105fe08549509663139121b603580190496007403a803b00f20a0446096df10d921ae035899480330064345869110d601ac4808665003a236c4ca8e7b1336249c73b899080332e4c83c887b12fa01dc00c813b003a236c49383172efd21ae05989a090d3508c16146c1aaa2071c95d86c080d721fc059806b0bba169402093d310d2092c00e807700ea006c03c807b03ca4e9c8d588ed13b623044e4896710d6274243fc03d0082213c9a290770c7a192c744887e910f1d3494e486980f201dc125891f110e0b3c48a88f5003a006c0f288c9003221a49c58815121a04ec0ed888b120e1764b5f488b8af642948b682a9230d221e12593b9123d21ae35882150bea25e2434c63d049641dc48f4867a35e3e0411891308e7308646a646dd8dba1ce2431c667295521762c293a8816724047b6885d1cea262c01d803f114e25740e380b2909f092c4d4483f83b64be23adc8cb20251b762c2857b13951b662ed85ff0c451b1e17b81c72ee655422b1c3130fed09be14487b4849709bc2b1824b130a17e436c88bd0dba1b1c1838e928d8f19a403a803b008201ec94c8f99240e178c44f83b524221b1c22e46dd8eb6158c13786d9117a19a44c2824b109e22ec2e286dd10c617e401e803b00820bbc14b92991e9641ec2f1854f113e26041da953e8eb71b6401e803b007e41147b5875b228e05f441f475b8ac61b64434883e8db3261412586dd10c6158c4278215038e1d6c36c4863922609b444846dd8496158c03a801d00f20a0401d803f10c622448988f81046246bc18386dd11ed218e03a824b003a01e41408563007a00fc431913120aa0a5c8d78307111646da431c9850496158c4278075003a01e4140803f25f5213e03a801d00f20a0473a803d007e26fc459890704da44c482a8897052a46bc19191a484df158c73a824b130a007403b8075007600fc03c869710c60b3c140884f060e09bc4df88b3120e09b415f919b224e08c47bb426f8496261432f826f10ce09b4b34889090cf01e403b8697059e00ec01f89131176071c15f9133045e3d8a137c0750496007403c8281130a4cdc41987d100ee1a5c16783190cee551448988bb057e09ba431c8630ac625cc4c285f90cee01e4125830710ce01d400e828110d6221c49b4897807a00ec11882971e7d221e01d803f0cbe17142c2912f2aba3dfc8d682911cfd21ae125893290cf092c499898504da225a431c677130a25cc01e803f10ce218c13688871136224432f858506260ecca7d82910526410a433c677049626144a8891307660bcc4334863849626144b9801d00ea01e41408863110e5f9c44d48638ac639d44c2897310c6254c48383132df1218e01f85852a8a44bc18981c711ed213e125898512e60c64160895111365c044a94563909e158c125801d00ea00fc03c82812261213e4b9824b13aa261413688be908f05dc879456392e600fc02088bf1232071c1e1424b92e6229c1258919108e071c2b14847849625cc435807700ea00f401d803f208a3dac0bb90e922ae56ec8ac424b8496229c4c2897300761d6c423822d1f320c1c42781c712a60c4c7d1484f930a17e449f88f6908f229c125875b130a085401f9147060e1b6447b831322991b6601f9147060e39d44c285f910d2218c427884706260a1c36c83b30cd219d43604869860e00ec01f8f6b007a411400c801702ee05d48744847930a213cb8188688eb700ec01f93d0873b08bc7b5424b84961d6c177839d2afe01dc03c88fb059e211a47dc03d007e0a441499044908f00f401f913f052e417a3adc24b130a229c01d803f11ea0c64b40439d92e6092cc1988a6849725cc125839d0ac7158c4e243b3850e54021cec97304962464453803f038e0e741929130873b00fc8a3424ba97226142fc88a7042a39d44b98307073a241c4a983132aa20a1c3bc95010eaa19dc33f824b13821d6c4de439d8d6626142fc88a7042a0c1c01d803f008217441ce88fb108e071c3f58f6b0766453a423c985042a17e442388f71d2a5a6a1cec01d0036005c45386b3130a17e410a85db060e089435b89010ba200ec01f8041038e1fac8988ec7073a187c1f348fb930a08542fc88fb12764a9c74ac3130db21d0a137c65f007e09bc893854f0d391b764c283130bf21b7441887750fee2402749c89b04321df444b4e91807e0104b564981803a26044464e7d886649aa4ecd5430c5a4d7a4c6c43324dd261600e88da92f30bfc2e9853f038e261494b92a1104e1d244bc87f0930b1e3c41292a093034cdc44b4979876608e24bbc6812b0125d62fe96b692e7249c00e88db12024cdc41886f12542229a4b8d35f12cb1d5caa1494b8b5a0f9a4a4c5eb0636517a49fd72511e9221e45f8e751165220e2f5861890eb176cbd447ef85523d32059c0ad1ed5007603b807500f201ec00e8927016639d44c646c789f21b1a3adc1d9274d152e13493088167010400e803f0166) (ReplayFast.packedGroup 6 0x23e433282a080b7147c02f805d0b221f2c3dd805b025206a444243f99332263c1aa85f10cfe4f5c41a937d0ad20fbc3e9851f0002016402f805d0066184c9e985d92742164441187e11f4e1c3c07683f9018640621fcc67f07f252cc96188cc87f30d542f8867f0a82016402f805d106a20cc3d4937d0f6215a42c8878b0f961eb43dd805b025222544668215018223ec21d83f880b7016c02f84d70931261618c8984992725ec632c4e10d1e4b2a3e9c98f0b2e1f4c4cf489990b650d447f42a1850a0a823e9c037007258b22cbc59727ca26222cbc8a5006a573c177830711fe24f497e82870b2e264a2abc037006a223c45888990cce0a1c3e985568b2f15e42cb4555806e00e42bc8554987710cc1dd4557806e00e4333855698173ba49894b938b9a4ef49cd80370072198c2ab401d803a08e25bbc18b028a0aa44be95c125c52d0e083818b02cd005e00b8c649613005c9914a53802e58524edc0172f91156e00b855a8c57005c31549d7802e5e624eac0172f6d13ae00b84ea93a3005cb484451802e11424e6c01719cd05ce00b81729397005cac249c9802e51624e3c017278d271600b93f289e7005c279494d802e25323f3c0170fcd270600b938c937f005c9c849bd802e4cd24dcc017265526a600b93389343005c9734031802e00c2044c0170111266e35d8170930b076c4c24995845e08ac79649919f3208b48a346db8db60c641898cfe8cab1954bac810893171ae4b6c4985a5f24c94b9e4981a9061ab2328c6550c961944321971e92fb05140954979832a416a459c15f11651b1e10b86c683bb07d40ee49738cb22dda4b6c65d2fe5259e32f956092c71994b9b49618cce4eaa2cbc5d10b2d04d6286813490f710ac43d495d8d76519a478c04311e1254e332984292a30544b08494582a24e5249fc665303d24ee32e9576926f0c2cb91476185e21d8208fc143023d22f608288bc8fcb03cc3f2473f86f61cfa035c39300d5119e233972e9267119c60549278bd630ea48fc0e12f59246602290de922b064cac649138ce250da486c5c52cfd241e2d997348ea717a43a9490185ee567247dc6b32c6523de32f95628ec3199c3b048f58cc259a2002c147000923b601c95de91d71724b55411f8206047a473c10b26d523964729201258e239c64781c7229a075c10688e984160ca2473cc9305fa2962472d201258e564c0ea914d2d0208ac8db964311b70b9c17486450b5a4a6246cc30305fe28d216cc2fb05b101b6037806d035d232e86e8189204122d6b8988b50aa1223623084dd111923262d285ab083d23060f9941914a522fe86783f121a522f60bc95b691771294a42461f81de58420a9c153026e04f425a8114807b17744ba93a70a8a18fc9d9955b007a5ebc975861e81b7005c96240d7a77e036c06b845b08aa0274301963491674d2427a43579f163ef434c8fb2801f1c543ca80c5001e0d5a453c149052a0b1a44fc32d06f60cfa44dc03301d21bea44bc03301c21bba3f2c40501ad1d1609596a5063d15de10a826d0fca1d14b4d44c388c21a3c9ce43a98c1e509a09ac0170c1e1a541b685772ee20ea40f19335278e04d426148918cee19fc71d488d8cda1222445c67b099255ca43fc5ed0f5210aca25487b873e17b41f9486d83ea0aac435c2c92b8204c2427c247048a460a3f5cff31fce090c80446dd8d1e19b4a3e464f8b960854136823485bb0bc410b8287038e199c2e88827104a207c9cb87490eca4aec94b82352fca08e4c2182a305ba0e1c0ff81770292193a295c285057e218a22bc029005a05d21fac38506790f0e5a18b09061e2c5a1dbc14702590a66219842b1ac108fe33485790d4e1a346b840b3843a097a03cc01700f101ee00b938280f305cc35440758bb25942035c4a92a2a00b41b94041855256d201fd22f1f3e0ed4911403d8bba17f42248620807700e41da8383286500763a488270d89006610a82f72d3615b49d74017847e213c48080b3003a00f401f886b2716010401d801711d6236447285c7003223a433c908f128a456a020c03f00821584b36855e803716943724017803601e400e884f2716079c00b92410492466201dc84f271621ac11f806b0dba01d400c89cd0af2270200cc84f003201ac01d407592c615e44b04017802e01d400e801901b2403400d8079003a213c9c581e7002e01d400c80d9120200f401f8feb1fc23f141218297052a3fdc80283211ff900ee03a803b008201eca5091ab0b4a16cc1f683eb0a56116a11fc23f003225b211fc07500f601ac00c83ad08ae007401d803f00f208fc473842b050260d4446423f80ea01ac00e8079050217ec1cf807b00320eb422b8901007a00fc02083b707ea21b411f821510f63b648dc904f22523b5c14b9051104e0a6211fc06b016622ec11f88be876f01ac2158994853300fc03a807b00d600641d684572252240401e904f05323b640598041076e1fac9dd83c290f700fc123822d229121b600e803d0076006c01f8f471ed23dec14a82451ee10fd603a806b003a01e414085fb073e01ec00c83ad08ae005c06c8901016600f401d803f0082404479a8fdd1f7e3fc41fb83b7045a0a5c14c87a5294a22fa11fc5c912021ac433286bf085617242fd839f00ea01ec0358019075a115c4278017003a036400d8079104e207c3d487e90c36)) (q (ReplayFast.packedGroup 6 0x1ce41e788e084d709ac7b68c2084d73db46d6895f04d63692127c8d5113a55fc17782bd16e62e0c12787f6857b176c9d08b5e849f23549dc85db274222749c08839049e167410c930b16d1093e3bc937d0eaa4ee42ed93a111aa227434b957f09ae0074177861311f62dec5f088c316d21a1c2fa81db126e1ce43ef824f26620aec15e88e291f74e0441c85db2742227426b88fb26662d8a47dc8fb11a9238e071838104e921be9dc85db2742235444e957f05de135c43789fb13ee284450488e3275d21be2ed93a12afe2354aa7889d05de21bc16b95510512288a437c6970c26135cabf82ef003a23542ed93a127721de49be886f270220e444e890311fe4ccc5224903a666287a47fc6970c26135cabf82ef003a23542ed93a127721de49be886f11f71a0c9c0883929b109ae0ed89370e721f7cb749409057a09ac47d486f949a2af44378a21146a1a1c2fa81db126e1ce413587df26620aec15e88fb870253c247cc8f9277238da47cc4d71c5e227446a8bc71bea332a479ccfb03b6305a470c2690c51235646a93b900ea575ca00957f060e135c6b8889d10ea176c97e86dd08e2208c35683210c461804289923d230a159c91548d5aafe0c1c9dc8d792afe0c1c26b8d710bb64e8444e82ef1eda4ccc41a8749191e29546098b8f1ade35440e3980e918f33d41428c8a9173323c1428cf691632fac0ed8c78915b2e241858b68914b0c4c1878b54913b22744528313061e5d4c60148a5913a55fc1838cf706325d4c609489da77255fc1838d79277234dc185975318ad22665c7830f170522562d682e8911f20dc37992b0910b0bcc1d944f1a282473c14a9060889f06ac22784f10a7618aa227c1ad1396113cac448218a4a2084362487b8af252d2249c67b0fba1f44a57856909261a6a431c2fd1731218618394b890b70a340b482e68e8f51ec66a8307258e1d1a429cd491a2a10cc6a0476997ca39a45d4469f857e19f434f4747a8f62f4469b885b038e1da4183866927c255fca3d9593012e07543a38ac31eca371a3a3c7690cd20c1c94c85ad2b260b9432683430e8e1e7642981e48e8f1da41a183070cd24a642d682e5051a1934ac981d510b61694367947b26da0b343a384710d4d1d1ea0b81c70cce570c09d90970ae60bf450c8ebb15790d0e1838669253216b4172828d0cb2193417495930b4a21840b5879d04be099c025803126da1d1ca0b834309da122a3cec3070cd24a642d682e50c9a013c3ce885325191e7618385970f3a069c06d48618cd24a642d685a5209205bc04d826304ce09dc3a3859703d11f5e34687d70ae5216ea3d8e368faf1f5c429c2090d511f5eac981e48ed351ec18387d71c6e392455082fd0ed252e472247d7a8f62f423b4c585296a1f5c3b4852b1a6d212e2f18f992cb6484241ed36f0136099a41dc08528d520762e484332ed51f864b297108fab5d6c24447d3aed20c3c18c8bea833f03bc0cf43b18b921fa41d887f08f9715041aa881c879b16ac2d983cd2d751ec615c88628e3b19a495740118402246a005c1f300221c4c061800b001a1c723d6c1732d451e860cc81388f3b1a34a0a86450d511e2e1c884052c711d2e25085128aab31842aa8d428e8f09e406d936c8e87325417e8a5a8b2f1a3481b45579f4208c48a544d7aafe176c26b45558bf24c2a26bc68d27660c849b644998bb6189a1ddc67109150cbe056879f0e920cbc1dd443b834e069404444178bae1d243cf80ad25810ef6136932887470e8c19c42a3824e0a6e01581ce830700cc01b8039006a410479e83dd2079016e01980391f3248641ee9206803b263c02d829b05de00740c1899e8427193cbf58742830700dc01a8b930306175441e888f0cca225414296bc8307084c0c18037006a0ef43328417277620943b2884b050a0a8a20bc033006a50d4414873703090ef641d891113b6176448e93a111e6231ca7f86c4830700cc01b80351162218448292a10cca209c41288290e921d9439b82390546060c10a8416842700cc01b80350c261b1441388290e921cdc1de821327da22c443089050c9e060c33296bd082f23840b182832995084e36288290e6e209c3a48033006e00d444e88f910a608e433296bd0306084c141816305d900764c7829b05de267c00e88a48783171ca729710803b00742ce8217042a235496689550cfe203a00ec5d5006600dc00e43bd806600dc01c85d30d8a209c3cf87490782168411c88ad087622e214dc2ef006600dc1839569053621d4bd494310b86155c1de821704721d1c3a5878f0f42126420b895a893300e44819297135d105e21d8992877b24e44a1894f077a251a14dc2ef0d9224f442d88ff114a00dc01c829b0f3a256a14dc217050e00cc01b8039006a1d9414d82b91306256c891929d12f61d0c3a587a30f42202421d83bb12d6105c4c943bd877a1f5421dc033007230ea20bc427268d0fe614689bc877b17142aa42a1806600e41cf85c908560ef202fc80d264a4f5a02dc98f0b2e267c4cc805b2952269a02ec28526fd016e02d896b0fa6262420b8993131e19fc9af88310de2171c44c405b8fa626244cc80330072324c9eb88350f3e016c9f689230ba643c202dc98f1332324c1aa85f10cfe4f5c41a937d0ad220cc3d887650f5231943e9898507f2016c43d8037006a13a49f686ad0572) (q (ReplayFast.packedGroup 6 0x4b1c3a182e50c9a246c48fc2cb26d9246e12780bf122703ec140474391c61f4c3a18d5b1b0a247c5cc4743915a22740e39151228e1d0c17e8433149d2276be78c168fa71f4c63c439d81020e7226bc0fd2a4e0e760438280817f19a494c85a5235616b49f086cf049e0ca416680bf073a109c07e85392c7e06bc22983990b9e1a9c326868d05ca238c6b88669258e4f8429287c70f821fa494593711b12356c6c2823f10390e7605f8329059a0b2c33492990b4a0e749728913034e064c0ca819100aa135c44e4913873a19a494c85ad0d9e05c4172864d122614dc35349138cd24a642d685a523560ca416680bf073a05c417295930b4e1adcbd592e5059606bc077805503ca22c444e48d59a620c6446a489da04a472c8cb90df113a4232458d3490cb219a494c85a7258e1adc28b897909ba244a44ec2470562040c0a1818f0e890e7605f8329059a23a433493e1253216948d585ad258e093c17488b1073a573c0d780ef00aa227487448b18b5a0ba4a7185a5235606a448d88b11932356c6c2891f9112297a479cc19063233f2458c1a7035216b41748329059a0b2c2d29835123a173c26b90f51ae224f4464834f123e4dc4c1c8835049222c4479939710f6306249ec19b125b45149e891ca923b0a646ab8d7c85330a646a9842d1a9d246e5c58b99172a22b45c880550866066c939439d817e19a494c85a523560e745688b9906362df21cec6692532169c35b8329059a5eac05f88e927c2538c2d291ab258e1b3c48d81af01de015444e9131073a451a48dc52d228a246c57a82fd13c9246e0c590ad213208b47a940bfab9e02fa47dd0f32226185488e48d592362baa05fc6dd0cd24f8419488e929c64a642d291ab258e093c05f88d506520b3416585a523561a5c28b81990336069c02a88a509ae23ec48e8fef2156457402182490562233248ec91d048e010c4669097045a3d3a466c8cd181e2fa46038c091802605cb8848fb914a0b4447d491f9ff224764ca8fdb045a3cc246ac8d512865cac2e7c0d300a902fe16883290596538c2d291ab0b5a144c46a972b127a165c4a1825f00aa07a405f96270b9e00bc1bb891c8b9f144c229891f0b9e24b41aa98291c71250e16888a5228a23ee47d82f70fa6288a49ec2cd0596036caf495e7127305d4ac548d585a2069c07786ab00aa229446a914491d34b1c0eb82cb11d124b66f28923861e34622e7c5cf1a2e0c3c6eb45cf8b9e17dc2f98e1c8b9f1ad4491830f1c2a367c2e78bc292471ad46838d211702173e10b85ce923f247c49183551a3e0c3c70649239a360c3c6f6491f9a760c3c72a491da4120b4c884491b9a620c6c18689178e8e3622488cd41061a3602482c68f0d4d240e80d891f1f5d1d9e2d685a50ecd23fe47f8be9063a2bca47fc31906362b7a47dc2f1114922b65ab831916f9229645288ac91f300e401b80331ecd238e4718d811a820c2c62e48e391c6305418c8cf891c70c4c1878c04913b238c355889d11cb1aac681831d15fd238e47088ab17d22d540e38c0691c33074571831b17f9235646a88ab183a0c6c57148d597d22d541788bfc91570c3cbc5489d86320c5c58e46ab86260c2c1888b0e89af07ac4d0868d122e15c2159c2b308870a0c1878d0885670a0c221831909ae33d496382830566564c68681d51472071c17e914688870a0c159824f0cd2110c6088c27060e1c749638bff0c9a4d04612928b28260bf450c44d7860e33d2221c443060e3542221c283056619a494c92c70b4a16b422183431aaa071c8a382fd149d110eaeb81d704ee097a159c26b17162dfc3a3831906862d62135cb7f061e0c2c1354283888620c43ba82832aa22e72141c443106a0acc141828516fe33d49cb824f0cd20c1ca0a9299258e34442d28d0d0fae21ec68742b3888620d49be824f09ae2e7c5d18b8b060e4b1c5bf8bc70566193434694151742597c5ac42b38e8e2dfc334830725321694963824f17462f1c41989d30d560ae415981d90ae62e842bc92408d5719a441b86f30d56131429144d789ae3542237c68d0a8a1adca18944508de500226bc30711c90ace34182b28887135c22187771b591f7e2bc87cc8eef182c8d544d7849e135c34197d71a21135e12793151b4d110e6d0824f173a19a4221828705e255443bc92bb0e92135c6ca87771b324b343458c1f2826193c6c981c1261d1dde1278d950bd65c9468244d7973a093c22184d7049e369c6d6842d0bda4b3461085cb2aa21de43f493048887110c3bb87471aa11dde12784d78bee5f5c98986831a21110e1278d951a9e5f5c3a3426b97524b345ac424f91aa093c135889d2afe135c9dc8cd5199a0bbc99988310eea0af2135c6dd04d6227497e93b90a2648fa135c26b0fbe2354abf82ef113a1ddc45585db088655fc47083211ec2036a470c7df0d59230e1448c808eef0a1c3e695510ef21ddc35693970eca0ae4496487583f61bda3efc7df064a55fa3efc7df10ea56fc31448758bb655fc300886f864a188a3efc4fd10e91a1eaf395e902e9105eae5801f2c010af610b955126023202135c8d5113a1a5cabf84d7003a176c47c93a1277221bc1279401067601d40e088752afe0bbc1358c812aa21de420b84fd1a1109ae10b9401067601d40e088752afe0bbc309869705120b5c3bc937d082e09ac5f98ccd193e) (ReplayFast.packedGroup 6 0x1556345843595fe4db2109c01905ae3db423782130b2e2da4109868d086a02fc18387d3049e22740e388f3086645440d3845c842702fc18382ef049e35c410980bf060e093c48b8d850af22d8a109c7d3113a071c109446f817e19a44d340199eda1f5c05f8307049e1a5c2aa928700322334237857280330c4c00c45738aaa4a1c3eb80bf060e0bbc12786690d2e15cc4d3c5df28624ab423888c386461ab22b9c8cd06260c2c6a38d45191260dc6a445559eda085c3eb80bf060e093c34b8a450aaa11bc9c58019062623322aac6b515c60c2c53242d7817e0c1c16b8d6d18960c2c69542d79eda0b5c41c8bc5250e4e2c05f830705de093c3348555042a15cc6b88a5719f235f46a981db0aed20e67b689a71b6515ce35a87d7049e46ac9c585e70ae632846588cd919b61f2c65f45738506276caa8455598ba30545fa8a1b184646ac94382172aa21b1c38e85a50ef20cbc62c42d78daa3db40ba8557134e02fc183824f05ae305452b8c9119f235f45c885ef0ae50b5e7b681750aae269c4618bc5017e0bbc10b82d7270220e42aa8a1b14821a0ca6c4555817e0bbc10b82d7270220e43bc8749049e4a740e0930f299215543da81c717e915562aa87b518b1269e05f8307135e394466f8d8115561b1c5eb45579eda02fc18382ef049e2e245e889a7171e2d7c2ab8b82971305d405f830705de093c5b482bd182635cc52a8803842a10cc40142bd82ea02fc18382ef049e0af49c0883926665f5c71c8ccf153611bc363898e96d302fc183824f003335e400c8aa091a300ac09348cd91a223325b1c0bf060e0bbc1278c991732361460e93a9122d2d66b18848a96af1a0c33f86811a452bfe19180be95c7313c6288c3d0f9630c2532cd2f1a6234743e58d18948b327c6108d0906160a0a518c30f0626300a109cd73182633dc1098d7891870a1c461491188662442504c30b06263452466c8a5119a0c3c62b48ad915a2e620bac0bf060e0bbc127817493ef09b439c49db8ef2272c2a08e2493975c646ec48c7918e446a4d7d3e51c59264e07380e303363cd248fc2ab2c151dde28b87770a2922860bb88a0918f2cd4458cd6d02ca2a523efcfb5222e05dc843417585062db40ba8c8a8faf02fc221c32322450b6e0b282da856702fc1838443118e0aca360d58b034603bc04441bf837e0894333c025051d155e10c877c82eb05d46534435923e075a11fc5d70a3e114c6f88429256e17dc1cf8f0b257d06e6069941a82eb32ac2f5972518f502fe33492c72532093c2ab89930372573c05f8e231c6210cc54b82fd015a212a05fc1b91326155c0ba80bf0cd24a642d692c727c21b3c12784350d8e199c11f8d728ccf54cc17581d50c9a0a3445884752ab110d60dc8993038e199c0ba80bf0cd24a642d2824f153610d452a9355143228fc75d87d7153110d63ef86c10d1a2a620dcc435258e2f1c1278bcb0aae02fc33492990b86169421981b923562f420dcd7d7037220d426287e92caa15e4353868d1791269e2f585f916c915ceba08683181508fe17e921f0cd24a642d292c727c21b3c11f857908ea35c4458868d03a215ca4c9cb73049e333c2ab86692532573c6648a2d086602b44c98c8f05ee212a4c9c1750cd2225644a929891630bf40e394e32071155e05f866927c2327cae7828282eb573c0ba8557098a02fc33492990b4a4f841278cc9193e333c21981b9235633520dcd2b92fad05d633486cf0aae11d49f09687017e05d40dc852904d506e6458866927c25a1c05f8993050505d696381d5004e00ac0dc817493272f1454a82fd015a3e32458c557017e19a494c85a7258e4f8436786b71162264c23a968708d6196c1358995837207524c9c8b1017e19a49f086cf0aae11d4b4392c70d4609ac9c28328931f2f1c6b78d2d1c620bc4a2948b9850e22e2360c28705e21b02458c8b10daa147c2ab819509ba145a458c747017e19a49f0851f05065a1c94c85a502e206549fb8aa117a20bf4c064557ab9e155c33486ad253216b40ca817128f622c417249898506326a4c1c28316d925ee2f785ed0bd230da4bcd3fb1675155e33492c70d5a0b2c0eb92df27c25a1c05f826ba0e247f47d0817d20e247f48a5855704d525ae99790708033315c7228dad17a234dc136801892bf36446ed8caf11122eb238ecc5b085630ca0bac71d02e9256e289819b11912556219842914f9250e5538a65085629da1a1c24f190a250c18c834317ed253e18c8a18928732541878c84922310ac5d743c387860c54488493d954229541878a3e817f573c05f491b8a5a4872474cb7b06362b3226bc64d05c909ae14b89f8817f02fc474866927c2538c94c85a523564b1c12784d712362de44a7894312b6257c135893d12aa4e1a4afc2f105ee28d41878a22927b19a49f092990b4a46ac367824f04d6255449e924c92b7093c8ad92751f7a08c413589558ed210cc1878b84928702fc334824f27c2250a4a7cbc705e228c24a3c2310a9e2f1a48dc0bf0cd24f84127891b1287549c1cc95869237487c33493e129c63e64474914709ae02fc94c85a523564b1c36792111236481c49ec4712b0d246e1da854f1b7a0c3c686426783d2099a26bc0bf064e02fc26b82770cd24a643b386ad09da25323a1c1031dcd135e127866927c202fc26b88e929c64a642d291ab0b5a)))) (q (q (ReplayFast.packedGroup 6 0xdf49334aff81c203a47f8488f9352123408d87b48fef223c3fb4ae38afe39322f2c8ad0b0a5d7a1a4c349068e179253dc2170f9529962e3865d19d522be457845c949f22b4939409f843e027c130471d8c26439438e8c22948b01441c78088945316142bc8bdc943f010c7e5412f820604ba50ed43f06de0cde19b848c8e0b01243824a1b81f2117250bc10716ed27de2ee97a093b74e8413d8054939713d424881c98fea53740e449af82aa13d24d3c0392865264649682b28e2f169c2db83e68e130fc4aea87170e7d02c607486ef0dfa1c3c38495f3085202c24c7c98f233e07e489d498f83f607fc8954989930607d410181ff22c9260e8ba81f3234925ee149829722691c8e391889e9277294ca234923833a12e248fc255122f081c0f242c782860aa402095c1058d244642d819511e7524401848cd919a2c0418c8ae4919b0c74bf848c38686329a456ce41086610b46cb48a58d2a12fa1fcd41512ba564c1fc47cd8b0a1f3209ad309282a04d437f82772519002e122800a90db0514436489da4de3ee41da925491333fe41f891be911f3f1c1f8907e90cf07ec0ff9130908f219c41cd3d113211fde82f8fc7206a40b48258145123d1fbe4238f808faf0b0456147b5868a00c2057c1db06aa02ba3d9c1db12751eae3ab949c8efb1974bde476d89fe48623b4c30d1499141e28395ec8e77223cc13455b8cd6156a00bc01712b91c0e2e4879f2eca0ee2318d2bb25160a24187955e8bf717ac1fd45a18baa18c21fdc21705f21df215bd497266d073623084db0915072e08594da815f03042fd82b72d061db42d083fa80c3047c38f870b0e7607340e58061001a02ba334c3952a4d199e0db81ce8ae716c42dd841e8aaf16dc2d7841e86b30fc4af5871706b1028604d80a104c5155601a951680030114a9280c500021bba1e9c3d32cb511be07c83952bfd10d67409754868734c415f8e4085af020cb9941bf8cb606fc2e041b98c1e06e215ec0270ccd0ace45288ac850706f40f4424f947229c41878a4e847f0c2c5264019817e006427488c284271a2c3bb86e68033084c00c87d70eed084ea5082130fae006428b923e84272bfc3eb80190a2e02fc18386970d5a521410990df250a145c0b891f52236062c08395f884271f5c3569485019905d61168ad6819b437c15491f480333db43eb80bf060e093c00c92cd02ea11bc1098283019a144c159823f057a247493942bd861e248ca0f8d2a847f35e4722893d1bca38dc71692b7073e602a066c28304260064966846f02ea3db405f860f01a610d411f86750d1a0c94a0d8055019a097416597a9017a575c4a282bd056736b405f83070566322c1878c7a857b02fc18382d71c5a34ac1878a57192235ec05681c705790b5e35684c5049e0b5c69b85551a610b5e05f8307049e0b5c71b898f06850b5e05f830705ad0d0e1a18555886658a216bc93d015a0af40e38c8f061e335215ec7ef1ec50a0e00c8f6d017e093c229860f01a610d43468282842705d405f8019259a0c1c44c8bd082eb3db412781751306084c229923312222f4c2148bb284273db40ba8019259a1f5c05f824f0c1e034c21a846f0cea1a345e3832504c6506c02a80cd04ba16fc04382cb2f520764aeb845d0d5a11c4bd8834f04261da45ed9313106a4df49988bc8842748c48a4854f244105d600c8f6d017e093c109860f01a610d4346817505070c94a0d80cd04df021c22e41758032084c96680d30c1e3db43eb80bf0cea1a341928263019a09742df80bd03b2575cbd8834f02ea45247cd822d236105d67b680bf060e0bbc1278175107209bc14185eb0be2394a141cd2b26264a7caf2426fb07235c20bac175017e0c1c12784331ae6093c15e8e44847f034c30780bf083a4d442df83a704c60c849b686ad09da5782109c21300324b347b687d7017e0c1c127845324662474289817508de1ad410b8ef9195e55443bc826f0866255472286c7047d09be6f6972d1395084e00c92cd1eda1f5c05f82ef049e0fbc2298213042e48cc28981751df210a42eb87b31071084e1278f6d07de114c05f830704dd00667b680bf060e093c00c857308a6084c137c91d2465084e16b80190aae093c7b6857308a602fc3348213050615544c48703145231f41378cb48e0755443bc87550e0629ec53e96b314751c0e14387b51bbd155610b82ef183e285c5f78c390d8e5544219922f186a1de4364832e8507093c22987d70aaa1fdc381828317d91c0e2f98541042e1ad42eb839f2e321c0c3bc87ab2aa220245f847f7849e114c2aa82170d6a1fdc50f8c670bae0e7c21492b712f63bcc95f4557a716155a2aac2170d6a02fc17785fb0aaa1fdc2eb839f08523bcc3f8971b0ef21e64aa893af256e288a3fbc0bf05de093c1418c7b194e3294a29938b195515563eb80bf05de093c10c828318f627dc65342198a8217ec10b86b50bae0e7cb8c87030ef21eacaa893af101231fa109c6b5049e3db400c82d70fae02fc177898304262dcc2aa839f16be08643fb87790f525aa440485c9177915562b9855516b515ce00c82d7250e155a2aacb83017e0bbc00c8f6d1306084c16b893705724db434585568427084c00c82d70aae4e2c9438bb08427006416b8f6d049e0fbc50e4019817e0c1c00c8b8f0aaa229200cc0191eda02fc1838d510426) (ReplayFast.packedGroup 6 0x2c309828f25ba353a005c28f00f23db40058d4d0c262f92005c28f00161a443708ca11846066ca0d4c23851e002c348807927da3db41d68ca103d614441ba861305de4b742628d4903320c8c1cb8989120e308c658882c920f47dc8e6927524ce4964870814501d623b2005c079051e002a033d7b3120d002e964861325ba328428881871eda1ae42628d490dca06640cd8323287a0e5c19293ed03d65a4c239846b00ce262425b8beb211e49048e6927521c2409c8fb8143054e03ac0054c89a1c242bc30a90d6986f459c2b391be982f185492048078b4a201a147c68b09da144403c86b90c261b942d78d11299a14bc22d84ef09da19b435495e301b6008c00f8021051e4b5c649452f8b66169407e80f50a5d25668e2919123d2435c4ac901a97d74494825918922ea429c5d8c295058d279e071800a92b3038c0a2800a92870ac415591e08e23432c85382a7217514be6758d868a5307d48bd42999196361205fd50b1f7101e603c8529017e01cc65082650c2614bc238846b08e611d46a1815f1a9222cc4a88587287a061c288819b143e13fca6692c7253216942d585ad29c61b940528bb10c9a046c61381b10532250c4aa90d52222483c9188fad2496496c083808f05a60cb4bcd429992b20c9c0eb8299182e334461b8c808533184c45682990e2230441798cfc92b323ec6aa895902ee2faa05fc0790a52350c05f84fe936f406c889818921ad256647d8d5502f605dc83140798a6201e4309852f1a8622cc28894cd2476486488c926f05a60a6203cc4e909da13bc03c861312b2549c07d8327173e46ac4a8860b193525664ac81af29c203f407789e71197232c88c49598c264a1c4a0c4531a8101e627784ed0cda13a46a1954b1a8601e40d780f5243244640bd8fb880f34b343458613250e069c229938b299a35041348d1b00f233944a08c8912b226dc38e82fb0e7224aa4f3c9e7131a27b26c9c0292f8936162c592829a870c946a14d5788f6322a6aacf811f7a18547d74d438c2634442978d431a9f11d46a04d43864a350a039c07300de13d26a1cd431a2214a46a7847104ca184c2978d49269250f428888fb280202f46aa894312aa49d26aad3c30bca423c0bb8fbc9a8b351482a4d4f9a8614a427f4d43864a350a6a6d4d306113526298951a8a5f0e642978d47907613d26a2d08f0c2a42126a1c5311a22184c1328ce31a8349bc8e48615250534be0ad868b0d721b942d795e29a3703dcad680789a2b5fd48e64ce387321172422c2ed06111fae42287eb19c646ca688c66d0d16343e19186a89927324c239846b08e21c5c32d4c938caa324a686d4572a692d16b37904902de26f45a2422185be088c110888e978705145e1424b8b5a092a682c26300aa092a1d2c3a50149340e0a488ec848325541204cff9942058267ed0fd20ce05dc7cb4cfb959e09b45704cf5870e50ca675c4712a391ed64dc87b5184d23ceac9885b11e5339e111803092970b9c4e0894b05d13396886920d02f63ea2636c5b918d9338e124916099c319ec33e86791a452f0e155800a943f011450f4897912e2f0c89381fd234505860b082ce93e727944f082f513e532c6714842d1bc1329e5f4836e98bb0bcc1808d009573184c2f288ad18ba2ae2650c0872a5120b660e8ae30b8e20b4362484f8d7215143488c8a908b213c3f54557908a155a644c959136509064a18a190482470a25bcc1d184632243098c1d18462b8cbde84b69937250c6038a3e95735d7c6f3975f085636ba556d61f017129862c2857f1b6925563098aac9287184c4a18955085a2982556caad15710dd61c98374992711dc1f24c8b82b6503a644c6630cca3392632c1b703a931762e2865f2aca55ca61bcc372462479c15490d498b310b46414c3b851a00c261cd0b1239e0ac48b44bef97de10b45fa4c378c26338c2c28ce0986b00ac0f64adb95a20bd456d48ad915a38a2619c6710919309e01889a9067130962f2871d23be468c1238ffc984716142bf8e2e8e232b8c2c2857f085a37ba120d2310486463a114c22904821c4260bcc23182e418c14a91429847305c1498291207d307e2e39575183130767338e711cbd30663329804982f44e482c829723a1305604381d6976300d401c80331e89019e0e780671761287e0248a1e9823184cb6e842d2eb9303e19d81090666510a605c1ef03d6262244bcbc3112d2d2e01a803700663cf25a4c2a9052a2daa5a2c09b0841162e5a58b490afe2d122c3c393279d16062c3858b0b0239725d0cba103f6080c8aa46558c821952603cc0723b243141559180980f301c85a82a7213d301e15482b122dd2ffe15482b122e12d2e2c28b4a97fb19147454bf38b5a5fda5f5c5e50532419c81982d320e52fa62a393b097cb0e7416b84f4974701145d14bdd837a00c25edc421083a0e9c1b94bd78c1a506a5e1c20103f207fc5d7913c912f2ebc44b4bb3932a07545d8c5490cb5224e0838892975f07bc9ee8988912f07ec101912e868300dc2a783870681031e44b870f018d2e8e02380431f912e8689d81fd23dd2e7e027820701112566219842d12b1248e49184be9733086c0e74b938292052c8f54b8b81d2038480d4041831601022f2c6130bca2b8e5718e2897131c7c38595fa96d3013c0444b639156303a5adcb5b24ea0e0492e4b5b8716)) (q (ReplayFast.packedGroup 6 0x137419e84270732118426f84711bce58fc9ed83ef296e14341d683d527da13f44168f2b24b2572493384a9094e100c20281a30146046219ec9e508160cf426e8c8929c606dc23a8d450286061c24887f50e4a1cac26f84db1396011401a84711aaa05dc47d81931572225c37a8bf28817279472981b709ba322423a8d4509be118426d84731aaa352c251840b11f605dc4e58189031639ac077900e867b27941d681b7092232246a584a1093a0f74734818708ea35143fa8b5b17e61c9c3c4833d065a49749338615237d39a6729849d9a96322426e81b71aaa12740c384db09be11d46a289cb032a38760bb88fa893b06dc6aa8d4b0942128c24e8c8909ba11cc26d84df27da11c423a840b07da351447d857102ee25544e58e6b01de387272ac79727aa068a44bc323112d1bd672a86ee823311cc37a81189ccf1fd4007872a8dfb07f4101898903a2449a003c0530dfa001c37787130f22031439f90149cbb575c8b34e55ac2e0e1c93a4e5381ea39aa0dbcd4109be06dc9ed4e4d9ebe3d540c58fa29c3b438481381892239385683a9035031640b2706d159052a42324f8d23b21ba063c81049e5894a352a4f1c9f113ea279416089e28ca719143294c9b82d2326a6a1c5091a85264e075899291570c2c455401d8d2e00721dec5cb0779187e0a8861e914f171cbb645b783f6229a2abc5570b6d31b62d78c6c825f050c09748c182ae3bf21e6c5bb0799119e10681ce874f0e9c2334047808e230203dc39900f500ee074803a802303ac0084df58cca60ba60bc5e93059301e6f6842b1b65286e7af822d21d1223e7dd822d22b1201e60b923288171bd40b841b78646102c0db847b0cab3c8c7908c8a836f06dc6a044ab9eda02f20dbc4db036e1d4430980f91d56286c5fe8f6d19ca0c220dbc1b708f63c8c7908c8b0817128c94041bb8946322a0dbc6130ea2069c6a0865509b6137c6f3845d0a1a3db4ac58089095610140cb80d12b9a18f4323864d1d0e223c1e8840b037606dc10844ab8a1a562c49983a1034612ac2549641084a0e942d88807180e11da6f8ca0d13fa0b044fd4def820e3b9a6f3c3991baf03f422d42df85be17026dec63d2da136168468d8523e936d622b83709b5f46dc85782a9234916de2db85af0841225e5d788968deb1aec37a4d9f8d760b84584865a97e749645f991ba9b2f0aa415390a09b2b09147b74d8b8cda1aa26c2c29522b1353e84491f12392437491d911922ae2dde082829516ed2e260748b889a9749cca8c91ca8ca7194c32b8c8a93cf437c84691f5204a48fc8e5919702860aa44f34743a1be42348fa923f0e864a12110c22105d902fe05f902098eb183cb7e964894c357841988e868b1b0e2c2c647fb8ff6154a36dc6db14c2362c1858d4a94c31b6c63a406794c2019a6a6c2c11a5935262d285ad04bd351e5ce826d184133f651f82c114a93396a2b82ec98770e8446483e29847013c0de87b4980f0c24c018c3a8def00d437b4bdd80a257741b48bdc95f74c5c30d49b78b8a172c5e345a195fa2b3457d8af50b422b7a4acc85b024d241e7e08f3702ee3f5214cc02725ad0556a2b82e880cf56bc6dc400b80ce11d400540ed9846241a033c0ed00ce055407a96050275002e005928081db256400594a12b8a03b403388b30a6e538c94785b3269e0c94a3b8171289e4fc4a5094fd0531256667295c501da33f247bc9b709d50466239811881db002c03380ed2c46068a42bc0e501d63fe2275cc0712b103b69f895ed01d909062d7847708e6201a033cce5048213ac03384f7116513ae120800b19ca5714a8e928e80cf0904672800b0c2657140d481a7251e57b40334241801657b46a6824102be03ec2758537035d13ae0058d4d251e1b9c32583250b4a513c31e947701f6184c6a482411a8e0dd467284c51d0e1f5419d951b02e223dcc15855d19d6082c42b84ea9a9b090467295c519fb33f44594d4987325f4a6a3d3f1121d28a65148bc69a370e646a34c2581ce03a48e24aff9a361b9a55cc0e715fd090600586e70c9618f4120978719ca057c0d484f509fe1f52120c00b2bda002c94785a5289e4fc467284c502be57141928323035213d46aa8d4519420e5ca0181eb048205dc47d96271a8a1b9c33a93f1289e49cc6128ab9052a304247bd82b19d629fc53c8ce111ed350ebe58d1ba51e1934a604d11a4b20ed47de41f583f607d48924cfd8a6e3502675d119211205dc7dc4ce580165282658cdf30666107a005c5310015308e43391f68017308c00588b2984713a46114b67970e2d9c0ed8bde993705ac61bc28b0061002e0ca800a815f0c5c0574c23801606541094bd7a7162f5a5f9c6152499002e298800a97cb050c0a490ba93072bec56682f915e912de1d09648851f30dc8e6415b90ce260a049c84713bd01e60bb81791f31002e00596f50d1622ca005c0930c260a3c96e851100f23db41d6938b27da002cacc847902b60dd465084c503360c9c093802b039e12dc8ad927524ce47dc92c902721c207ec0a280e511d9002e03c828f27164fb4288837500163db41d684c51a9206641cb84b7211e447490f926721c249640a1810502f254c2427d03302fa3d72049c28f001632840b083288017184c14792dd194201e4005847908f611d45f9969307ca213c61193d9004e024c1338be49847) (q (ReplayFast.packedGroup 6 0x101c6c586470c923b2a16fc00b2772389a162c03f2b8a03f41cc88011d7211ac23a8471079a066400c81950a26101c20084ff06720f544c382c50d76339c58482de858b238c44b8a94807f0c940cd82c51db2069c01f84390a25104e43386fd227a07e48d1403f864a066c162805526b6069c12e803f1db206540af83cd1c52328423a84130c9a24ec9468c3a8827532c61d43cd832a00646c5864d29960c22162c19b1db2144c2ab83ef082600fc19281950332057c0d385fb079a316c714951b08e2161c1bc8e890956287c4ad841f280613fc30383ad18ea409c84791f724ea4734870911d2482039401a8be5142e0b1421b4c759c522b8c7274c5b8a260bbc00c84ff208e362c00c86751c4e38b4530ce2b26be171ca7245fb9db2144c209803f064a06540cd815f0bf638a4a8d84710b0e3a244ad96c509fe0c1c61d45fb803213fc523847109da0e841f6824b083e362c326868d2bc20bb401788e30bf607b45304c3b9d4226ec74e4807900e46da616cd0d0179298687789bb185a316a4ddcd451c3a35524bfc8e3112e17ea209c475007f3b64209897f007e144c192819b02be31d42c3839314c2362a01fc19b1db20c9423c83e500aa144c984860f0c4e350472c8db11afa34f4187803e92ff104c61d84791db20c9431483e51a82396462d8db11a7a0c6401f4337af8a208c19b492b936625fc49589bb12de261446f4c3b832a104c76c83250c52350472c8aa718b634f418c8d7a88273b64192819b01ea144c21c841308f23b7476d8d8b0d1a538c61d8d932c3d3b76b4994e28873183ca2b82628827065407a8ed903360664209864d19ca3b7434684390726298276ec64b0c7a519221cc32511c6302c6a0801d218e40248379229245e46cc0a1843888273b642098d8b1db7066c289855701ea057ca8d8587072e256c2b98c3b2d31104e76c85130336104ca718c3b072e362ca8d4ed980160c9471393b91d12546a37ec2010df91c5e084833b0e2d029611180a49daf5e5c99d4ed599a2132465e4ed3a6aa50926d9cdb31aa6062c7e64ed1811e024479d4db3831a354a56dc091031a3af24c1cadb130502d607581ff0169354e805910503124322685d11721b6062c91b4cf9aa660ba411187b4975f10fc30095f12a450d261a484869637039c0718f3291cb0c5c472497d855225f256dcadb05e20bfc58d433386662eba5eaca9517aa2dd6180830316e9295e1608d2a8bf72aa45558a0714ae2a9c2fd8a40962f354c6d982c11a150f0e1e18d81162e0c6c67c4bd597aa2aa417e8cdc9d9f3b4476782ff1da53b4666e8c9105f22dd2767cbd505e235fa002c9c511c5000e15480048003549400086ef0e26000ca794ecb81f23b2a766d179178d3b2eb2d945707913b2693c90dd092e498a5d7cdf3175d3b1618d8315146d3b0e52f8a1105e228d252dcb7914b52e565bc8b9505fa32524faca192fb627d2760c9fd061e27ea75dc6810d0628f275bceb71d753afe2e385cb141d371e56488d9142123164628c9905f633ca62ecc5d18f12d5e5ab86d6905b20b46e34ebb9a62524c5a74eb79a620c3c18d8b1896c7436c158919291c32d8c470426f90765d3413782ce93eb27d418b8a4c9d6b0874b1241e383c60982756c65d2975204633b88110d393aae32f869c9d271a043418d1e9b1b20b472c444d889a11240444d3f9a7e35fa63bce9314b503ce0799788961316e432b8b0905d9273e63b89cf1b193aa6882907102ee3e8273fc601087e39fc8234ea78f2e02ecb2d809908411f5e3eb8e409d4b2e3c0568d50948f13fc23896c68faf296c3eb8a469d47446c7dd81772119396e6a882c11a1139461608a3e9af741bc88181771f3d34e67288d7b058234e269fcd3f1cb53a8672c8d7d058234f274ecaab1d3729041608a569b8f371c2148df89b2b180424c4d5b9f56420c0bb910e985b30b46ad8243048e3cba6adcd951e6530b674d8177185a090c1238fd0985b3f4c12290ea941330b45048d5a9d373f1c122904a9d330a541168b6c9d2b17849564ce78236600c67382ec9d270c54aa8929f298d035e07980d69d2343448708567214d18961cc8624975f18042124ba1975e2e82745ce472fbe392a744c3990c513a1e92a95c924c53a1633b86610f920afca464e81857e24da69fc2c11a7d36662ee8d98800f0dec1f880069cff094c20f4e7b930e26fa73ac04b00a21072738cd7318a24ebc6984d9987da189a0efc24703bd340ea718fb88ed70704b2842dd904e0b743b543ab9ae60c3c69842bd857a0eaa487c367006122ae571843300cd096612c890e905b340c603842d1b311526154905e838b136c26f95e682330c9408c41b791560c644704119823207143098eb1073206dc74685430a8a152400c81d51e52610451441c5823207142a1854505de131426e882d1e5139a655c91ca9ca70a548984d038866301a55cd17f0486091c7f64a83a34a471482a91bf2376215c6814903a10a240cb4290d694a310ac6f64a3ba34a42bc82a82c7236d2796a3086c486b30df41ac4897a0ea3e8c0bb91068fdf1fbc82a479da2023e6c0bb906a8deb1bd43ce818b031a3f3a3cecfd9031e424a37ad00f2196062488345a98b5216ec1f3449d93a25732239ca8314fe29441608a3a88170cb41bd835a867b06f43ce4119836e184c17784c50922) (ReplayFast.packedGroup 6 0x37ec3408a60848b4da4ad641dd8cda13bc31f93a70d1a0cf439040d188ea4862065c475250101ae27784ed138900ee8ee80cb2191001601d8cff000900ee0af81a7000a0b2c52983270d4613b44d080db0aea012c4d9825d051e2ae446f401db002336a002c15f030e001400e95c5073201ac0688339032605a40b58e7b2b8a358c75a83990cda0064a50815f2d1e4b940ee8601087e291caf88333007612320eec613073203f4ae2815f2b7e00f448c83fd06ea02243da81ef0362312c0ee91b5201643248ee922b247a3e8458d8245028a0e04019918504ea575cb4441dd92321a5c0ee95d7073a3f3412390ac873b0e74123912d23422ec4829439d96963fec8118ff51f86405c79c8fdf05520e04073887483bb135c7e68ffb1fea3fa412181dc8673562c4df983f29a2362a068c01d2b8a01ac00c800529420344192827b0671034600e95c500d603446b1819300320014a508187073a276c47184ff246d100e7d191b701ce0b1a1cec5dd007a23bc9d081ed11c6155a068c06b003a57141cc8019000a52840af958b137e0344adf84ff0c02188c2e788e3246d0346bc986030739032e155918480d70074ae283990032001407e815f2c7e116c1d6806b064a33a45cf80d10d76032c42d95930326358c0b58ba3084a01442018a5300623b2c0f7820b06560d1447c8bd523aa400c90d90c11f2a48140a280e119e910964c387b481a3034400f802112710346a5084b680d70074002818700d6032cae28d630d2e057c972874281971aec1cc80fd08b65714336815f2b162c2406581a32a7604ec326868d005a0bb4be296408197600c1cc80fd08b658fc0cb80d1080a1e5c3da89a9051a046c176847508f216b4457406b803a0e6407e845b2c7e0e8400295c52942057c0c3806b0326358c22b80cb084a57846c5442591c623bc1d084250c0e07b42abd00b23ba46d486491850443038c5e140cbadaa4af4c0481e114a501ae00e839901fa116cb1f83a12b8a0014a50815f2b16022406581a300d6088226bc2470492458a110c3992b32238c54a92371d1a3aa2065c01d0732057c07e80052b1602240f7963f075a116cae294a1032e034c20288e323ba46d4864922b028a1e5c7d080e711da4894238923680d75b5495e81e100d501ce97b80ca803b00140af801d268a01cc3008e750aae608c3154073834e007426b80050b0e05a40b5815f0c52155c192827d2b26294c110951b00e616aa110c15f034e007426b80050b0e18a413e8a5303263ad44ba892b044116ae1cb8c268b0f562c0af86290aae18ac19288f30bf60b9a26bc4d72a3600740028e89064a4874a5c8ece8aaf16ac2d9862089af007400284d70326006431489db064a0ce226bc01d000a057cac5822189da18aa00ec22100390e76471923e8443002c713401d834e00141108e750b0e0074a8d8ca113aa064c0cb80d3300639541ce81cf1a9660ec5e9401d844200142c38557003a064c73a81692b2626f426b84208aaf001400e85570b0d135e2da84d71b15161e00282211cea069c2c3951b19422754069801d073a0ca22c3c0050b0e0076192801c8b0f00141108e7502be0ca425bc01909da271419ccecf11c647f2162c5b10b761082110c005067212dc110885b2b2605ac162951b00e60e4c1cb87b5184e16ac2df85b328060b9432695910ae22002162c4b7044205ac19c959310b6001400c8d8b0c9a1a34a0a82e506ea18442df82c508e22f5490a4221896e064c19c8005098a0884714951b07261bf4963956f0b0d200663a92712116486c8f982932db91bf6714982b14ee372c6f68d611bd237ac33d972d05f6197422f4221896e064c19c800502be0884028982b12dd17ee32c911e8b0f388c71391790b0a301c93844b7867200140af8329096e216c174813b2b56068a25bc339000a131425b8e290b0e4b1caa5956f08ea538c7508d391d3a2c5c8bc8a511ab5161e767921c896f0014ac5833902be088600c832909da2714767822087fb013c12e892a86730c94002801c8077190c32586a8803b352c713400582be007401d8399000a39ec1944005832a007401d95c5073203f422d85110332057c1cc800485bf43e483081771f19001600c8697030e0ca46c58b9f0c9a0b9c7678987000a0f32163d1b72196403c8f08bc323110b16b5b892b184d00ee00e8195033606640af832905be144419c951b1942161c1cb88c907fa55c401d9355073900ee4649403143e069c01d84b7058d00ee714803b05890ff61fe976286730b7c288801d034e06540cd8199030e0ce42abc2e7087319346c5433982be0ca419c80190d2e0ca40af84ed173e238c76783cda1f2473c85e91ff112645da19cc0190d2e09dc7678a53096e13fc90b91fb21f6474c6f790be85bf00740ca85130016533471396792ffe3b3c3b642c785020ca2162cea11a72238c2c2924080774d5476794e32422481c90f91d72186482c7cc832d0406051401d422191c6480201fd21f20d2475c86193b704060b1a00ec195033606640c38325007e571407e83cd05be0b1428983391b1610041f783990cda0064326868d003a10fc4c3822108f222bc21bc5ad1089088621f864d044225fa00ecc0b143e1174c1f801d05da238c7cf9239220646cc863900923b648a40738381011e03140a2948a867300fcae282df0a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x528a2ddc2dd2e2220c43788775291e2f3c2a5cd772e5234d2119c075046638042178e05197a17ac5308827103e1fa4945854b261209a4b3d93411a0d152e5308d9b104e1d245db9741187908ce03a8233199e2f8c7219499291e199441389770e92369c5e5859d0bf25a6c2a58c50846708cc16eccd3142e5c42119c42f2e2220c437888350fd21d242f5948f179e08cc98482692cf636aa119c5eb0b765d0462a407580320b74b9088d919aa08cc6bc8e4b17a236b410b8ae300ea221a119ce4b15c6209c3a48bd11b5a2f0c03a929d04660854134930918ad01d60e081c700ea38da16ec9b3135a0b721b4d59326aa2d4c98486ff282a05ac13b8c9b251a0da43da42dd803221ec6bc8e4b17a233544d592a105ba150243dc01910b6392c5e88cd51c8a4a84413939727da305c71b8c5710f64d5437f94151c7e05ac3268bdd184501ae027806a935b00641848e4b17a233544d68e45182e315c984832100d701ac3564c17acca15024d9c01911b210bc28f84ff136639146d68bc30866302e7c9965b24192f0e5e18bd093670064605830891b326cc46c830116f5302e60583252611302e177842f18ae200e5e88e45100636b2603ce5323491fee2e287fa8b2b35e42ca8d36980b0aa43a24be781765e7c05e429f8afe0a7a5e9c6010f2e438c7534bc3815a36b25dac1c12c312e6e4178e40970b388415f8d2891bf1a0446f4b75a71e0dda58dc83f1c712c5e2ec862695c74a84c008ba894ef0c041818b7094cb1e94378980092b730bc5d5895b2de6374a530d80125422e6a52bcf4f1f1929469eb8a47b04e380a50bc8310de2275e4c3948f29ce2dca4eac6831a39273ea7394cf179926ce67982fd17cd26a665c82fd1769261e181830116e525fe9f68e3492df4fb46ed4965998e0bf45e0495b9baa0c0c5d549538c12098a2ddcdab1b5a327c6108d090b8e1a0418085ba846f172c1368215046d24e61608d30925752246d348df8cee1a0c69345638032334210dcd9127ae20c43ba8c210ac6327a0f1c21b03c522e67dc921902fa422245bcc1d1cc522be45b89ce86c7181c1b196b690eb192c24544f389e61a9a400c67711091f66bf78dd28e1b3534719469b8b9a574a33cd8270eae533a2b4c9bf276510be0d4801c86a7171c32e857f0cf260145328827104a4df43f487d12d6215a430b96af0d3607cc1a9842f029a015a361c42b182d18c64c28c548be70b0468e44c18d0613022d9d73b1a2d16569d78c568b2716142a0d3ed1c6d130614482fb061e124e31885930b29117e180834985f6323a152ccaf1bca357c180845e803b2a54002c01d000a51ec152433d9eda0d341dd42a5803a0b0c6b6801d000a0a949c593b91c5233842ed970927420cf46fd42a5803a0a94161c5112bd90a9615280051ada389c7128dd90a8217a400c8e290b661f6c35a8f6d178a5bfc6d0821725210a969c5801c800b38ac5ba801d000a0d2400e82c30d1638a432e82a5000a1b0c413937d1bf638946958dd925f212dc0ed8c4a867b38946958dd9067a312c1aa85f303b65a2c3bc43498a224d12161c00520ee0072152c01d000a1a4483b40059c4e0014715429fae2e1f641de400590021c34714834910ea007426085c71c521974358800517aa4eec413882526fa1d943e882c3053e336465f85e90afe5ac4b5782a509250b0e3f4937d1a762e142bf96b1077a076437f8c04853f38a414282bf05860a7c571811d27da13fca8f4875999221d449f48018e1a38a400e96c31c561a443028cc9127e209c41287d11bb234ac43f82c310023682449c605235521d6413937d0b6521163ec86168d3b4aec19e43499c5635b43868e291c4e3b3c32e9805104a1f443b2801d000a37ec6648d2b117219ec15f96712d5e254c34e829f1c4638940e084ff023a50ec33996c30aba0d2450e433d867a312a400c58527da388a34ec65d300a20943e88765053a1a740e085852546388a386c01d000a1bf6336868b0d4d007654a801d1c5917ee10e860304f64dcc4eb4447a74e25d4356804f06c60b3406d84470c55025e18382e70c8a1b3200ec097003a21846fd801d012e2f142fd821d0c063ad413d930904be1e5c2898663abae60ea2fdcbc517aa53e434086d7106238ac37894e684eb0afc4b1409784ea007418393e72b2655bc04b81d50bf62f1231dc585296917ee6648da11112388a13ace2717aa09d22ddc6652fd10cbe2ef832e8b0f1a34304887e803b35b4716801d0b0d16ce6fd8e250c76376200ec019003916ae2e793a0896f09ec97c81d91a924e8200ecd6d003a38aa1fec1c10e19007671684b7003a180c13d95f105f60ff4b9d8d2a8b0f295c7144557a77a4eec2ea8bc6896f0bec74988e3096e0a1c1448c82896f5404b9c866517e910962bf8a64803b38b400e8e291d42007471484251afe118e32e89652e25109600e8e291a7e0074714865d05f6109200ece2d003a35f46b38d7f2e2220c4378893f1921007600e8e571a7a0becb9d866519b5007674985eb0dae20c43788ecf1c5624fc9de801d27d6335a22fc6652e7510962f58e9308bd0ff6332866319ad0f8e30680b2879702f496b8ecb2a6a0f2c2ee809907c50776276846303b90e7635d8c8a867b4ebc695424589da13bc122965b0c550ce6b8c8bc68667009c97b8262803b551c00e8db084eb) (ReplayFast.packedGroup 6 0x553471f8e37277a209c40f937d257612dc2ca4541918a37942a08e450bda10b460f8e3f27da15e471b432f8a3e144c19781dd92ea18fc2cb96c903b90cbe462854127d627746f2832f1c89150628f882d0fc10b76143866515c6209c3cf87a926fa17cc6e18ba9119e12dc50441dd8cda1a344ba8597194d03ce33682dc80bf005c079805f1c0a005c079805f085e147ca47881f2516144c0ee85f713aa1b5a0eec42f291e207c94593711bfe147c2a081dd1ba115069a08d1680bf10bc28f85411002144c38686ff00be4f5c41a937d1c7a34d425b863080bf38f4721805f0af225fa37fc6ff085d212e28f87e10fbb10a46e247a790121e9c3d287dd0f364be425b92b716cd200e5ef92b71b8120062a0842f0a3e144c38681dd085e390c9eb866d106e1bcc34694bf2ea91f8622984ff24d91c366f185418cca1f84a47881f25164dc49eb8ddd085e147c28981dd1bbd03ce70380f3002e392c217948f104e4df42a08de51a6e38fc41f84b718ad17ce40492b717c11506a47882726fa37947228e3f029e5f542a08dac888f209c3cf92b681e703cc72541dd807a4cf2079c665002e10bc28f8de50cda07742238e4504f63ad4438803d01e5111e18083fb8b8e0cbe216882083bb19b4346851f05ba39144ba887103ba57ba16ed4bf2f7903ce0798628829f2994404407586ea2dd200bc2c3002d01ae330869e802f01ac00b8075029e218470182dd1c0d053e65e8e07029e2edc17e832f05ba39046b594531a4d0cbe183956e829f381c0a78e0305bb17cc6b2414f976e4f9c18394e32b2607546cd88891bf901d603a801700d6381c4b28bb71c0619dc16e970d029d0b7621789651c0e2edc70186770a3e0b74184876c85bb26c40a7ce0505ba30f203ac01700d6381c03a8cc5198e118c6614075802e01ac70380750cee198470089711c0901d67108e410cca237c4b8401780d6053c00b807505de52e4217832f07f60bbca5c43fb85e60bf45e68b8f179613249f38ecc80eb01d4217806b002e0fec3008ed51eda176c4bb96db1f6626947cc43fb80ea10bc035814f065f334476a8ccf22f25f1c122cccb27da327a03ac42f00d6053c00b86810a3e01d4264832f088e1804ba98f6d0bb65b6c386880110060fec75280ad0489200e4d292c690031c34401888518423134056880090073a946b788019f66071c65081d71ed51c365c7888516bd111e217806b029e005c1978075088e10bc2a584c922f24fb42c9c70d1add111e217806b029e005c1978075088e152e49c8d72888f1324be38e5a865f21849f383072b26075403a956f0992538c1978da717962224718432fa2f25f1c6d140758d02111c1978e410a965c3403a454b8bb61804b6d8bcd1aea36a405697d91f450cbeb88832f133a26645e68d75302e4fb4719432fae2220d46ba899d13322f346d49817042e19c4219832f1c65111e9f383072b260754ab794e3179a38cc4448da884671974a284017885e01ac0a7801719a2334c03bc65d0b25005e00b830105fa2f3a00bc01700d6053c119842f1d1613243408076802f01ac0a78233085e005c4d8972109921a04a71851f09fe01dc2238c551f3e0c6469a40778cc2514200bc06b029e08cc21784c90a3e152c1d086610992164c721971122f220d471a87490bc2005c03b459389921a04a28454b89fe486494092792476346c1918195064a066c88c91c9204235045d08ada846710bc28f8bcd05fa152c18482330eda164cb868e408b270f04723454b979a0bf42a58e4113621a045e68e4705ba314a2a5d71110621bc460c8e46829f053c7b68cd5029e5c84217806b11b2053c724867b099219847228e4b139e164cabe414f80d610bc400814f19a9083e2138d94829f1d1c724854b09921adc107851f1786218c33886cd1c8a36b4401843318ae212c30796bb029e346c7c7486390c6265c30089a5864a571424c49978a3e099405e8d1b1f5e36b42198e4490c739242648bc329c63eca400c42f0a3e538c27f876b97863ee237fc51f2679152ebc6886287f7176cb8243699aca30f44008e02848b221461042338d0201d66ba888518a501ae1199721048a380400c824500ea01ac2f58bb71c0a35941fd8d1c80d708cc1d08369002e1d9c03543aba34244b414a905286d308cc122801912ca2edc65e8e05187a5504b3288271bfa1d242f0876b0c9d0916119807500320da41228681132e333c7218bcb0cca1754a51806b07550da600c971110621bc44d5971110621bc4122893f10621dd400c8bcf134a152c035d3090dfe0da4190806a848b0064340824517c631447218bcb05bb17e440742458032091416e49ad90621bc44d5c9d719a50916b8888310de220d43a48019127e01de5e782fd179e315403b897e846710bc11980190a3e13fc5db8d9b015a340a119c019085e01d4119851f09fe091418489ad29c626aa4d6c51f09fe16ec90c42458a3e13fca71824513573ee44bbcc9f015a2dca122d4e31362147c27f82450a3e13fc7dc84479b5602b45e742458d02523c40f928b26e21b5c2fc8b5f189e308422380ad048a3ee24b2ca7712c9221e2dd9747192d21ee7dd817d224242322ddc2fd05e60c045cb4233803210bc28f84ff046616ec70083091c0a29dc5db8d9b086602b460545bb846601d42dd8ccf1c861a04a4c86650756)) (q (ReplayFast.packedGroup 6 0x366c70381dd08523eec792927306d203e405b4077885e00f47b6801700d601dc28f845324e6086c122c19529c64f0a10dc51f002e114c035807717ce3ebc0eecbb7015a366a03bc0771b1e10cc6e84077885a3672035c07700d6158c01e4077843600f47b68017085e01dc00c806b0bb655c412290770c921adc2ff96bb268a4e2c26481dd07fa595c4bb8ccd06aa3e92122c51f0a264f7ca8d83251d11086e01e821b271610bc264851f00ee005c14e421b885e01ac03b821b1eda00f210dc24519a901ae01e8019085e01dc10d947b271601ac1e085db2cf20bbc9d08f6d1aea38ec6d48bcd1a66314c10cc30b04310f069c580191c8251ec00c8f6d1aea1ad471d8da914f62f32035c42f0436005c01e807727160f04b3c85ff1eda01ac21383fa80d710bc035807687fb17fc1fdc3250931077601e85ff2cf200644d2406b899214843e287d100d634240ee8b828783132428f829d9eda114c14e83fb099249ac1ba83c087f710a46d343c1a4ba0d5471c429d885a002c935421b843600f400c842f00ee147c00b85131eda114c52784c9048a2f440ee8dac848b132474784351b4d086e01e8861007a10bc03b80170032147c7b6829d048a086c72485f71b5235d41cf8bcd1c665c3c95b421b9eda0a742a285db0d6e17f4b5d851f0a260064264821b1d1e10a45e18fb12eae3eaa14ec5db00320a747248681078222146ba43c1a742314a14ec4c904363a3c5e892b70f321e8c4048e3e84373db46d685db2ae20bbc7b6975304363542122c5fd0bb6568c33797f9072a4ab20a7c4c90d3d01de00b8caf007a01dc7b68019085e005c6f084c9007a4e2ca3d80171bba357c179814f0bb634649d082bf126e30c20a7cd910a3e377c229800b1cf901de00b8caf007a3db401e8077085e005c0a7867b099209146f28d5f110a5d4c6184245802e37946c897c71bbd053e00c8de080ef00f400b93e7060e564cab781d529c6257a01ec077007a32f2079c57f2a864c64453403d80ee334c03b803d085e03cc0a7829d19a2333476a865d12ce4ff4122429d8d164ee4667800b00bd053e3028691235641dc6688ed50efa333a079c017195e01de03b8e05007a005c03b8dc9085e03cc1808665029e380c70094cf20ee20949c5863d1a3a1d943e88dff050a0afca0e829d07fa37f20a7c3010bda24fc2168827183e380c2c2857f1bfa37fc302869110fe4fb46cd40f38602005c217803d00ee37249dc91ab2716179c3458e011bfe002c2168c1f0af21a9c3358dfc80ef00f403b80f3029d0cbe33d880d28521a820a7c42f029e391c33084c9065e38f44b3942d1c6a390c3d393ed1b550cbe34890771c8610b426486611a6a206434f414f885e4ee4a5092cd2716390c62a8d351c7a002c21681db06aa26048c89657231903ce01e8077085e523c41288290de61f44413937d06021994079832f0782053c1fd84c927fa148434f84272ffe34221fdce3b1a6612dc41f8c52829f523c413937d1c8238e40a787ed12550f06332869120ee3904264869f1a610cbe9dc92cd18a234c49c58b1a81e70fec2174077802e378c01e80170cca10bca4788250fa201dc07993b91bbd01de217948f104a1f44197807700161bf2197c51f09fe147c3098453131a3642079cde109921a7c68c40779bc2222c4b7405f8cda1a9a01ec05f197a017c669805f002e10bc03b803d01e626b49eb40f380be335201eccbb0d0203cc65a803d065e32da01ec03d16de518c65940f387820c0c5b74077802e10bc02f80f300ee15049eb8831106e1bc437992b119521974c088b6c8a8332ac67884478cba5e7203bccbb00ee32da197c65d09925142079c42f195e0cbc9eb8831106e1bc4379945d2562328c07985d927a650fc63d93a112ea2fb44c28ca481e710bc657851f199e10b4079432f995632bc2178b7b11b2111ca7340f38a261f8202fc0f31c0a005c02f80f3065e381ca47881f251629443ec8d5c865f523c40f928b1c0e0cbc528937112d2374c6e78b090cee5c4c36b8dd10bf217746179353043a2d4c13d953913710cbe703948f103e4a2c523842f1c0e523c40f928b26e2209c3a4879f0602374c6c7832f1b9e19dc2e986d71756256c2ce859b015a09ec94e83bf038e109ca5e8dcc865f363c28f8dd108a613fc4c642dd84f60a96184832881e7005c21782a501e6017c6f18e470cc24f5c41987d109921a7c69a42a581e6392a0eec42926ea4ada079c05f002e10bc33280f30d025134a47881f25164f5c6f084c90a4503ce217805f0cca523c41287d11c92132434f8d3680bf077470281dd05ba017c00b8301291e207c94582a50bee1b5c33a868301e62d5c9d389750bfa013ca1f855b0612575c9039147243e153c69040f3802e10bc16e948f00be077440f928b054a17dc36b86830cea19940798d24854b0c0433285b31ab9077616e805f002e10bc28f8681054a144c6f185411aee22140ee832f0bba4e8462a45419bc6212c6bb93eb1c861a5cb88899f134638d4c0b8bce865f10bc340888505e60a1c152832f1b8230ac25b827b0c061f6caf88309174e1d8c6dd87b106510cbe2fb839f065e09ec30195f10f4e200c5ef970f1cbd0cbe63588090f5220d44579332854b523c40f928b27ae0a9468c42dd9c0e392c00b842f0a3e144c02f88c5065e37942a08d7905ba) (ReplayFast.packedGroup 6 0xc940fa895909fe22e20fac1a906921db2000cf6d002e025c3ac81a5064a09f400081f507f65c8442d85dd002e0fa40268199089a0f9a1f4d80325364a8c00b91230bba0fa403b8863086e1c44154889687d30b9c32c82e90b7e1f841f44437889a213c49a892f0af624c21fdc34900ed07d60008017012e1d64192827f04f609f4b6781552c020d240fa819921c60fec0e283cda4025b8c36d41f58002025cb00802725360c9413f8155069209f400b8187038a00fc1e64001802e025c0d281a9064a09fc13d827d2d9e061c4e18127054625640d1912300420094af483490d3a11349ec837909b60d1c38b85a907ca0da42588ba31f324804909921123ae401c861920b03ea2e2c42987c507e2000216ed2cf2e922e7a0c2d4b909fd025e00b82dd0352025c0d38185032e06940cd8437091f1e5c75144378bb61adc0938f6d0ce200ac01286cb08ea116c25d86490f164d6c11243df8ce24dda0c2c3df002e0b740d481a708c2061421b846f8bb618a431186012f1211541ca83ba886f176c0d297530bf50fb68df8ff923761c248794185802e0b7419483df0352069c23094e305de025c00c85db034a184cb6781870c52188c21386012f1211540438391072a0eec08e89c322420a8c08088f91312097420188e30db606149e58ab91462315a1efcf6d05bb0b740cd83ed25010f2e91d919523e247247dc9157054e090c1168b5485bb0ca40d3846f1cc20f2c0d2846f05ba0fb4309818707bd0b76194812705ba043421b42dd824e17ec5a982dc87bf0f7c7c443cb891e0c24a2b86bb30060f2c2fe81ec8bf7049c015887088df0fb400b846f0a1a068c4e18bd319d511be1f6846f0bf6068c4e187de8b2f16b48b9446f865206a40d381a50bf6562c1848ce529c611bc2cb86288eb317f4a4a45fb87da06643f6459784221132237c6450b2e11bc31444498c02592c31343ed802e06a40d284ff208e177415285fb2b161d641f684490ad2200c75143ed8bba411c31383ed0b6a17f4bda92f125de0bb23acc1a910ca18a22fdc2a53006005c0d484ff27da07542fd90472d9e061c0cc888708ea128c3a597fd03da1d644c488888eb306a400b81a709fe0a942fd9803110e128c82396cf0e965ff40f6819b03324fb40ea8475034a11c474483ad0c26061c4329601309e022c0f7887f09d6221407587590fee0b1c7e78fe31fb22ddc7ff488783320a9400b81a909fe177482388870c45222644b8beb10fe086c12182a71805061620185250f861cd40c2817f1112471c56d901c911321ac44487b1029a2b6c7ff488997461d1455c96ec8e8b42bc7fc8daf22ce09243a248878d7611842da85af0bfa0bb4322864d097e08646db488595722a0a43fca3b180e415234ec8e30d3921c69d981ec8fdb061c110d0dd232a47c48e4822120411a7671487ed103e4a2c34e94c71b0121ae1bf8385248914a6101852888b7118422d486390c605ec0be902e90c73d040bc8f56909f213c0bc817b1e91214e61c82a9054e4272425cd5726991236230848c907f2ffc6cb90b6905b421c0be8fb49033190ca37476385ce1934174822326aa562c0d1876301b10f7e6bd83df120e07fc56d8ebd011a3d6a247d457091d203615486992bf1117e22f8e8a9007270c23a9121284212ea400c461097d1fb671494cf1a7d0f9e1f392f119f11f8617382e90c9a092c23897508fb31f4c321848a8fa711c4c0947c5829a051c3e2477d82921df23e2c4cf0db642ca3d8c14d028e42a23d3c6bb2d991e66123940c8efb051481446a1828a1a82234d4cb043a09744a98282823711a4146811a8ec7564c42d8031138e5f42386ce75121e107237fc3e52d261e5c73646438c7a190c25e42399f2608e487d46a1855221aa2f9ce290be60afc6954631855223f21c5c38b0c6249a41c392468b774f540aa449d93a207b21c5c38907150d2644385bb06910f9e12583e705ca2704326865930390f0634a849c87670ecc1e0469f87da34122cdc59b07810bf617e82b287fb10141fe42fd85ee0bf43e943cd879a47e48e7869923fd103e50488e310a610cc6c4830b18e1089606c8225081d0e2e1c1838b249d19be03292f5260d18c61c2838d2495139627284e3011118161c48383240517ce7148cdf19060b04648455b85e60bf45be43b3915a156c48e867705e60ecc160871d18111746038806f059d166e17982fd0b3516ce5e5842d175916764bd903b0522415a2cdcb91172a10b45c645979d2a26522cacc7d18b232122b1c20925ed0cce12e80f52c02515c199455b905a36322a0c57f0b0a317a261cc7318d2318c2bc8c1e84eb31bc6048c6116ca0a1413a44b788fa0fb222dc9c308ea12f21e0c3c12db910d67148cd717ea320c66c976719b90ff61c8845a87f7570c97884c2808f038c02343c18a3e3044a5343698902086214ec0f71a1908e60bb90648437417c87b81771f1501de03b90fe8433055ca0741dd82ae578a07cc19510b6564c17488f319f226e42d68223068a58041f38d8725b501de03c906880d7369c2148dde807b071c2e88238802f00f403b801725fa001200bc077007a03e42ed806b002e00649c5967905de4e84701947b1eda07746568c9d191a2dc45f88c7f043233020eecd65187a34747408dfe81f301dc035803d002e147c2898f6d10c2006435b8cbd1b92))) (q (q (ReplayFast.packedGroup 6 0x694093802527b2001a01fce41007e333a05cc4bb07fa068a01fc2bf1a61001e003803f034e12ac05c8183000e00fc0d480170652060408c81a709b612ac3388307017206940c3822503261a1c47781ef012e1b2423892ad03aa077c43f422589563a8a0c0c007034e02e400b832930621b2401f84ab034a06040c1c1911d4506067b68461077619c40c384bb004629149968ea30326279a01fc0071eda06a400080170a1a114c0ca8329034e12ac183801901725b3c4dd8e411d4201ac122402388c212ec6f983ba800f005c89181830002005c19481a9004604640c082a50326064400380b9030e279c667866f1b09008e00b81a903020a94230816b2c0213fc000819300a6064400380b9034e069424881870c8612ec25e848b0d2a0d2c1e78a450fa607bc1f78b9b1912351401f8d55028600d43958b8b0e2a4d94af9802283eb09d45fb41dfa47e40940ef8fba830306040c1c007250106061529803002e06a400384ff27da07542308001065202e40d38ea3030204646c28cce83033394322958281db43b482581771ee90296844911902f24862003c017224606541528017065206640cd850d017206a400096cf000e532c983846904ba0154322864d25ea4c6c9968d4f0c12179c23084ff014a1a7cbda9750814b0eb423082ef07ba560c3a5811901da390471c88b719de2f642ea95d31cc9001e0ca80b9000e33ac0038195054a600c0cc80b929c64fb40ea8d4e800f06a400b8195033202e4152811b3006066c0c384ff27da075400387ef043607fc444804f1372029424e87b4800f02e400b81a909fe0654152980327da07540c1846100025b3c1948199033614340d38491030e5804672886507ba007c32281cd2b0610ec3a5811903de0fac7208ccf04ea60f45ad8be50302014c9b280070e561fd20c0c85701c6406a05cc0b9002e0cd433881a5024e043495781a72f4e270c0d480010652068c0fa80d32502060489184750423352c5cd41f5af4e270c0d186b70ce20da40938025005609040fa86c1044a50c40ea8210844b1adc4e186c908b611d43248225097502e600b83350d6e19c41b481a5024e04349578025034e3db405c97a7020200ac89189c303520004b6784910a1a06ec0cd8181068e08f412e805518da4b4c0f4963d0d9612b40f7847f04e50d060a2863084e70e2c47c8a1f030e09cc6aa88fb19122fcc1f6846f24d60d048f4446f97e6179421bc3b501d90fb6807922d0e1248ca1f5c3ed238909ce0c38e411d424f2c4c98273281a1d742678729246a47ac4be90d886d3151434a8218868f000419a81a9002e14340c081bb034a049c0868671255e3db4080912313865b3c0c383b324d648cc8f490d70683203493a4335802e0694093810d004a0084bd389c3034e06a4000833506821aec58494cb05da16b42df83471096068c34a80d903ea09041b483eb2c7e48ec8e490dd232a2ffc1218d4118110faeb4e83eb07fa11e425d4369938611d423f84ff09760ff41254347834a049c1a0885b05de5e9c08682ed2996008458480170d760b4419a81a900025b3c08081870a1a066c21b8119124e0da41a3894086d316b489189c30922120423f836909fe092c9568695084e375c12083790806113455c846f09862fe2237c54124fa43848fb881b099e3012226d1c70f621d1221bc19b002e5e9c1a081a5024e043417685ad2996008458486bb066a00040c38ccf086e2e8404b43478b7e16b4a9583eb068e375a21bd1231c82120423a847f06d24ab434a8275048210d655c93ca86830cd400b81a5024e04044e18491030e0c241a48f99235e430c8eb80e7008a07fc0a29219025a11d423f872b242656e49034335834a049c16ec0252c0109365e6826d18a509060f581ed010623420ddc6b708f611d43a081ba83033db4229403f9a8a1fd464440238b02409a000c001032210dc00b8023007e09f413f81a5064a1b343218a531b7902a62fc824c807f008c00b81a9034e0004bd384611eda11ba011c2dd004601441c9803f034a26fa01fc001086e0b740118017094e127c19481a900a20e4c21d803f2d0e07bc0c98613030e13fc04bd1c920423ee40ef923a807f01441c981930bba438c9d98371066a025c01485470f4e1aec1708d9f2c020902011c0a9064a005c16e81a509b626fc011929b04fa09fcaf480012c860b74ac88437030e05fc43d803e82ff41d47d1817d240102a621b81a9267a0b7400b9123035202a40008193086e573434a85dd274256440c389e700ca4fb46c28434815300040c98017086e0ca416e95cd0d2a17749d083ad05de56440b18613030e11340ec806503d618a49f681ef2f26109c2f38a1f10fe4a043a184c508e2149c3e186f10e6a533c0bf818117ca039c1a0856b015208b475e8fe28ad72f1c2b58bde868349048a68341244d1136ac8818713cd112655c91b722ce09247fc42dd886e000400b97a7034a064c25d80510c86118424584bd06620e3c34a89bf05ba2ebc2244437832a00021f4c68f2c6212fa003d0d1219a3f3c00390d687cf250c8c4436189ba457a16ec4610fb2206204bd0471b69000600b809704fa09ec13f800100961e5c19281a50336065c21d876303ea52e41fd41f5824e136c01284bb06c20362000c09704fe09ec00b81a505ba025c19294b9012e0004b4a81a50352) (ReplayFast.packedGroup 6 0xa8c4e18081018600040b885190a2e06ec00f930f069a03f407781e904ba1bd447b8403002e3444466840e82d3060c03e8127021a11944e1808100020ca418485db0ce23d849bb85150a3211d434992d902d108864658220830b03f43144183818600040b882732692060c0c2845d039b26ec004c0010436002444b411ba97200040b8811a830b08940c182730186061436c8308830b061445c4183839a0004a40822504e6030c0b8818300ee0d245ca92c703ae211c4dd884f25b650ec51441cd80020734112c273018600049a482a504ea11740008171044a225a13ac0c31eda09d2152c0c304e6000428c82750bb618043114275800205c418483fa84e70004428426f95a22b7456782c115b10916a838514848318f443a422593763ada061c22501860c2211cc6f5157221fa112c0010433077c19441f98c82576a0efc0f52e5507563498eb31315073640a9782838b1e5c0008309069202947778eeb200e43fc86193b707c2576c0c4860f0b41060e7b683088303199c98881d682d311840939421097d052e230801e823713fc1a48238803f0db445240178b1639046988b4f05822c62004c3431a6232541868af88003005c36e80090002046c191801f0296216ca0b88b8829700041a4811b0646486208dc11b001300040ae82cf041a082400f80870ba20c8c96383270352002400b8491030e3db433895710d9a16b46a4963f0296216c95782e9282e193464d81910326211cae6836706622f1c68a8ab916c22d948728902829706a4000815d059e021cb1f8209064e3524106801f0646005cb678847056648044038b94823700040ae82cf010e17440d48323002e046c42d959309fe05a40a58dd7126605ae479816b0061052e00b81a900020574167811b001213fc00f83232b264fb442d85d1030206440c9816b0e1a0f043e9814a830323cc1a2894a82d306a427f801f00020c8c9f6885b064e18a41e7814b8002083419383230012211c43d9207178e451c2a7921e823700040ae82cf041a082400f8087064e0c8c00b96cf00120d24423920105665b54ba7825d1006064c03b401f803e0024940401f803e030e7b694e2803f06a427f83d700020c8c07a85bb00020c9c31480091a960004191800919da4872009c1f70e0900260ca80170dba005c00080130012174400f830711b5007e25284a31612007c08d85050a1a143c3a5832319f213fc052401f88f60e72009c017000206641918013001254cc17385d1122219143268659097e0cc424540098026000400b8323064e066c0ae80090a1e0b3c104825d00ee0bf444b401380020c8c0ae800912b20004a0b802b08ce005c2828323064e066c0ae850d0a1e0b3c104825d002655c47b685db04de211c1d982b32465004e1a49201108e0aca004c00900020c8cab794e28013005c282850d0a1e00243a580f500020c8c0aa81690692029407a83232c02007ca71815d0f2e3ae41f084db038a26843d680130c5618447758eef2bb50026a718f6d00025804013846701ea0c8c0aa832729c6022c0b48349014a0eb43cb81871d720f74803920120d246bc90991472422481c12380e50186052c1c481f900121c4a0bfd74d017905a600082dd282d048e01a803920f503e614a915a81a74784038c2b122e9016ebd388b8804725f4954890a800f214c61c90bd055645da000c1a9000e0c9400b805b0922061c03880010322064cb21817f01a6008c0b4887a80470c9400b96cf0692008c17e87672ae1034e8eb900721863e6483480e1011a0aa43fa872d0e561dc438a85b72bb202e68a395d722f900060388007064a069c02d800102aa3a8a000c00700b601c405c81972b160c940d28001002e5b3c0698077112e0d2417e8f6d0ce255c44e281cd0cd24f0cb25859a81a7001c02d80710172065c192969527b23db401383492536475c80390ff276e451c83480a5020a07ec0a4812310ca0f7438f921111e2481a05cd58b064a069c00b81a30f2e01dc44b87630047005c0d283252d9e0d2417e8f6d0ce24b1caa589c5039a11c40114071800e0c940d381a5002e448c02d80012d9e270cbd3812712b2068c015891f00e23db4aa58475017203e4069921d0b3649ca07cc3cd05fa48fa038c9c3002e12440c3834923ae430c8be886d243211d4b71405b800e0c94003805b1eda5a54ab885ad002e1434282800108a60654174807100ee166c12240718002001c02d80191eda19c4ab885ad032a0ba40d285a7002e143428284532a961adcb6781bb08fe086489084b100420e6c4e283b3079a0bf4919405b832a001c19281a7002e143428280010302016c9aa8155050201dc038931b17aa261c07c93c30fba26a202dc181002e448c0ca8007064a5b3c02d845f00ed016e00b8505000e0c940ca81812d9e448c05284ff0332066c2868001092221941ee834927b2475c80390c321fe4804908805b240e009c2f9877d01ca041c15485b307064a6c2ca88fd0386451a0c0c01708c206640cd8007064a069c0d2850d0a0a00042488959024e00ac08081810306379c25792db2636580c1bc81cf114a23e40f4834923ae401c86192011f3214a407083408307005c0c081a5024e04040158007064a25640cc819b09220d2494d921923ae401c86192011f3248448a3847f01c20514154803303f623f423a86048303)) (q (ReplayFast.packedGroup 6 0xa046a286f50b1603e443f40998012000c02d82ef002e1aec000879730062304a4081df01ea0c944a881cf185a1bd42f392f70666056c11c81c480ef17fc2ee8ecb0f5e189a036c64d0ca5016e00080090006005c03688c12692520407a96092696339200bd6230007016c00b800900025204001935528e601da001c0012902005c00498030006016c16882ef060e0c941918099023a270c0ab8851024e4f6c06f80ef02020a34176821d02d2079427582c7014611d423f844d04962ae430a8d1115c90266000805b000600241838323064a0bbc00b98032902225c10d87ef030603b410e94d305da02641469469030a0aa47aa909302ee40b20c2cb0f159e2c342f5880e81db079467d82a701d90606240940e82d300045a68d3115ae2be40c185d50549000e00189c3002e0004063c85101de1bd2051c9c30441000e0009481002e0024001935528e6016c03bc9130651000e00480012902005cc0181cf06460c9402d821b0fde225c001821d05da0a34a348e151c9a05dc8498a1b169243a2001c323002e002410d80012902600c0e7832510ce4d240f283cb27f601dc44b86f51c2a393407794df081210540bb8c251cd60fbc84991150006442a03bc9cd1375016e02d85ff002e002483b864d299a0bb42d6886e80b7028c004801700b654cc00082e705d201dc3268659051a088c13f89511cd606bc25f806f00620d9c28c40a38002145a04cc0990cfa1a0c5a84099961619dc587405b802e00240009803269252041928323039e028c02d889704361fbc433809901de39ac28c80170012000420484150b2e0bb43268659097e145a04cd8031d6a1bd40f28beb1572026202dc157024e4f6c146805a814727340a885972f4a04da02dc59705d9007eb939376802f005c32b85b900120b941838f2109fe1c5c2d7864900020eb437281090a32145c1f784010922572478340178012000400b805b2cde520400f80c702d251ec28c8517296e07a4a3980a30752244a0b4c009002e016c0638001003e52049a497a7209213fca3980a301f625340d782d71016505428c86450cb205a41fc40c7830a2452051c0170651007eb37905b20921aec03e81810bba007c051851900620e841fc828d122a031a0c2d36b051a50520b4c3db0915007e2ee938b102a05a400f40c78a32145c21f96c7018e5d8a0c0c86109fd052e07e92da81a70c041818acc812f42040be8fa880ef52049ae832880b7016c00bc00900020c1c17182e12f4e4d24a408325064601dc00b84ff2cde4fb40e784131696025c069938b04ce07a4a8d96f50a2a0904370825f1229034e0048001269213fc04b966f29025e9c17086bb0a32145c11294b7023235546a28c251726034c0f488070922052cb158c888297040c06140d396b60e2c063c47d0959030e1a080d311f9025e0a58274802f0c9400480172c4e106448a82e304be575c1f7800101de39ac30f819f2c9a0c8c91d91f124f2219c7dc90dd24de498c0748002802f01dc191832500120c1c00b938b1016025c0618d411c8247c493c86992505030e0048307064a4e2c405809700024d24bd3814b2a3e1b9204bc00129024d2400482e10d76546c976811903d619cc72087eb03e9005e03b8323064a0004a4093492f4e002417086bb247647c404b92790186053402990891f724724810926f006a2e2c0ff824707124d9406387990f760fbc216801709a1030eb1f814b139a375c1d0818110ce437484489f11762455a04bd3492f4e39ac739951b0946030c08c8c93113a230a03bc00905c60c1c35d8001012e01dc27f4097864a025cb268628812f184c1918325000252040c2966f12a2073c4c78096854b0a146fa4281a7f62be45a38ad7169a34c40c1828512c509d61ea83c70f4d099e3498461131612dc3724241a716182c28583a1083e1b944118240844b00044bc41f9a312250c86541d5810a073604382ce838b2bbc5658af12dde2bb2061c33b0212030c13241bb87ae114a0c1c34315f103e655c80f917de49d207cc0f923ed052e2038dd682373a648ab409793e2025a061c4a308ed02661538ae0802f124428d4009802e0c9c0044077ac6e007a004c017000205c4061811b29024d2419280fb0132052c9c58281259218f41fd92c727c258fc03b8009278622ac427414b8132000400b80fb1cd6254419293490236030c0b885190a2e0fec7b6963f02960fec963807727862e54427806780ce10cc63a4099802e03ec0009481018602649c5879725ae515c14080270c1a099a04cc001002e03ec4a883252902046c06181710a324b5ca2b80bd0502009c04c860f2536071435b93e10bc619042e0411b802e000407d88508187005c00080c303060c9408d9721003d060e000807d002e09fc96b80bd0bba0c940c186b703f21b320c1c32506923bbc192827f25ae02f42ee8eeb2bb505a6b6383a1104639fa061c001002e09fc4284017802e0004a39407d8bfe180428c40178186060c00b807d01fa00040b881cc80fb060c00083290612176c7b0801f8a2a205428c4017830601f403f8081018600040b889c30546049c016802b08ca04340b4832906123db4338801725b207a4987834d01fa03bc5eb81d52a360dcc37a88f7003e2fcc6aa858b086d007e720843515d5005e0c1807d06520c247b68169024e1194015802d00fe) (q (ReplayFast.packedGroup 6 0x44c403f8087010626848b3832325aa46bc158800114460a5c82a92df21e625643b944318812035a0a4d1cd029200040c38043215e0ae48e48daf086256cc080912120a910c615c90af236e36bc40695b3238e11d482a4149810612bc9ed4043895e010c8e280fd0291010e2578043029325448e5404389c241542618323234a05248db84bd21e6109c01a8151095e020407780f5034e138c7fc8ed11f021fbc0c6950b13da27a41d683b5086610c48dd89ef00863d8430088670ab232c2261c4c3235e12f48798151026e044c17391b705a6138482a817914a913ae10689090cd60b3a271c3ef1132472cb0e84b31f0d1386a4d84c38332472a25ec111032251a2014c029155912de04381ef06de0cac4d344afa39614b48e444ad875a0ed4b438f80895737c45084387870e4732253c1030e7a0a54bd1449f9ff647941f891e2893b22fc7e6449b8bde15fc422971689031b8c3664441835a06ac04443e9889e1384220804d00a20fa4282852d009e012c0269049064e09743f588cb10e50f1e2ee8601078e411a23ec2d3168511de307860925e111be0c782b10da6576222fc2fb05f2277a22dc4ff24dd1136001911a84ff09fc6bb8bcf05e2334a11ac5d528161d3411a4441809a49fa21ec115027d10de287801c886b0fdc3d494b0884b5b3c00e441f8bd210921f1c1d904d20f8a1d9ceb526b64efc1d9441b8a2e4a02208c287042e5fea18cc3190d065b5a207d3711c71100e347866d08c20d6a1fed38b153228fc502840307fa00642078a19061610443a78a9a88230c2c10b8e4104da1ce43a982ef258e2ac2207c40f1eda298a207d3e90806085c54283fd08062a6c1fe86b527d2103c54a83ad0032002c21987cb08220b0c54e89eb09920c3491a441194fe114c264926a881f4fa41fe9821150a2a6c3e58a7487fb0ff49c58a98880751ec52a43fd8bb651ecab8975305de286452a83f9147e24dc15f8a2c857b51ec349907908c217fc35c86711eda176c1ad8be9057a06fa035c06b086610b46c843fb8cca4a8417f94d685bb0fec7b693e525fa13a426c851f302a10bc1fe82dd08062c7c6a88b9d1b4636a464f8dad062a1f32201c4d909d213e49f28f6d07f6605428f842f25fa0ff4a71876b098a136427484f927ca3db41fd98150a3e10bc97e83fd05ba538cbf08ad5171e2f345e383152ccd0b767228b3b1ae6369c5e58ccf05ba38c21fec00b1c8234c459d8d731796333cbba8e3087f74bf426c83fb00162a6a1fdc4e9153a2a849f292fd098a2a6c8bc8a9684a7094c549867b158d0f669cd863a87a317ac1ec43c587a20f141b3400f81ca0fc40074349924235e2189c2092d1908fe1898a21047e297a189c94f146e0c4c50941e391c21aac0f18b1c84ff1af41a4827e856707f48a34185830a0aca1fcc01915390fb60948e9087c318dc54c43d5873e1e7caaa42758c1e02ca010c02104e903e601080f881ef008407b4181804206020dfc021037d077601081dc879b0084a07439d80420e7204fc021013d0f2e010969882a700840a943c98042257206bc02101ad0f1e01087ae87830084bd543b380424d4a12dc02104b50ea601086a4822b008408a438b804254821b4c0210791043e010810e816f008405b4367804217021adc0210cb50d2e2e39654868f008435d9360868b0bd4516405d862e0afc02e40d381a619e2152c2a51c810d0e196835a8683171c2e98a6a866b394454e43338b5a16d4310418586360c7460140af8bea0d54057812903b6061217ed6a11aed061631c818482d7564c0b542eb86363ab2170c0d3167d0b7618a86c6858f505c08682e685672c1c18c8ae8854b152c722429dafda3792140c6450c9a116c35741598042056213fca2d05ea295205eca5d061e2922039c0bd2d2a01fc03942678eae5502129c677200101cea3f80bb017a0974013807284831da452f4225887a1bfa110c1631b65078e0c388e4824b021409240ff89c603fa058c60903c5010e02180b083a71b5446a41858d0a126a0b9c64d17b90496043893a821319b45ac40ff8c86241203dce9b1c5100867908f25004201ec0928eb91d2e0422037c0ff00dd0496192807a80df0e640b9402183a60084001806e80f7074c0108003004216bc2d386232b5101be2d785a70249008632486410d5201ec0378021030a0c8cad08849024e089203dc22104ce094c12086490c8201ec1944267b08e094e11080fd276a0e6406d42218c92190435483270441090632486411a1d042608485431dd63ca474189471d8d08e61cc85352a4d08967758e9f052e3b1a110d84b1d6256840c281090676150cc288aae84374fec4f741f581ea071600081ae833b1be43c4889e830b3c9400093b5083619242d784dd0881060e1818aca81ef03dc14e80bc80b72c9c02d8b0282d306740b8415b9cd612fa07cc4110c021024129862681e7197407940ed907e48ea051c711055201c204cc2a921b901de2ff8b1680b72c441608b28801317642ee95230c51000e02d80030b72195c004962305d9016e0048003002e01dc02d80990c8a4f84a71409985d6088cb00407780b60c1c004405b80b6005c001800901ea055202dc0030002230400b80090132600c001805b1d721aec000879729a64e2ca7181ed07ba0f8403b948103be03d41928951039e30b42af84130c16) (ReplayFast.packedGroup 6 0x6e00d84fd00fa00640ad83fd00f6146454e8a9b15425c4c41a87e914c6554c2bf94b71531056e00c800281f3000c4f5407d80fa14649f482bc80fb01f40dc84610ce203e42588401081a176c35b935b037d03e628581b908c219c435b815b06b6100c25a85db0d6e000c4f180f90de9056e03e85db08c219c432686cd26920c94a4084991ec227340ad401b8ce24ddc00d85190ce20864a1c946f1056178c2ef8df3269258fc42880ef11910866aa5801b0372137408c80031c8228cc56189ef18ee282a0efc0ef10a1006e338869300361b2a0dcd47b060e06e427e8519003221843a3935527ce000ca5b89f500f6286410d97d712aa20d43f4955314da28e451388f514cd06e618392aa811b0e7476f407b80320ff4555807b140e0c1c43092c714822a9c551808d145d06cea3d800302e2231a08ad46929c21a4c08a41a389ba002a0a4c00327e1024e0019344811b0064ab68e28810700744f64051a82e083414d404f8e460482021c389029a1bea00ac043215e013c00a90f3031646da00ad1cb2392010c857808d20aa050c00a966f095e520404191bf00a203f4a878e732c9a5cac7c091c71ff24694070837f094e073c8984051808642bc0469055028600542578171010646fc8e2837d00a203bc3cb9627122a5cac7c08419043a4694612825f094e575c8984051808642bc028804e811b020c8df8043215e06cc473847f08ea47148dd91c7113212b44944083809e010c857819f00a33fe40c791b6809f010c857804f238e020c82a8157011a46bc19191a5236e049c0808050811b12bc00a808320aa23047c082ef011a05ecbd390f2811b12bc00a808320aa230404984af002a055ca4082a2810712bc00a8043215e020c8d781491f0205f404989e105264694b9592d501be03bc7fc808d08de39720a4c083002a12bc10c4083808642bc081804f238e0c8c8d291b700a320348e6404f808642bc00a84af02be472402891a527b606bc8e280ef01ea3fe47c0847520aa040c8db897d0e561c54af9804f239501462578015239211d482a815f008642bc0d7934903be4b5419180df01de3e048d78ff902fa023404989cb08de00648b3866f13e5013e00a84af07de58ec44c4015a396066c7fc91b7002a459c12e8249006f000450c4015802a124402190af23960654879810703363fe40228083030e013c02881a3005e06c405881b5037244c41bb8037237e125c8e381490875068e02780830876014411e8015008642bc8e5819521e6066c7fc80450106061c1bc81a3238e125c8df8391071e47148e691bb10ae00e477087132c26594c8d281fd0ac644c45cc82628347472c0cd8083032a43cc7fc91b707320e5c1c991c5237646fc196960706b105260488399072e47148dd95d5065a501a028c051238e057c02791cb236e066c7fc819521e6020c0f58565034e10ec5298399072e46fc8e291bb065a0d62028d1cb032a43cc0cd8ff90122010c8578107236e020c0c380510e561ccc4be91a503ca009c0d38323235e4b5c0a4847c80a3005402190af092e46fc8e691cb0336020c0288391238a215c0d14051809e10ea00ad1cb032a43cc0c38043215e041c02891c7076e1cac38a819b1ff200548e28857236e0244aec91671dc208f48e681a3a9aa01948984015830e010c85791cb032a43cc0838051238e0edc395879503363fe404880450106068c1bc8395072246ec8df8039065a0d0c00a8565051e06c40f441a3a39603f48db819b1ff2020c0d2843b16d2459c12e824911b9014602190af239606548db819b1ff2020c0c3815f070e014407e81a280a3061c8e5819503360e1c04183cf00a210ea1e7d1cb0336471442b8043215e06547fc8187237e0fac271837d1cce11e482a438787320e5c1c983ea83472da4044916704ba0924469414982f63e02041c08307ba43ca041c043215e041c2578387003a020c0a4816303450e1e02190af020e0f3c04191ca83471e5c0d14083830e010c04183d7057207bc25093cb070d0f3e02190af020e12bc04182b903de061c1e791c7239636bc1c386970992000c51e43cf808642bc08384af010607bc04381872a361a5c1c3d0af028a0ae48db8daf2bea25f20a4c4e11f02052404181ef030e3fe402190af028a041c1c38abf0e56146a1c3c387098647121c3c38723760f3c8e441498a4e3fe40298043215e041c0a494e31f010526041852902924712294c0e10066020c02190af028a07bc0c384c30dde1c9428d44c38706130a293c3d7010607bc0c384af28fe1e2c7c091c50066309402190af236e01140a2810712fa1cacb0b9365098746ec1c491c908e2471a1ebc187237e0f5c1ee90f30106010c85781070a4e1cac38a84c31f024724a3f8eb91ff257548e244c3a3920f748798033010646fc02190af020e149c395814507ae01fc04384af0986309407084551ff210248e544c3809207bc9b2837f0985149e02190af030e146a261c37b238e11c48dd43d7a39246fc024808303de061c1eb8f810066010c857814509864714612837d26ca0f7439590f3020e146e4be91b68987020c02190af028a0f5c7c083ad237e0f3c8dd84c301c213847fc43dd832a472a1ebc3ad07ae0f748e291bb237e020c02190af028a130c270885689c72264270c19b2395130e0f788ec8107469402190af041a))))) (q (q (q (ReplayFast.packedGroup 6 0x28346688ac715621ad410b96e70ef25c1c0c2c1a913d505be1d6861308a6047c937416d873e17b42e4879f0f521fa43f883bf24a608a415e4161902e286208fc42b14e9019e2f0806680f701ec554406381ee101c0dd400d808a07ec14a8555023e018c38f800d0dd504fe2e985cd14e24fb455a41358cc216140e387fa814328ac09a80a1152104d613380bba68228f2050c019151e006c0d0409588661f04292408d8f1e20942ab407d887a5214a4d951e80d71194146835a80cf0e841e4404380064a0201fd08d02fa3eea00dc03f00321d1cc0a85eb003651ec033851727ce0584183956f05a21af444884b50dae20d44198837272e1fa43e886f300d6023432f8585285e3aacab985532436220c30b803900fa2434148830501d622a43bf804280d738a4bb08da880cf006c0b093e7060e55bc43098150e8e006400e806700d6000454e406b803a01ac0008a8480d70e1c264883522f20252033ce411c723804718865f19de12b200dc86127ce0584183956f302a1d1c00d8067014201acb988d2a80d701ac042c001153501ae42d816b136e16140358da52aa61ff43c7813e80d7161404280bb00d6138c1d3406b80d6346424d8c30817704d40008a748143019c00d816127ce0c1cab78861302a1d1c5e380a11c6212d46968e2f0afe0a7c0428c4d026a376a050c00100f5019e00c93e71c66006c9f3801910c239044db8747302a38a40b083071a6638ec2bc8085056e378409a8c528037058400c874711224f9c183956f10c2605401f85eb003638a436b8835106e4df43f486f30142019c2e28e290bd62244aa986171106344c6df88ad04d20adc9938c2903b209d2033ce2900ce1492050c8910bd61b5c41b86f32ec236e200dc0190e8e605401f85eb02c222449f383072ade006c36b8835012b1fa4046cda31c4638bc2bf9552803700fc3a3801b0ce20c1c45a833b0d5e02343a3818502d90236bd39354807f058400c874710c2390471c85f1011a15ec32f803f1021023643093e71c61006e3a3830700361934a0a81850ce2006c25183070c9a023423a86ce811b4f9c183956f05ca088c63280bb04d5006e35b867109b613140b080190e8e224423093e7060e55bc430981528f60d6c145828d012a25cc28c800300360d4c046905b26d601ec1a68c33043617ac9af8359106a109c219875526fa1fa4b2488cd142a0ebc534408d88c2023204ac3070d6e19c4230835b051a137c26d8161012a4d541f5905b02de0dc430780a0812b0254338830720b6225204ac1610d6e19c4230835b05164f9c5d984a1060e55bc6f9828d09b61314430874700620dc411182e9012a564404d8c330472006449681d304d508e611c964b25310586183867108520584140820706790a060b086b70ce210a4230869506b60a341458307050205ac1b582d71246136c26f83eb03ca15d216bd74b05d10a069f3842902c21adc33884610d2a0d6c14683072ade2184c0a947b08b20b5c24286af050202341b6851885af1a546f98447097e0b5c09b44598d6e19c421484610d2a0d6c1458161060e136c26f83eb03ca0cf6bc2949483a7074c766877a82c31adc338842908c21a541ad828d060e4f9c00c95710b4a0ca434a846103aa505ca4a857104120dac0b0833c888f37cca234429a7ce0c1cc0a956f2ae216942d684290ce20064bd392af0c9a19642b88df309160e4ca8d4429860e0ba21d7c3af174a5acc68943af8afe5c5c1de8b7e82db120c41a93970cee0c1c29f85c52a8a55242a898152ade351c21983af18964a4c5e2413f9792333431d8e2e810b10b433f97c280e710a440484590a41007e042801f07fa183494784f90005007e6ba83ad28620ff49c58073003e35c409f857b0afe360a09fcfb7015a2e3a042c13f1aea35dc0b68d5f088e35b49f8938b0a5a02120b6cd7502da60846b6416d827e05b416183ad0a3e13fc2648491116649e20b6c13f099235dc32e93fd1abd04fe9f48d64810b35c41d6816d2ef6021496498210c7a01d467b8b15095e357a042c139290a04fc09e86510912121c016808528e105b6b60846109b21a4c281981b02d9138e19d88b489c320d4b8944c395ea0b0457944b58b9217146d144af825255aa256d2ff29da4dc2253c3fd1541045e347811687730eb421983b909fe5f0208bc66d22460564446404b8096045a09ac04b02691106025844082d7012c0b5406f809601ba24cc04b09c911be02584f28877012c21d4451809615a2227c04b19cd10d6025844e8833012cb04440f80961142206c04b1391100e02589c687d7012c4e243dd809625321cec04b0fcd0d4e02589bc8063012c01840898096022206dc0db0097012c1ce887c85f317b41a9404b85f2012a1ebc18f21210f3e2988537250100160028b34873b000442f438f8bd62bea1c3d711081d0dde93d981924c90d6695c86d6868745f415591d6809b1ac410a85a28097012c02686f485470a8c8de42f9830e412215ec5ed2dc105b6a8f946f090e12e43398df2822f045c61b816c85473fd41f891c085373e7c7be82431ee50a3e38a8ee084bf17dc060843484332dac17c8c86837f1de441a86348373183c983407d83fe080c30c401b8036605400d84f90ce2140c9bb86dd0fae006c2818a9d1542394400d850309f219c416e943906762a8445a93e514b1) (ReplayFast.packedGroup 6 0xfbc04083f124160dbc017802d2186062403f81bf1dc2555c11e81e522f906fe00e80f51f32054cbd390ff01be03ec00a80ef200e00cc0689213071206ec1f783f1241650fc90383b501020dbc19587130f0a0fd20ddc02d218653d43899653018b080490f401d81a2486400e81be811f06ec90e401da4260e2401690c3008a074c0a381fb1f3254b4392870f11361efc07497a721fe023c90c810702a63bb40c480c52baa0edc09583ef2416487424a943f003a07dc90341fb83a648649098389005a430c0a397a721fe041c0a980451dda11fc90380390f2e401c0c4809101ca23c437786fb0e561c3c3df83b70256031490e8495003a07de90f842d099248042c8858f055e153434441d38172487a0dfd21d200e06ee0cd884c83030acc90f401d8a5a00744264153af4e054a0b4c53927b5054e90e816902a6482c90c84b102ae3bbc0c04153a1fe054c903832d005a430c08380d124260e140a3849103760edc08f87270e5e1e243de833f09a615ec90f41bb805a430c0c3818910a203bc803419d831648020b4c52d2431054e23f92188223007459a40b983fa07dc05c41018ace45f2016c02d243903c603c90fe81cf3ae403c40498a6e4862016c1991176066401680491f32038407480e7200e48448d7840904b214cc1228518805b00b47cc8049837e4862016c11123ae484c0a684bd03a643fc0a881990092482c25980f12c3a1e84016810120d25444908816f076a481c0ce81a12b61012608891d7242605341bf80330092054c9b2871f097a43fc0cc9513293641a20a9c1a10223066477781530c8a06ec0e9811102d2543417241d38332526c83490ff014a01e40dfc0f5128906ee0dd9007033227ac900818d097a43fa0ddc0ef128a48620c2c697000503c61c481852a224842034c147092e481c90f8381006601140dd91af037e227c3c687870f061e44205873f0aca159c2c183ef22fa03c403441bf808a487c9038497028e06ec8d784c5070206fc3c887b709a60c9cb7141bf837646bc1c0803308161cfc2b285670af615f41f7917d298a03c607880e1200d06ee1c0803301ce080437c86ef298a1e243c8889f0af6102a0c9c141028a02248eb820d032506868eb8203243d067602480532b7a482a0c9c20922fa021c1ce801500fe520406d80012402090c50c825d0326066c3cb935527e2211c255418586fe0e149058331240d05be5c4951282c3112450c41298e0e1f8a08fc23b0ebe125c20540eb8a6e39aa05dc20707b9020e59a80bb02de020c075868f03b903ae59a816f01061ddc0b04083825205bc59a80eb0f2e354c041877681d703ac818816f152a3d640be90f90646047c0778e6b0d59047e08f812982de2cd405d812882ef19341e640eb830a05bc59a80bb01d604a60a8866d078103ae9a48697166a02ec54a811f01de21440d7972b1cd6050475484310f3a067402281771e863e0c7ce803502f20e2416f83251ef207fc07581290ded05de022803302f605dc07482df20da415c1928389209a4bcc0ff8129825213520ced02b02ee3d420c2cb350f2e52049a4841702a21bd20b7ca9500062cd454a816102de52049a48151082e3aa205dc6bb017505be6a987971d510586a4d885101de354a041c07b26925204041866d023e12cc0a889cd078215cc28c411f8dea2cd205dc8b11d5d020e54a8083000655ea04ac24b0749020e40a8e2720f25b3c34986b90cda068c89182cd02b20f04357880111264bc203dc003152901ce3468d8a80bf281453a811f026a017c54f8a9d147e0e7c2f6865d0b92550c41388250f3e1fa43b283bf0c3628b4117822d1249017e0b78aa100e6017c33693a280bf29d4039811f00be1a341f08a8480bf13a402f407382de29d41cf85ed023e01ec04a84c509ba01cc05d8a8701064f5c31b825f106a2a942c38a1881770d6431693fc80e71ac41cf85ed0b922aac5498073033a4ff42908abd069e18bc3e3868d288e1fc43d487e902c1025603d816f026a29d408f8095033a0d3c05d8a930d1e20042e483ad146a270caa0818507aa209a0cec39f0bda17241f987a50f461e6c37887f9077e1b1430d822f142102ee1aa8abd0d1a017a04ac07b14ea0e7c2f6811f012a12449eb8637106a1ea41f9834f0176020c552825f0d1a511c50c40bb8b921a041c793d7106a1fa41a58201073e17b43d483f701c60fcc1a880490f3e0a8441886f106b2204c47584cb033902560d08a8701764a2c04a41a180f619b42308a75026a0e7c2e48a95077202543cf928b104e276203dc13502de047c564807b149653ac9a0418589fe121a0b7c16d295204d408f83ad0c26114c22d416d953a29d408f816d073e17b42e49487104e1ea43f483f30c2e0d3c2bf943b153105b654f813587fa006454e81352b9e29d41cf811f02da1c0c0c2416d94ea1af403d816d14ea1af403d96a70ff24a2c0b7416d8e762ad209ac671026a006453a83fd05de17b4563830714ba2834b928a48826b047c1d68613026a114c78a8f1107fa49cc35e807b14ea047c28c818702da061641a816fb04e2a8209ac11f026a1b2429695a724e504d6177801914ea0e7c2f6811f07fa0c1c0b79431034206144fe8a25026a29620c2c39f0bda17240dd81850bda0c54aa48599067206fa0ddc6b5142228d455a82170a7e1c0431d41a194ba)) (q (ReplayFast.packedGroup 6 0x5a0418d8a22808f283c525831b2d0101068fa882f1c1a334201cc0fb01d614c41cb91ed22a645ac86d90871f6a20b4148823100c100d6192800480530cc4014402f85fa2cfa009c7972232004c91d402d971e059456a401399d63ee40bd80130002270c86e8323031647c41548b06803b03bc0ab8127004a0a34a6580d4800b0014777801d200e039407080e324223e648d7921d0a66486407b861d00c500763cb80051f3203a49088eef243a066c20485332692035a002c0050a3e00b4861801d20d2040c0a1802f0242000490e8003008212443bb402f805e484c01690c3007248441c4801d20d2050c01a80450e3e4d940d0802d2186011400e9069006a050c0179213007248441c4871f26ca0c9c0628014808300bc9098047200e00b4861801d20d2040c02480410e31012601690c3003a41a40a18103005e484c002851f007248441c4921d008e401c09080030d2e134c3db80418e4a01e41db4039a43a001428f80570096482c1c8802f242600b4861801d20d2050c02280fd08aa0eb401c8491098e50fc1b79207065612dc04789a68073012c905839100ae001428f80fd08aa0eb40239007005a430c00e90690206050c02081c90242062438f90ff0e16586c01c4041800a147c07e802f242600b4861801d20d2040c0a180450092016402081952e560682025c057000a147c0179213005a430c00e90690206050c022837f092e487402080fd0096481c0278069075a108c3c487b9013901a607e845500024d22027c02f242600b4861849706fe0074834810302863c040278589243d015e016802f2426430c02b920b092e0fbc00e906900d203f490e80050a3e040c0a180450082012c903873f0f261e4438d87b7024202760c284d2808300d4a628697008101a6017921306fe482c02bc4012439011e023921c80970e5404e404780920014023920b00ae48440cd8069013624540b8905b00965052034c0ef005e484c01690c3092e00748348143006a011487f80a507de1e5c7cc80bb010e01a490f80d5004e02e4377879103ca04041ae40bb803a41a401690c3013a2282052c02f242600b4861849700d2537a04ec1ef011f06840ae808880d308f401690c3003a41a40818143006a011490f8011235e0c9c12a81a10186480202bc02f242600b4861851f1dde10240cd950508623e641ca8068808f001404784150a3e3bbc077960f0336067cb7293ad1f32537c87f809d008e0e442184047805a430c00e90690206050c0228eef24224864023847706ce0f6c6f98559030256c2023c02d218600748348143240e0ed40b74005805e484c01690c3008e015c90e849724160014047c01d20d2583c0cf80f0800b00b480390c300f2007402b804709224874002852d014a01beb1188b880af011c0179213005a430c00e90690206012402b881b00de401c03cc18f240101be0c3801d0f2e487407788b90a5a5caa02bc049005e484c01690c3003a41a40a18035008a015c8eb802f242600b4861801d20d2050c26887b70f721c9438d812f057654da024c02f24260e3490f4047a432246c54a402f8092003e90e802f242200b4861801d20d2050c01a8045001e01bc0af8915032a3bf480380e5243256ec0b8966f290203ec00d801509fe11c41d69207070607948be81f3008e1be446b884680df43fc0179211003a41a40af808f00de07d403c406fa1fe00b4861801d20d2040c0a181212b661c64387873113d6066c8039201012201bc1858b42811f00b40ce90c2801f00b4861815f001e061c04790ff031239bc803408f801e057c90c802d218656ec90080ef031e401a007c00f011e06544f5408f805a430c00e90690206050c00781210e321c3c0af823d005e484487f806f200e03bc42c406f81ca3b82007c01d20d2003c87f80a500f203d400080ea801f057c0179211032a06bc077806f001e401a037c17128ea145a020c0032b61003e01690c3003a41a4081814309221284096920b0e560df4007402f873200bc02c90ff005a430c00e906902be03f40d781871396480434b839901fa057c04480db03de00b4861801d20d2050c8eb8041055257d202cd0ff003a41a407380a480733e64a879218805f39cc90e401d80265e9c87f4013805a430c0ce802d2186041c00e921101fa054c00980392b8a14ec1cc819301b604ac01783288073007490880fd02a6055c01690c3242608ec90e920b0a660e44b2b8401029611542ee8450805f0074908802d21860e6403780bb0685004e39687710026484c00e921101fa055c1cc808903de00b4861853b0326054cae2869701b6475c16482a92401004e00e921101fa004c803808f2431004e01690c3020e007490880910026016407080e31f3246bc01783d3240d00be00e9211243e1cb43b88727005a430c017917d0072482c1c8839d23ae0aacb1040398ace047a017c01d242203f40ab802d218601147778b9f040e0e44905832d023e1bb42b281b103ce095c12883692cb5004e048802d2186051c39587150e4e041c00e921101fa055c0228ee1047a00bc8d7921f29aa451c1058089072a0e44903920b00720cb408f80130dda15948be81b103cd00be01690c3028e00749088045243e0e3410095b9157e481c1e98f98803b054cbd390ff003a037c07d801501de401c07a8f990066034490983890376) (q (ReplayFast.packedGroup 6 0x39c5508a9b020a2a14086907914e90436b5380fa820b222c07dd3ed152d03de0738aa1140a4b349dc8a19153609b40d186ad064e0052073ca3f0d0603dc0738a55140a03ec407810185fe28b207dc6bb0bd617e42f885f71536286454c8a750bba4ba207cc5f9149219743d597ba81ef13f454f40e789fa2a7c51f8345014f0c3c1448683092502960038628807b085c052856d007900b607380a7015a00b2078c533000500b60009119003600b2053d7a701ce029c0748307117103a6000817081cf0eb468140e58a3e05c422b842f212a548ca1c40d1884a06ca041c3c30105033637385112de90326435925106f6497a030c30900c1018e0ae8062818b000417040c38c8a05da05cc66112490296178841081471ae408a409d8a5a13fa035c6bb00d502662848436812302040924079800e0ca201cc4ed09de022200bc039002d018e0af86ac80731af403182ff05ea2df200bcb871a020bc464340078132005c1928005000e00e41fe8a4b0146288a01cc01700720c94193807928ee030c001407982e2005c1928005000e533404e8017064a001400383fd00f1005e00b809081470bfc4fd4063843231e200bc325000a001c051801700c500fe47f80a506025f7200bc327013203ec01c8851064a028c002800705c216ec46c8057063a0294a0a93550872005c01f40a5981a0c0447f40a380360c940028007013b156c0998b6a81330004048c007147d01e651b8a2305ea292a031cc5d05f6540a015c46109b60d944524007805603ec01c8273000d012e066923e80570c9401c80fb000e055c0d7895900c6001c0258325064e0064a5c801b0fae1adc002815701f609a44e18127001a19c4ab8954b0056043c1038b9f0b8611d423f81e90cea15bc1cd8427071e3b0a02cd23b013247c2025d38b000e055c01c80fb064e06bcb679599001a081c46881e8801b028c0fc400780960c941938005001a016405184bd000e05e487682a721ed001e0038327001a016405184bd064a001403c808f26aa253c00d8dc6811f51dc0ca94cc80f30c94003800d00b2001404e832500f209ec024827f0ce24a649f085ad049e598409a40799432253c0524059800e0c9400280012f5e0164172809d127a003202cc325000e012c07d81a5173e0de4bd78207000a061c32681bd0506245c2b2812500b2216c0b582e906560d7c0c8819524ca0ddc42190de80b30a0c32c864d0c8a09fc96393e1088e0eea006c007001a065491f400d80f200340258325000a0c9c8f08293000e061c01c8059220e041445e87190e1e1cc401a90cb055a07c4248809d247e00140c3819b201e02440b382d5011d02761fe827e811f0764134851307de032436f8a3480f30c9c00381f9006b066491f400d80960c94002832723c20a4c00380fb2b26000400681f9097a055494d968113f1003619297af2bae0ba40ca962304d5001e0258325064e00d4003959300e200148f08be5219607e4bd7891704aa575c174900f229a588c7d180572d0203840064071897a01e2031c32500c1001e07d8039035e05447358035064a0c9c356804700e24b1c192832719a209fc03195d7000d01c69c2808e806b0c9407d8327006a027405c800500e212f4a34802502260354173917521ee3ffc1698249182501c61938325006a027405c8070818751e434586a880e301c485d40bb862e0c3460940b9922e4b3cac9938b036e078a04ec325000a00d40258327013a0a5c89f95d7253645d401582b128d242ea04ec325064e027436a80b911d2564c9aa929b2c4644fc1188f8a813b0c9c19280bb007242ec158917504aa3ffc0c78afd27e24b3407c403580960c94154809d006a0a4c05d80c32b264d54a3a929b2c4623a484d82311ea9030e192809d009600d414980bb04f60aa401c80c327e24fa4966800319a2031418689ea818b324464a8c8d00164f32061c03500960a4c05c40bb897a53849aa93e9017302e418d830d193102e657a830f15f90276025809d052600d204ec2a705520c9404e959311fe245c05d831701722bf205dcbfb0173533425e90a6813b0274185830d15bd0276609831715e9012e0259075064e0a9c82f404ba096012c01c80b9013a41d205cc0fb02a2071204ed5d7013902961858a5e813b0c94002804b097a40d4169832720be5ebc174904505222892025d075205a0c9c2a44047a3c248d434c9240807300e4bd383250356049c08682e7008100e601c83250083573c0304039864e4fd419280392b26011c22084e70356073c489840f06660b94020934a808f0c94ae781ab009601840238659081a0b92025d7a7024e04341738060808f0c9c9fa820b064a573c0d480fb00c201a402580eb000a16ec45c804680970c9419381a90072573c103827d27ea018407d8269013a121c9a5848906760b94173867328ae12f445c804a813b0c9c10593f50081023e0318cd080f30b9c146946880d351dca3c939280c71674278406184fe001202cd10702f241d202bcfa302fa41d2027cb3d02ca35d2025ca1913d6012c6988a430bde5a5c524404b8e220c5c1f34039864a573c01c4049972a296a01cc27703560fac0d4832501f60c9c01a827f2b2650549aa9475253612f4322864d2c465e9c2378039008e22e4020c52d0081011e4f58dc7008e01244fd89f9141a0c6cb8a404985fe) (ReplayFast.packedGroup 6 0x48ec88c91f121ba408408380e3004500ae003802b01d101a691d82472041017e02a843b006e066c28680012d9e00d4003830701d2017c015c02b03d5017e0748aa103b2276c3eb8a9d00be5c4c41a937d2d6200ac7b68a6880ab00dc0cd850d00025b3c02a81a7000e021c0d48a9505de03a40ec8629084e11542ee97932766179c7b693ed012201a453f8a810d3629e2048cac9027e2082034c069153a1a6c54b4069958a2acc55d9827264a1ffa02ac087006e066c0ca850d0352000454a8035000e06946eb8a9b01d2081400a96cf0922061c02f8807191207246a28069026a01540f080c32f72043ca659275085a11ca034ca1904da091c4ff80e7204100de0d381a5000e06a401a800106460d8401b8091002a12440c3923f21be47d4417806881230c1cb67818702321f5c2ed8e890ce21b2c0738475012208fc2d5845526b5024686589cb20e900de191803506c20004b678491030e437c91f91f50096051452681310e5a1e045258187061227ec16880f9063d00d60cb80070122097401a8199025e00da048c19901620c8c04f89c301224b4c6c24091800e065c0cc8191006a02c419181a50266270c09d80150002069c0f0895308d2199ca2b888f012104ee04f800100ca04ec50c4133a7e2513cabd8132827704ec12383aa82773fec7e182951fbd04d62d897428163066409a80b1026a00d40c88199000e069c09d81e5041201e209dc0650532600c4c840b1a89e520c03c405792a616f402b40919d82284202bc0550c1202c434a836500ae024420184b8826b01e40cb8191000e06949aa825d0412018400c82ce826730d409d412f89ae3fa41218ff48257593404d87e50975048609580070646001451681210bb660fc95a8a5505820bc44fd41218daa1a5c095815d0242001c1918015059e5d340ea820d041204bc3eb85bb1072282a097c0072ae200542f18d4929c6117441c8807129e27ea095c121000e2a541918015000a04ac03f81ef041a28b4330827f021a16ec9e88b4b1082283c33b944d0a46149423184cd099e4c0a095c69726b9048636a8041835a06a44f5804113ea04ac191800702ba4d5410e8115025e04841674041864600140209593145a043483a829708ce4532020c323008104b683a8297229904ae7628240822b4d5410e968c81d309740b040c582e2013c88d403f82ba00fa04fc0011459025e003801480d307fc3504057843e027c12d8262809311240068ae0807f04d4b1181352f4e0c8c0008049000e18a401f404982d222e201fc323026a5e9c0a38019029604ac02494a1000a000401f4049826a03a40a381530646052c0958049025a04d4bd380010242015c8d5868b0b6a182c172865900d212f4191800727b60314a8e87eb0e3a025c90640c580320274bda88010eed015e191959308ce051c0a58121026a04ac00c812d2f4e001c00280151072015c22480c511b20c6c5aa4049826603f409a97a70646001c0248115000901260aa8323009200120aac1550266052cba6832328ee04d4bd38001003204ac002803f818a25ac01f88d882ab04cc0d6800300021b743bb4153826a12f4191814b025600640968001000e34c45f180e92b260484233815902aa295c84b93fb02e904ce0a581350002001c0d7808907225e9c1918133022a573c5f1412d826a0c8c0968914828f052c1674135828e03bc1918135000a000413f80710dea03120a3c133026a0c8c0a3414b82a604d40a541538646054c00241599a62295c84b8155045a306c5b24155a34e42ac158915c82a70b2c03f8323000e588c09680e900362f8c0a994772b7603c46a04153818a5e9c00088d9117256ec4b5803f863600fa0a5c2cb2e9a0c8c0028147800209fc06280711da61bd209ac3230002006416795cf290104ce1918004825704ac096c001000e03a410e812f059e04b4090825c825f01fc189412d8002001c167801901de04b4095968d043a0182095c12b059d04b6167801902420182095c01926aa0182092c1e525ee4c1a090c0072b2607940f4821d26aa254cb1380ef06c6022208fd0db23260aac8f6411b993e342415f8da8822b35540be8d44821f2554aca8e40821b4b7c163410583a206d427592d32b2e510207bc00101ee121c080c531250103de24380f702be001c00a948126924f6c4598419091a0f9444e88b90ce60c8c0eb91f12112046c7dc40f7911a13a4109841a811b023454f8101094d0236502808d153603dc54e8a2d27da0bfc60c83d9152d04060468a9b140a03dc54e8f6d153e19742f586770b960404ac040f7811a041407b8a3f15364d0455041058cda023454d868b03461a9a07bca0500322a7c41886f1254228b2046c0e701ee5b2c0468a9d0c7e0f1a046c0e7140a023417786d102022a7a046c0f7087e039c1d0934f152e197c07b843f01ce0e849a78a9713ee0cec5028a2d1eda4a5c0468a9e81ef039c07b83df153d03de50285d514ea03dc55085f701ce28b417f92a1103e4a2c9eb8a85020a574c54e41058cda223434791230c7e056207bc5ff01ee2a5407dc0072f0103de40a8a8527722a7453a84c927162a644b380fa81cf13f427b8a9501ce2a7c5508a0501ee2a7432e949d10521bcc08285dd0bfe043440a8a84821b13249b34105940a13f454f84f7152a03dc54e865d293a20943e888270fd2)))) (q (q (ReplayFast.packedGroup 6 0xdcc1b782250f2e0b14b2586070795014e3cb841c80a3014c003803302ae2144036800b0586029c27a95c5287a11ec23c84c500f218a415c805101a62a347208a7d156e158432e810f065d029e35c80a680db2144019800700da02fc35d8f2708ea066c09a823f1ded01b603688510066014c003815709ea032c03c810d000e2a840908e41017a201a065c253152a131454285230f824a2c55086d727ae179c2fc86251432173c53a40bf80a6055c053c0790752049a036c0532b8a0e6406d807880a7001c019806d0646214401a80cb032a066c23a80e12b8a34bc02986471b15014e2898053307e0bb4053405387de0e640c38ce3075a014c05f40e1833606540038015204248ec941911923e235041018ada80a7515c1c584071ca9010e01f80788067000407581011cd5004ea71803f002640847dc80e10066001c009927923e20534029801503fe4a0c356838d0d324e6428f804281bb00fc0204061843a037201dd59303ca01848fe91b500763e841178b8280c301840a990c1215a428c85c822f054e2e0a0a9c18f1fea3fec801822f05522e0a030cf53031e3ce200cc01900c1005e00c801682a300644b2414b80322e120a3c019130504fe00c8ebe8277006460741378032255a099c0191a5104c600c8b32825f0064624411d80322bba08dc0191589044e00c8e20820f006454f41058032283a07fc019149503e600c8a9081cb006455d40e3803229ba069c0191581034600c8e04818b006470d40c38032387a05dc0191bed02c600c8e42814f0064184409d8032331a049c0191781024600c84fe811b0064073809c80af006459f402f964a5dbc00c803d00ae05c488d802f162a0bec01b4057807a0d1c59e8057168100f6280852d007a023425e962713e10236282803d1336140c280852d16822c9402b81171679016e3418b0680af00640698b3e807b015c01e852d21ba446408384910a3e14cc298926f24f20e2440d4057807a14b400988ca807b14b401e9119002640840c6923a807b129401e803f0d5900f629685050a0614cc0d6815109661404a4d813724de009408996e524c6408467583f119ca016a01bc019167e2d0458a80a7160d006600c8036805702344ff401f842a1d241d88236803705cc2b840198036006400f803d00ae3db4015408b8b8e1afc41486f3085a1492041c3212bf9017e01980ad04e101561108d5307ae3f5a027c091006f00dc000803c806f006c01b8f6d003200ac00f4037807a013c00d801f006e130c02a82bf0032000c00f83ad0daa006413780ad23ea05fc7dd4055960e00de02a8037003e0c5402794c710621dd401e965d190100de01e801b00aa0eb400c800316fa02b401b40558036007c36a805502e2020a02ac01f0f9220dc37997610036013c00f82c10f9220dc379805f192a3a142648d69075a006c02a405f803e013c29280070e76083cbf640118286004202ac04f003e1b5400c82a51aa210cc27085c9003e1b5402780190fd259542c2857f0b2635c438194b7073e0a7201ec04f003e006c67e402d93a60ad200fc01f154200b402b8054805b00b400f8e2c805b1d1c00080190a3e05c400f83490899007e1fe805f00aa1d1c00f8cf7170602b417b8001190200f4583401f80aa00b400c84f901a2017c049944f0116007c02a802d09f20eb405880bb086649d4229883b05864f6a058d3f1289e013c24082ef016102ee049944f27e2007c5e582f70175022e02785850af6022c71c409380aa00b427c815a803f015401684f90032000c02a805f0e8e2e3c00c801f1826013ca278d712cea1f6c3e796eb191d017e1fe805f00aa1d1c00c800100064fc40498cf7160e300c5c1831105b5024e02f801900064fc4a278093258e0bbc05dc00100aa1d1c02780b11ae2304c58a8b8f03b602ec2bb808b1ae502c600080b112022bdc5748e81167102c65b98bc91d022d7a049c00100aa1d1c6b78b3712022f1a02fc05507fa015e27c802c80ab1d1c02a80571eda0ff46a8805f1b460bbc00c93e50006513c9f88d091b4a046c49b8c2080bf4b1c65182f3000901563a380551af23544027801907fa017c001944f27c635c202fc05f009e4c7c27d82ef0c7a4b246098d73191e21745c7405580ae3db40458c9f07fa0004027828700aa0afc5ce859f12c20c342c28b2080ab2dfc6988b0102ca0152045c3fd00324bf4049405f87fa0064b35809280af3db46d64055850e18ec10b82f12df5013e7b68019153a006c00c804f00060004062404f8ce20064c0a84f905ba4f9466883f9000200b402a80e5009e35646dc8761038e04748738c151dad015600c802d174900dea718fba8057396c6d44023804601e400080550056008c0028007002a5b3c01a81a5034e061c0748037134208ac02b819500be580404595d7229a426c7f190e908fa091c071828f0e65017eaeb93d080af005411780e91caa3cec9e88fa3048e06d450c80572b35015601580232d9e06940e6819b034e00040d28089041a00d40038e55108e00de5088121141900ae0118035034e00ac0cd807901fe036a015c68f004600140d48007034a069c03c82cb0002027c24c80e9020a00ac00c809080573c8c8ab81dd052e4222011c323224600dc0cd8195035200041918035000e061c02a843b00be0054015823d0046024607384fe8047) (ReplayFast.packedGroup 6 0x1060208078809309b45c14047835201fa00fc6b3042a17bc13685cb25421994b328827289208d43a487550fd218cc33f81c3046e02a41de861b003e586c094858c804f003483b4013804e004c9f8827b0a6618a2013c02700265dec02392c9009a2cea013c50700264fc429692c92ef6011c698863d2ede1ae403e96e5000e009c10f95fd00b1011e00992c90c7a4fc4296976f0a0e5dec35c807d008e0134b138533000e201c47d818b1911011ebb780132592141c9c5977b001a18348d58b3d008e147c596887902622c8c43b8b1308be0be2023c0132ef64b249f8852d0c7a5dbc0058507271601d435c807d1d91004e0d48507008e41dc00994df0099004e0239077268a14c4006852d0bfe001c4f581712f02004a023c04727165dbc2838d31005a2cea023c047000e0122023d76f00a2141c0c394df008e4d0c4f8404daede061c02640518a0e061ca6f976f0a5a1b9c026c047001a05c2024c1a915d200541368ad48063196414683a3006100b67008c511bbe02bc71c400d805a06a40268049057200b403c82e300a2141c348869326865044003880503da00342248c0280a300b428386910c1a0142024c04d005a141c34880490c1a0874028d77b00da201403b4049805a06a4326802d0a0e1a4c9a194110092001c02882e5064647847ff818f21750146016850728221a442da977d05c64a3c074852d2a1a042c0374049805a141ca08864d0d221a4c00389eb00925df41718449000a060c08e404985ca012440281ec809b00b428386910d261934a658d4305ce0bb4030977d008e012600394e106460122023d4e10de900b6349802d02221a2c0168a950006061c023868b005a38a4348934528ee01449428d3b0afe34f2023c63d014500ce8f09579219500b60168033008e1a2c51f800324f500b6019802d0d16132469940478d26002c019868b1a624d140018a3e8067013401686910d161a4c040804701064d0c82d88050066566c5b19236806703b40f4808719420dcc019408395fe011e040804d005a1a2c3498003008e5efc4f5408181021a2c001804e81032bfca3b804d0d264d0c028c69129020c8c3748050809b013403fc00100f7013c940404d8c9a0b0c348868b0d26023c001804f032a532c1768a1904465df4023800d06425d3406c8448808f192c31e95992a3e1f544d7402ba7de4a84015402d8d2600b40238bb9008e1a4c326850703522eac5698b81009a2d740608317201e0186030941105d9013602386930c9a2e040d485070d22183410e941529964fc49a1806d0a5a59bc04181e901d9011e348864d008e183410e94cb009a141c0d4966f00da01de0f4883c80db01fc13b93f8809b011c016868b00f64fc2023c02d0d221a2c34980471a3e38a47048c3f02220c5c3a78e0b00f64d12023c6910d26011c6cd81a9009a2bfcb3781ed0d1601b403b850728224d0c003803f001a1124600404d809a06a429685070c7a537c05189f080ef2a3451e8a19151e0a7c545406d8bfe03ea026c1a90d262caa023c02d0d2601340888507009a1a4c023937b1655011e026806d0d221a2c349804715ce2cb4598829f165d011e000804680db1a4c0d48b04809b00b43498dfb030e0eb434886930a0e538c02693450a5a20140f68d1d01a230f435885d7042a01b454585a314e501b600380ad05350136348868b0d26011c0a8804d1a4e04cc6918c011a4a09b420f404d815a01347d18317025e310c62386c3185d01362eb80c3188a37440268e16808f1a2c349816d151900b604086910d161a4c326802d008e2e0c5df8bbb177a19742e3857f0f662d74a0a82ef16e221a49dd4047810200b434886930c7a011ca748303104e1d2403b806d1c2e024c621973f12da193c6cd8bb51c1d01b603b8081008e53a441387e90d2619d4049809d0afe17a407983bd103a366c03693ed18810276049808100ee011c01694e910521cdc4128765104e4df418186930c9a18f46928c452cea384404e81c10172330a04ec55d0b5a17841768d9b02c64a22049c0470a3e1a2c0a440778102011c345802d29d2209c9be87490606147c34886930c7a349c70c8e4100ee05246234077ae7e193cb2f8d9b0382586470940478d161a4c54786910d262a2c3498a3d010200b4023869314320a7c54640478cba1a4c326941505de502c51e8a2d151a209415f96d2805b193428f86910d161a4c9a28003005a532c75a827b2c9a28f45168a8f1516280c03b82bf2f222a22016c68b0a3e4d14001869314061a2c28f93450006020434886930cea2a3c28f8a19151628f40ed802d062e4624a4181eb1942011a016ca2d057e0a1495083fb104a072401640818a3e1a2c349811301260274330814b0102030c9a2800301f102063488693018a04cc34581130cea15fc2f485cb1cee1fccaae83e3025d01b6a2e8e79104e5724be64053800e16aa019d0db28da49da014c0290102055c01981ad09e900ce23a847b0caa00a42748475034e00ca028c1eb001900ce345841a8053014427480510a6e14ec298803308f2001c0d4813900520f9444e801501c6366c53688550cba19ec029834114d6002c0208a7123ea17ac92b92731f76437cac08383045e051405a405380a214ec0524029806601440d489eb027211e429b853b0a62072c01480532a0a0152014c3930052)) (q (ReplayFast.packedGroup 6 0x374356401f803e006a002c01b000a006400fc1a900ad001600c8005002b00345504005805a286400d8697020e0c740028a2d0cca007cb238b82800b0bbc516967d005a286418e801500f2043494d8004802b041c5168665005a286400a81068037006c006804c8037295400d83351541015e35d804f022d015625e8010809b28b409f8aa1020e2a741e88a0480733504013402f802e00b200ac9490029006e0068018802710141c880d680230044a4d8013091e446c017802c802748fc01c80130022446c016804d003600ba026c02d009a2952008d11b005a004491f401b8036087401b404d862a0d2201cc039003201c401c948126922734003800b0646008a01cc02d1a1600b402a81df0f2e3a8c0274021804200e201bc4bd2f4a51a2017d23f031a4092016c02f00262d044f58057005a00dc49f8af6806f00bc0168881167a00fc9fa402d805a00be017800f003100be5a086d5005e051c01b402f95ee00bc59280570cca2b542ea82ff00b626d2017c05715ee1b544f5948f103e4a2c5839337005e145c9a0804d000e2b54574821d0cc60162017c02f296e2ce2017c05715ee27acab3948e801b184c006402d805e00b2029c053005901861d9802c80bb0fa40164059a6b200b2004c009005901365e9802c80973ad401640498c2658fa023c61302750116b86802c807710d401640398c2653ba019c0b7005900c6301802c8053176401640278c5200b2007c027001b00a40188a19001e004c00680030dcd00c60078033001a00c4009800d0dce000c01680330a2a026404f8097047a09b41268105140219840454033a7165b3c016803300ae2cf459c87b3160d00ce00680130dce000c9c58a2d0066039407f811b0afe0172019ca3f15321ecc54e4031a7820332016c0391c4e00cc700803b1c8234c4058865d005a00c441287d1029e333a01cc0b11a62004c7228045167600e43e493ed106246a471840458a3e00cc21740398162369c2e980131c8a00ec6988e4105d62cea019c085167600cc6988a9b007600e4349801300062014a27949f1c7207b499f8c508077003c01cc0b1199e2a6c1808085167634c472287c90eae00c2019cd7316f200c440f92bb153635cc05882fb006634c473882d92d822cea019cd731a6202c472284c1153500c605893bd298624aa016c0b1199e0c0454d4029801a4b22012d6f11539003e00786fc802b012400a400f801e110ca50850f0d161b9430592c9271601e4a41807929be00fc01640238c521ab4108401b806a03bca34802501a9002e0078023079e001c0af93db0c52001c1e7800f004652040af81af01de006c9ed84dd023213147208029001612a420e982b1bd237e405d86770465002e01483cf0016003c08c804b1a6100a61e78007001e008ca40815f035e03bc26e80f527b6046417784c5094612840018a9501a603a4026808d14d614bca9582630ae207aa00dc4dd27d255ec9c5800303d603a2008c18b21bd003e008801b00520f3c0af81af01de5204003800e805b001c074400f80321ddc402812504ba003a014c01100360f3c0058439009e1d4400c8007008e532c0cd8a1900d2005200dc029002200641e7800702be0994a8d876f072e3a2400d80e707ca2ff4b118ce48037001c0488d41153500460008011079e1ddc4594011879e22cc336815f035e03d407793db0052004400d802d0d1a181c0358421168a0e8404887de805b057c9ed81af01de1074459866d269200a45ed83370a5e024200dc02d164a0f3c45980110cda521400580290d2e057c0d780ef26924f6c01c846b08e2024400d807306e9006e1d68b2502be0f3c0d780f501de037ca4093db000e002c1d1801b093e127483e80310eb607fc01981032cde23b4afb81250556462a01cca1d203d00b6014802d08d611b407b402d8052057c1e793db035e03bc07a88b30022521401c95ef0036246434b80df2902001c00580312cde049401691ed03fe047c936908724c20df437b402d800e00441e7948502be06bc077948100524f6c07a80392bde00c4b37812500164d2423880912f6a092c130802d28b600ea016c0070d760f3c0af87211b32352c0168d3080630f3c3ef847101220254227828b006100e61e7815f035e03d4014905b1d4500460b88010806705140a1905c8037001c8568ff505462c940c791b4802f48fc812818f21bd00461e7815f035e03d40148ea2801f39a450c400b8016004c06e400b82be002c07e839901120b2c00b400b80b2018445983230016003c0af8059295a018401482cb007e00e40778a2d01d227d4032800480170184005938b001e057c02c94ad0c52005c8d5860b29be0dd4008401780c233fa008d4e1290634c42248c67188a0fb4575400f80c2003c964868b19fd003e191805900c222cc007823d02be0164a56801500c200a415c801b04ba03bc1658089022a0e5c0918011026e051c18d801680370164351815f295a0064104959326aa5054146959b25ee049404d801b2dc900460199233248241d4022801080db53f437a406180b239ac36e974c80b3008c67f81a7059600e2017c02f0d2e10d459e402f805e2c9422280a4805f00bc02c8057167a197459580132e3a2d02017c02f088a14f429c80a4805f00bc4f54059963e112c0524005825a0012028c279019e06e2026c5d313c9) (q (ReplayFast.packedGroup 4 0x8a00ac047078a008a004c01b000a000c008806120b60022009c0250016001401f801b001e087400686bb002a000c015801101de589c3cb81af2d1a0504aeb802100c200a4013812b0026104c022800b047a025c1bb80c91c06366c1ab80ab015a228c02f4021ac4e183c011962707de4d2435d83ff002601240108377075a3a1a00ac025000a00fc0058108801f003c1e7802f009a0052017c00f01ba0f3c9408539004500ae00d802e804b010c002401f900a089a00dc001000900560028007000603c42968038801b00d401b4005820e001400d800d0daa005428b807a800b0034002802b05de00ec50285d5003e009450c401f800a28140d680150032001c00d800d0d761b5401880b30066575cc1d801f0a3900ae00686d50081007e0028007003600b400c800d145a59cc50c804b0812009a00dca2d0cca006c41886f10055006e002800d00364c849eb85f91432014c53a401b800a00545168665001a3aec51e8a030baa0bfc4da831914e6014c50c4015800a006451f8a2d002a017402b4015800a2a7450292a105fe20943b2852b01722a5c0e080292f71003600c800f15410016002800d145a0284b8888310de25504083400d802a0062002c019000a006c006801f00b2013c940851900a206bcb9593fe80b3006c00684d9009b) (ReplayFast.packedGroup 3 0x640038001001201e400580050d5a000a004c03f0009001e003801b002200b448a800d002d00060048005000200440168007122a005c004800d800a000402a4009800a00f40d4802d0a5a06ac003813d001224544f84009835606a4002803d027a00b4003806d0a5a00b400286f5003a33aa003c007003600b410e800f001a0024bd380c6801308740128005007e003c006800b0026002421c82ed0036520400a9627003d0056012800b001e087400680130012006c0288063035d0026002803f00364d2410e86bb000600ac00896270c1e002400a80670092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33885 : (runProg 6 (evenMask 217) (s33885,get4 s33885 0) p33885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  intro h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h116 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33885 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R Z6997 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R (R Z4757 u78 78) u86 86),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u4 Z989 4)⟩,⟨Z2008,(R Z5213 u91 91),Z2008,Z2008⟩,⟨(R u117 Z2835 117),(R (R Z5792 u45 45) u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4098,(R Z7159 u46 46),(R u68 Z170 68)⟩,⟨(R Z1231 u86 86),(R Z4857 u78 78),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z1231 u86 86)⟩,⟨(R u106 Z2181 106),(R (R (R (R Z5319 u45 45) u90 90) u91 91) u109 109),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3011 57),(R Z6022 u116 116),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z387,(R (R (R Z4282 u45 45) u90 90) u109 109),(R Z7364 u95 95),Z387⟩,⟨Z1519,(R Z4954 u91 91),Z1519,Z1519⟩,⟨Z2432,(R Z5429 u91 91),Z2432,Z2432⟩,⟨Z3357,(R (R Z6628 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4606,(R Z7599 u95 95),(R (R Z676 u16 16) u46 46)⟩,⟨(R u4 Z1828 4),(R (R Z5093 u86 86) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,Z5571,Z2672,Z2672⟩,⟨Z3611,(R (R Z6828 u64 64) u128 128),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3874,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R Z4783 u78 78),(R Z7770 u95 95),(R u117 Z1067 117)⟩,⟨Z2027,(R (R Z5250 u45 45) u109 109),Z2027,Z2027⟩,⟨(R (R Z2906 u116 116) u128 128),Z5814,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4146 u86 86),(R Z7223 u46 46),(R u65 Z218 65)⟩,⟨Z1312,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1312,Z1312⟩,⟨Z2220,(R Z5356 u90 90),Z2220,Z2220⟩,⟨Z3076,Z6170,Z3076,Z3076⟩⟩,⟨⟨(R Z462 u42 42),(R Z4312 u90 90),Z7491,(R Z462 u42 42)⟩,⟨(R u96 Z1643 96),Z4998,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5475 u91 91),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3418,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z749,(R (R Z4642 u45 45) u109 109),(R Z7640 u47 47),Z749⟩,⟨(R u117 Z1900 117),(R Z5133 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),(R (R Z5680 u45 45) u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3677,(R (R Z6853 u47 47) u95 95),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3979 u78 78) u86 86),(R Z7091 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,(R (R Z4806 u78 78) u91 91),(R (R (R (R Z7796 u64 64) u95 95) u116 116) u128 128),Z1132⟩,⟨Z2060,Z5279,Z2060,Z2060⟩,⟨(R u121 Z2932 121),(R (R Z5832 u45 45) u109 109),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z301,(R Z4186 u86 86),(R Z7254 u47 47),Z301⟩,⟨Z1403,(R Z4899 u78 78),Z1403,Z1403⟩,⟨Z2240,(R Z5385 u90 90),Z2240,Z2240⟩,⟨(R Z3180 u64 64),Z6382,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4392 u45 45) u109 109),(R Z7522 u95 95),Z546⟩,⟨(R Z1738 u42 42),(R (R Z5035 u45 45) u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5493 u91 91),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3503,Z6737,Z3503,Z3503⟩⟩,⟨⟨Z864,Z4682,(R Z7675 u47 47),Z864⟩,⟨(R Z1949 u46 46),(R Z5163 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2752 117),Z5700,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3758,(R Z6897 u46 46),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4025 u78 78),(R Z7128 u95 95),(R u4 Z153 4)⟩,⟨Z1178,(R Z4838 u78 78),(R (R Z7827 u46 46) u47 47),Z1178⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5299,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2950 57),Z5856,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4229,(R (R (R Z7292 u64 64) u116 116) u128 128),(R u4 Z335 4)⟩,⟨Z1479,(R Z4922 u91 91),Z1479,Z1479⟩,⟨Z2274,(R Z5403 u90 90),Z2274,Z2274⟩,⟨Z3254,Z6494,Z3254,Z3254⟩⟩,⟨⟨(R u68 Z592 68),Z4490,(R Z7574 u46 46),(R u68 Z592 68)⟩,⟨Z1796,(R Z5066 u86 86),Z1796,Z1796⟩,⟨(R Z2610 u116 116),Z5535,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3563,Z6793,Z3563,Z3563⟩⟩,⟨⟨Z950,(R (R Z4735 u78 78) u90 90),(R (R (R Z7704 u64 64) u95 95) u128 128),Z950⟩,⟨Z1970,(R Z5186 u86 86),Z1970,Z1970⟩,⟨(R u117 Z2785 117),(R (R Z5729 u45 45) u109 109),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3793,(R Z6957 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3839,(R (R Z7005 u46 46) u95 95),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R (R Z4763 u78 78) u86 86),(R Z7751 u47 47),(R u68 Z1004 68)⟩,⟨Z2012,(R Z5218 u91 91),Z2012,Z2012⟩,⟨(R u117 Z2845 117),Z5797,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4110,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u57 Z1248 57),(R Z4870 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2185 106),(R (R Z5326 u90 90) u91 91),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3015 57),(R Z6094 u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4291 u90 90),(R Z7380 u47 47),(R u65 Z415 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z4959 u91 91),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2437,(R (R (R Z5446 u45 45) u91 91) u109 109),Z2437,Z2437⟩,⟨Z3375,(R (R Z6652 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z716,(R (R Z4625 u45 45) u109 109),(R (R (R Z7604 u64 64) u95 95) u128 128),Z716⟩,⟨(R u4 Z1836 4),(R (R Z5101 u86 86) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2681,Z5583,Z2681,Z2681⟩,⟨Z3633,(R Z6835 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,Z7043,(R u65 Z30 65)⟩,⟨Z1079,(R (R Z4788 u78 78) u90 90),(R (R Z7778 u46 46) u95 95),Z1079⟩,⟨Z2032,Z5255,Z2032,Z2032⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z5820 u45 45) u109 109),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z236,(R (R (R Z4159 u45 45) u86 86) u109 109),Z7227,Z236⟩,⟨Z1347,(R Z4887 u78 78),Z1347,Z1347⟩,⟨Z2224,(R Z5360 u90 90),Z2224,Z2224⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z6218 u46 46),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z512,(R Z4342 u91 91),Z7506,Z512⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5011,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2481,(R Z5479 u91 91),Z2481,Z2481⟩,⟨Z3425,(R (R (R Z6710 u64 64) u116 116) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R (R Z4646 u45 45) u109 109),(R Z7648 u46 46),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u117 Z1913 117),(R Z5137 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),(R (R Z5684 u45 45) u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3684,(R Z6870 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3988 u78 78) u90 90),Z7099,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1146,(R (R Z4810 u78 78) u91 91),(R Z7805 u47 47),Z1146⟩,⟨Z2068,Z5283,Z2068,Z2068⟩,⟨(R u121 Z2936 121),(R (R Z5836 u45 45) u109 109),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z307,(R Z4190 u90 90),(R (R Z7262 u47 47) u95 95),Z307⟩,⟨(R Z1419 u32 32),(R Z4903 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2248,(R (R (R Z5390 u45 45) u90 90) u109 109),Z2248,Z2248⟩,⟨Z3204,(R (R Z6400 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R Z7533 u95 95),(R u4 Z560 4)⟩,⟨(R u106 Z1752 106),Z5044,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5505 u91 91),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,(R Z6746 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z885,Z4692,(R (R (R Z7684 u46 46) u64 64) u128 128),Z885⟩,⟨Z1954,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1954,Z1954⟩,⟨(R u53 Z2756 53),(R (R Z5717 u45 45) u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3762,Z6904,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4038 u78 78),(R (R Z7136 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1182,(R Z4844 u78 78),(R Z7835 u116 116),Z1182⟩,⟨(R u121 Z2125 121),Z5304,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2973 121),Z5861,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4242,(R (R Z7319 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R Z1497 u95 95),(R (R Z4929 u45 45) u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2280 106),(R Z5407 u90 90),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6550,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z637,Z4520,Z7578,Z637⟩,⟨Z1803,(R Z5072 u86 86),Z1803,Z1803⟩,⟨Z2634,Z5555,Z2634,Z2634⟩,⟨Z3570,Z6800,Z3570,Z3570⟩⟩,⟨⟨(R Z967 u91 91),(R Z4740 u78 78),(R (R Z7722 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1974,(R (R Z5193 u90 90) u91 91),Z1974,Z1974⟩,⟨(R u53 Z2807 53),Z5734,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3799,(R Z6968 u47 47),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7010,(R u1 Z15 1)⟩,⟨(R Z1018 u116 116),(R (R Z4767 u78 78) u86 86),(R (R Z7758 u64 64) u128 128),(R Z1018 u116 116)⟩,⟨Z2018,Z5223,Z2018,Z2018⟩,⟨Z2857,Z5803,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4126 u86 86) u90 90),(R Z7185 u47 47),(R u1 Z186 1)⟩,⟨Z1299,(R Z4874 u78 78),Z1299,Z1299⟩,⟨Z2189,(R Z5333 u90 90),Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z6114,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4297 u90 90),(R Z7386 u116 116),(R u65 Z424 65)⟩,⟨Z1567,Z4968,Z1567,Z1567⟩,⟨Z2447,(R Z5450 u91 91),Z2447,Z2447⟩,⟨Z3384,(R (R Z6669 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z732 80),(R (R Z4630 u45 45) u109 109),(R (R Z7622 u64 64) u128 128),(R u80 Z732 80)⟩,⟨(R u68 Z1851 68),(R Z5108 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,(R (R Z5655 u45 45) u109 109),Z2692,Z2692⟩,⟨Z3642,Z6843,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R Z7059 u95 95),(R u65 Z34 65)⟩,⟨Z1093,(R (R Z4793 u78 78) u90 90),(R (R Z7785 u95 95) u116 116),Z1093⟩,⟨Z2041,(R (R Z5260 u45 45) u109 109),Z2041,Z2041⟩,⟨(R u57 Z2918 57),(R (R Z5824 u45 45) u109 109),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z250,(R Z4165 u86 86),Z7238,Z250⟩,⟨Z1358,(R Z4891 u78 78),Z1358,Z1358⟩,⟨Z2232,(R Z5366 u90 90),Z2232,Z2232⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6266,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z518,(R Z4352 u91 91),(R (R Z7511 u64 64) u128 128),Z518⟩,⟨(R u65 Z1689 65),Z5026,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2487 80),(R (R (R Z5484 u45 45) u91 91) u109 109),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3441,Z6721,Z3441,Z3441⟩⟩,⟨⟨Z811,Z4650,(R Z7654 u95 95),Z811⟩,⟨Z1928,(R Z5143 u86 86),Z1928,Z1928⟩,⟨(R u117 Z2743 117),Z5689,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3719,(R Z6875 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3996 u78 78),(R Z7114 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1156,(R Z4815 u78 78),(R (R Z7811 u64 64) u128 128),Z1156⟩,⟨Z2076,(R (R Z5288 u45 45) u109 109),Z2076,Z2076⟩,⟨(R u121 Z2940 121),Z5842,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z322,(R Z4195 u91 91),(R (R Z7277 u64 64) u128 128),Z322⟩,⟨Z1447,(R Z4907 u86 86),Z1447,Z1447⟩,⟨(R Z2264 u42 42),(R (R (R Z5394 u45 45) u90 90) u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3208 u128 128),(R (R Z6446 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),Z4406,(R (R Z7556 u64 64) u128 128),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1770,Z5055,Z1770,Z1770⟩,⟨Z2581,(R (R Z5524 u45 45) u109 109),Z2581,Z2581⟩,⟨Z3538,(R Z6755 u95 95),Z3538,Z3538⟩⟩,⟨⟨(R Z913 u86 86),Z4706,Z7691,(R Z913 u86 86)⟩,⟨Z1962,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1962,Z1962⟩,⟨(R u53 Z2760 53),Z5721,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3778,Z6919,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4050 u86 86),(R (R Z7142 u47 47) u95 95),(R u68 Z162 68)⟩,⟨Z1205,(R Z4848 u78 78),(R (R Z7840 u47 47) u116 116),Z1205⟩,⟨(R u106 Z2173 106),Z5309,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z5866,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4252,(R Z7339 u46 46),(R u68 Z366 68)⟩,⟨Z1505,Z4936,Z1505,Z1505⟩,⟨Z2285,(R Z5416 u90 90),Z2285,Z2285⟩,⟨Z3331,(R Z6574 u95 95),Z3331,Z3331⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4530,(R Z7584 u46 46),(R (R Z648 u78 78) u109 109)⟩,⟨Z1814,(R (R Z5079 u86 86) u90 90),Z1814,Z1814⟩,⟨(R Z2660 u116 116),(R (R Z5561 u45 45) u109 109),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3586,Z6812,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z973 4),(R Z4748 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1984,(R Z5199 u90 90),Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z5739,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3806,Z6976,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R (R Z7021 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4776 u45 45) u78 78) u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z2023,Z5231,Z2023,Z2023⟩,⟨(R Z2881 u64 64),Z5808,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4133 u86 86),(R Z7212 u47 47),(R u65 Z208 65)⟩,⟨Z1308,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1308,Z1308⟩,⟨(R Z2214 u47 47),(R Z5339 u90 90),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3072,(R Z6134 u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z431 65),(R Z4306 u90 90),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1571,Z4975,Z1571,Z1571⟩,⟨(R Z2451 u109 109),(R (R (R Z5456 u45 45) u91 91) u109 109),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3412,(R Z6678 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u80 Z738 80),(R (R Z4637 u45 45) u109 109),(R (R (R Z7632 u64 64) u116 116) u128 128),(R u80 Z738 80)⟩,⟨(R u68 Z1862 68),(R Z5114 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z5662,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3671,(R (R Z6847 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,Z7085,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R (R Z4801 u78 78) u91 91),(R (R (R Z7792 u46 46) u95 95) u116 116),Z1101⟩,⟨Z2055,Z5264,Z2055,Z2055⟩,⟨(R u57 Z2928 57),(R (R Z5828 u45 45) u109 109),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4173 u86 86),(R Z7245 u47 47),(R Z277 u86 86)⟩,⟨Z1394,(R Z4895 u78 78),Z1394,Z1394⟩,⟨Z2236,(R Z5371 u90 90),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6350,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z541,Z4373,Z7516,Z541⟩,⟨Z1706,(R (R Z5031 u45 45) u109 109),Z1706,Z1706⟩,⟨(R u80 Z2495 80),(R Z5488 u91 91),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3491,(R Z6728 u47 47),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),Z4670,Z7661,(R u65 Z845 65)⟩,⟨(R Z1945 u46 46),(R Z5158 u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2748 117),Z5695,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3726,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4016 u78 78),Z7122,(R u4 Z148 4)⟩,⟨Z1165,(R Z4820 u78 78),(R (R (R Z7817 u64 64) u116 116) u128 128),Z1165⟩,⟨Z2080,Z5292,Z2080,Z2080⟩,⟨(R u121 Z2944 121),Z5849,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z330,Z4206,(R (R Z7286 u64 64) u128 128),Z330⟩,⟨Z1470,(R Z4918 u86 86),Z1470,Z1470⟩,⟨(R u106 Z2269 106),(R Z5398 u90 90),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3233 u64 64),Z6471,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4472,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1788,(R Z5061 u86 86),Z1788,Z1788⟩,⟨Z2605,Z5529,Z2605,Z2605⟩,⟨Z3545,(R Z6770 u95 95),Z3545,Z3545⟩⟩,⟨⟨Z917,Z4722,(R Z7699 u95 95),Z917⟩,⟨Z1966,(R Z5179 u86 86),Z1966,Z1966⟩,⟨(R u117 Z2780 117),(R (R Z5725 u45 45) u109 109),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3784,(R (R Z6931 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4087,(R Z7150 u116 116),(R u68 Z166 68)⟩,⟨(R u96 Z1216 96),(R Z4853 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u96 Z1216 96)⟩,⟨(R u106 Z2177 106),(R (R Z5313 u90 90) u91 91),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3001 57),Z5871,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4265 u90 90),(R Z7353 u95 95),(R u68 Z373 68)⟩,⟨Z1509,(R Z4948 u90 90),Z1509,Z1509⟩,⟨(R u106 Z2386 106),(R Z5424 u91 91),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3351,(R (R Z6589 u47 47) u95 95),Z3351,Z3351⟩⟩,⟨⟨Z658,Z4546,(R Z7593 u46 46),Z658⟩,⟨Z1818,(R (R Z5084 u86 86) u90 90),Z1818,Z1818⟩,⟨Z2667,(R (R Z5565 u45 45) u109 109),Z2667,Z2667⟩,⟨Z3594,(R Z6820 u95 95),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4752 u78 78) u86 86) u90 90),(R Z7736 u95 95),(R u4 Z982 4)⟩,⟨(R Z2002 u47 47),(R Z5205 u90 90),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2821 53),Z5749,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3826,(R (R Z6981 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R Z6998 u47 47),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),(R (R Z4759 u78 78) u86 86),Z7743,(R u4 Z990 4)⟩,⟨Z2009,(R (R (R Z5214 u45 45) u91 91) u109 109),Z2009,Z2009⟩,⟨(R u117 Z2836 117),(R (R Z5793 u45 45) u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4102,(R Z7160 u47 47),(R u68 Z171 68)⟩,⟨Z1235,(R Z4858 u78 78),(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),Z1235⟩,⟨(R u106 Z2182 106),(R (R Z5320 u90 90) u91 91),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3012 57),(R (R Z6026 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4285 u90 90),(R (R Z7366 u46 46) u95 95),(R u1 Z389 1)⟩,⟨Z1520,(R Z4955 u91 91),Z1520,Z1520⟩,⟨Z2433,(R Z5430 u91 91),Z2433,Z2433⟩,⟨Z3359,(R Z6642 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4621 u45 45) u109 109),(R (R Z7601 u46 46) u95 95),(R Z677 u46 46)⟩,⟨(R u4 Z1831 4),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,Z5573,Z2675,Z2675⟩,⟨Z3613,(R Z6830 u95 95),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R (R Z7034 u47 47) u116 116),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4784 u78 78) u90 90) u91 91),(R (R Z7772 u46 46) u95 95),(R u117 Z1069 117)⟩,⟨Z2028,Z5251,Z2028,Z2028⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z5817 u45 45) u109 109),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4155 u86 86),(R Z7224 u47 47),(R u65 Z219 65)⟩,⟨Z1313,(R Z4883 u78 78),Z1313,Z1313⟩,⟨Z2221,(R Z5357 u90 90),Z2221,Z2221⟩,⟨Z3088,Z6178,Z3088,Z3088⟩⟩,⟨⟨(R Z464 u42 42),(R Z4321 u91 91),(R Z7492 u95 95),(R Z464 u42 42)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5003,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z5476 u91 91),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3420,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R Z757 u95 95),(R (R Z4643 u45 45) u109 109),(R Z7641 u116 116),(R Z757 u95 95)⟩,⟨(R u117 Z1903 117),(R Z5134 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),(R (R Z5681 u45 45) u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3680,(R (R (R Z6855 u64 64) u95 95) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3982 u78 78),(R Z7093 u116 116),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R (R Z4807 u78 78) u91 91),(R Z7800 u47 47),Z1134⟩,⟨Z2062,Z5280,Z2062,Z2062⟩,⟨(R u121 Z2933 121),(R (R Z5833 u45 45) u109 109),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z302,(R Z4187 u86 86),(R (R Z7256 u64 64) u128 128),Z302⟩,⟨Z1404,(R Z4900 u78 78),Z1404,Z1404⟩,⟨Z2241,(R Z5386 u90 90),Z2241,Z2241⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6390 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4393,Z7525,(R u4 Z548 4)⟩,⟨(R u106 Z1740 106),Z5041,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5495 u91 91),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3527,(R Z6739 u95 95),Z3527,Z3527⟩⟩,⟨⟨Z875,Z4683,(R Z7676 u116 116),Z875⟩,⟨(R Z1950 u46 46),(R Z5164 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2753,Z5701,Z2753,Z2753⟩,⟨Z3759,(R Z6898 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4026 u78 78),Z7131,(R u4 Z154 4)⟩,⟨(R Z1179 u95 95),(R (R (R Z4841 u45 45) u78 78) u109 109),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z1179 u95 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5300,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2951 57),Z5858,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4230,Z7307,(R u4 Z340 4)⟩,⟨Z1481,Z4923,Z1481,Z1481⟩,⟨Z2276,(R Z5404 u90 90),Z2276,Z2276⟩,⟨(R Z3258 u128 128),(R Z6498 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z599,Z4494,(R Z7575 u47 47),Z599⟩,⟨Z1797,(R Z5068 u86 86),Z1797,Z1797⟩,⟨Z2611,Z5538,Z2611,Z2611⟩,⟨Z3564,Z6795,Z3564,Z3564⟩⟩,⟨⟨Z956,(R (R Z4736 u78 78) u91 91),(R Z7715 u47 47),Z956⟩,⟨Z1971,(R Z5188 u86 86),Z1971,Z1971⟩,⟨(R u117 Z2787 117),(R (R Z5730 u45 45) u109 109),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3794,(R (R Z6958 u64 64) u128 128),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R (R Z7006 u47 47) u95 95),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R (R Z4764 u78 78) u86 86),(R (R Z7753 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z2013,(R Z5219 u91 91),Z2013,Z2013⟩,⟨(R u117 Z2846 117),Z5798,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z175,Z4118,(R (R Z7170 u47 47) u116 116),Z175⟩,⟨(R u121 Z1279 121),(R Z4871 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2186 106),(R Z5328 u90 90),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3026 121),(R (R Z6098 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4292 u90 90),(R (R Z7382 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1564,(R Z4963 u91 91),Z1564,Z1564⟩,⟨Z2444,(R Z5447 u91 91),Z2444,Z2444⟩,⟨Z3376,(R Z6661 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z717,(R (R Z4626 u45 45) u109 109),(R Z7615 u47 47),Z717⟩,⟨(R u4 Z1837 4),(R Z5103 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,Z5585,Z2683,Z2683⟩,⟨Z3635,(R (R Z6838 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7044 u95 95),(R u65 Z31 65)⟩,⟨Z1087,(R (R Z4790 u78 78) u90 90),(R (R Z7779 u47 47) u95 95),Z1087⟩,⟨Z2033,Z5256,Z2033,Z2033⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z5821 u45 45) u109 109),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨Z243,(R (R (R Z4160 u45 45) u86 86) u109 109),Z7228,Z243⟩,⟨Z1349,(R Z4888 u78 78),Z1349,Z1349⟩,⟨Z2225,(R Z5362 u90 90),Z2225,Z2225⟩,⟨(R Z3101 u128 128),(R Z6222 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z514,(R Z4344 u91 91),(R Z7508 u46 46),Z514⟩,⟨Z1659,(R (R Z5021 u45 45) u109 109),Z1659,Z1659⟩,⟨Z2482,(R (R (R Z5481 u45 45) u91 91) u109 109),Z2482,Z2482⟩,⟨Z3427,(R (R (R Z6712 u64 64) u116 116) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R (R Z4647 u45 45) u109 109),(R Z7649 u47 47),(R u96 (R u80 Z803 80) 96)⟩,⟨(R Z1919 u109 109),(R Z5139 u86 86),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2740 117),(R (R Z5685 u45 45) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3686,(R Z6871 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3989 u78 78) u91 91),(R (R Z7106 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,(R (R Z4811 u78 78) u91 91),(R Z7806 u116 116),Z1151⟩,⟨Z2070,(R (R Z5285 u45 45) u109 109),Z2070,Z2070⟩,⟨(R u121 Z2937 121),(R (R Z5837 u45 45) u109 109),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z310,(R Z4192 u90 90),(R (R (R Z7264 u64 64) u95 95) u128 128),Z310⟩,⟨(R u96 Z1438 96),(R Z4904 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2249,(R (R (R Z5391 u45 45) u90 90) u109 109),Z2249,Z2249⟩,⟨(R Z3205 u128 128),Z6425,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4402,(R (R Z7536 u47 47) u95 95),(R u4 Z561 4)⟩,⟨(R u106 Z1755 106),Z5048,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2560,(R Z5507 u91 91),Z2560,Z2560⟩,⟨Z3533,(R (R Z6747 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z889,Z4694,(R (R (R Z7686 u47 47) u64 64) u128 128),Z889⟩,⟨Z1957,(R (R (R Z5168 u45 45) u86 86) u109 109),Z1957,Z1957⟩,⟨(R u53 Z2757 53),Z5718,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3763,Z6910,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4042 u78 78),(R Z7139 u95 95),(R u68 Z159 68)⟩,⟨Z1185,(R Z4845 u78 78),(R (R Z7836 u64 64) u128 128),Z1185⟩,⟨(R u106 Z2163 106),Z5305,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2974 121),Z5862,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4246,(R Z7323 u95 95),(R u4 Z353 4)⟩,⟨Z1498,Z4933,Z1498,Z1498⟩,⟨(R u106 Z2281 106),(R Z5411 u90 90),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3263 u95 95),(R (R Z6566 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z639,(R (R Z4521 u45 45) u109 109),(R Z7579 u95 95),Z639⟩,⟨Z1805,(R (R (R Z5073 u86 86) u90 90) u91 91),Z1805,Z1805⟩,⟨Z2635,Z5556,Z2635,Z2635⟩,⟨Z3575,(R (R Z6805 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4743 u45 45) u78 78) u109 109),(R (R Z7726 u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1975,(R Z5194 u90 90),Z1975,Z1975⟩,⟨(R u53 Z2808 53),Z5736,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3801,(R Z6969 u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7013 u47 47),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z4769 u78 78) u91 91),(R (R Z7762 u64 64) u128 128),Z1023⟩,⟨Z2020,(R (R Z5227 u45 45) u109 109),Z2020,Z2020⟩,⟨Z2859,Z5804,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4128 u86 86) u90 90),(R (R Z7187 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1300,(R Z4875 u78 78),Z1300,Z1300⟩,⟨Z2191,(R Z5334 u90 90),Z2191,Z2191⟩,⟨(R u121 Z3037 121),Z6118,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4298 u90 90),(R (R Z7387 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1568,Z4970,Z1568,Z1568⟩,⟨(R Z2448 u109 109),(R Z5451 u91 91),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3385,(R (R Z6670 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z733 80),(R (R Z4633 u45 45) u109 109),(R (R Z7627 u46 46) u47 47),(R u80 Z733 80)⟩,⟨(R u68 Z1853 68),(R Z5109 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z5657,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3644,(R Z6844 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,(R Z7066 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1097,(R (R Z4795 u78 78) u90 90),(R (R (R Z7786 u64 64) u95 95) u128 128),Z1097⟩,⟨Z2044,Z5261,Z2044,Z2044⟩,⟨(R u57 Z2920 57),(R (R Z5825 u45 45) u109 109),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z251,(R Z4166 u86 86),(R Z7239 u95 95),Z251⟩,⟨Z1363,(R Z4892 u78 78),Z1363,Z1363⟩,⟨Z2233,(R Z5368 u90 90),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6270,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z523,(R Z4354 u91 91),Z7512,Z523⟩,⟨(R u65 Z1692 65),Z5027,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2489 80),(R (R (R Z5485 u45 45) u91 91) u109 109),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3446,(R Z6722 u95 95),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),Z4656,(R (R Z7656 u46 46) u95 95),(R u1 Z814 1)⟩,⟨Z1931,(R Z5144 u86 86),Z1931,Z1931⟩,⟨(R u117 Z2744 117),Z5692,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3721,(R (R Z6877 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4001 u78 78),(R Z7115 u47 47),(R u4 Z145 4)⟩,⟨Z1158,(R Z4817 u78 78),(R (R Z7812 u46 46) u47 47),Z1158⟩,⟨Z2077,(R (R Z5289 u45 45) u109 109),Z2077,Z2077⟩,⟨(R u121 Z2941 121),Z5843,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z327,(R Z4196 u91 91),(R Z7280 u47 47),Z327⟩,⟨Z1450,(R Z4912 u86 86),Z1450,Z1450⟩,⟨(R Z2266 u42 42),(R (R (R Z5395 u45 45) u90 90) u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3209,(R (R Z6448 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z580 68),Z4414,(R (R Z7561 u46 46) u47 47),(R u68 Z580 68)⟩,⟨Z1771,(R (R Z5057 u86 86) u90 90),Z1771,Z1771⟩,⟨Z2582,Z5525,Z2582,Z2582⟩,⟨Z3539,(R Z6761 u47 47),Z3539,Z3539⟩⟩,⟨⟨(R Z914 u90 90),Z4708,(R Z7693 u46 46),(R Z914 u90 90)⟩,⟨Z1963,(R Z5174 u86 86),Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z5722,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3780,(R Z6923 u95 95),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4056,(R (R Z7143 u95 95) u116 116),(R u68 Z163 68)⟩,⟨(R Z1207 u32 32),(R Z4850 u78 78),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z1207 u32 32)⟩,⟨(R u106 Z2174 106),Z5310,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z5867,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4253 u90 90) u91 91),(R (R Z7342 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1506,(R (R Z4937 u90 90) u91 91),Z1506,Z1506⟩,⟨Z2287,(R Z5417 u90 90),Z2287,Z2287⟩,⟨Z3337,(R Z6577 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4534,(R Z7586 u116 116),(R (R Z649 u78 78) u109 109)⟩,⟨Z1815,(R (R (R (R Z5080 u45 45) u86 86) u90 90) u109 109),Z1815,Z1815⟩,⟨(R Z2661 u116 116),(R (R Z5562 u45 45) u109 109),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3589,(R Z6814 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z976 4),(R Z4749 u78 78),(R (R Z7730 u47 47) u116 116),(R u4 Z976 4)⟩,⟨(R Z1998 u47 47),(R (R (R Z5200 u45 45) u90 90) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2818 53),Z5740,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3808,(R Z6978 u46 46),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R (R Z7026 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R Z4777 u78 78),(R (R Z7766 u47 47) u116 116),(R u117 Z1062 117)⟩,⟨Z2024,Z5232,Z2024,Z2024⟩,⟨(R Z2883 u64 64),Z5809,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4134 u86 86),(R (R Z7214 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1309,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1309,Z1309⟩,⟨(R Z2215 u47 47),(R Z5352 u90 90),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3073 u64 64),(R Z6158 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z436,(R Z4308 u90 90),(R (R (R Z7396 u47 47) u64 64) u128 128),Z436⟩,⟨Z1572,Z4977,Z1572,Z1572⟩,⟨Z2452,(R Z5457 u91 91),Z2452,Z2452⟩,⟨Z3413,(R Z6682 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z740 80),(R (R Z4638 u45 45) u109 109),Z7633,(R u80 Z740 80)⟩,⟨(R Z1865 u116 116),(R Z5129 u86 86),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2728 53),(R (R Z5672 u45 45) u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3672,(R Z6850 u95 95),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3910 u90 90),(R Z7086 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1102,(R (R Z4802 u78 78) u91 91),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z1102⟩,⟨Z2056,Z5267,Z2056,Z2056⟩,⟨(R u57 Z2929 57),(R (R Z5829 u45 45) u109 109),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4174 u86 86),(R (R Z7247 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1396,(R Z4896 u78 78),Z1396,Z1396⟩,⟨Z2237,(R Z5372 u90 90),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6358,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4374,(R Z7518 u46 46),(R Z543 u91 91)⟩,⟨Z1712,(R (R Z5032 u45 45) u109 109),Z1712,Z1712⟩,⟨(R u80 Z2498 80),(R Z5489 u91 91),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3493,(R (R Z6730 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z849 65),Z4672,(R (R Z7666 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R Z1946 u46 46),(R Z5160 u86 86),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2749 117),Z5696,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3729,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z4017 u45 45) u78 78) u109 109),(R Z7124 u46 46),(R u4 Z149 4)⟩,⟨Z1174,(R Z4822 u78 78),(R Z7821 u116 116),Z1174⟩,⟨Z2081,Z5294,Z2081,Z2081⟩,⟨(R u121 Z2945 121),Z5852,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z332,(R (R Z4222 u45 45) u109 109),(R (R Z7287 u46 46) u47 47),Z332⟩,⟨Z1471,(R Z4919 u86 86),Z1471,Z1471⟩,⟨(R u106 Z2270 106),(R Z5399 u90 90),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6474,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4481 u45 45) u109 109),(R (R (R Z7566 u64 64) u116 116) u128 128),(R u68 Z587 68)⟩,⟨Z1789,(R Z5062 u86 86),Z1789,Z1789⟩,⟨(R Z2607 u116 116),Z5531,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3546,(R Z6775 u46 46),Z3546,Z3546⟩⟩,⟨⟨Z935,Z4730,(R (R Z7701 u46 46) u95 95),Z935⟩,⟨Z1967,(R Z5183 u86 86),Z1967,Z1967⟩,⟨(R u117 Z2781 117),(R (R Z5726 u45 45) u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3786,Z6949,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4090 u45 45) u109 109),(R (R Z7151 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u96 Z1217 96),(R Z4854 u78 78),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u96 Z1217 96)⟩,⟨(R u106 Z2178 106),(R (R Z5315 u90 90) u91 91),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3002 57),Z6002,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4266 u90 90),(R Z7358 u46 46),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1510,(R Z4950 u90 90),Z1510,Z1510⟩,⟨Z2388,(R Z5425 u91 91),Z2388,Z2388⟩,⟨Z3352,(R (R Z6590 u47 47) u95 95),Z3352,Z3352⟩⟩,⟨⟨Z660,(R (R Z4589 u45 45) u109 109),(R Z7595 u116 116),Z660⟩,⟨(R u4 Z1822 4),(R (R Z5087 u86 86) u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2668,Z5566,Z2668,Z2668⟩,⟨Z3595,Z6823,Z3595,Z3595⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z7737 u46 46) u95 95),(R u4 Z984 4)⟩,⟨(R Z2003 u47 47),(R Z5207 u90 90),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2822 53),(R (R Z5789 u45 45) u109 109),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3827,(R Z6989 u47 47),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z6999 u116 116),(R u1 Z7 1)⟩,⟨(R u68 Z999 68),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R Z7745 u47 47),(R u68 Z999 68)⟩,⟨Z2010,(R Z5215 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2843 117),(R (R Z5794 u45 45) u109 109),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4105,(R (R Z7162 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z4868 u45 45) u78 78) u109 109),(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),(R u57 Z1239 57)⟩,⟨(R u106 Z2183 106),(R (R Z5323 u90 90) u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3013 57),Z6077,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4289 u90 90),(R (R Z7367 u47 47) u95 95),(R u1 Z392 1)⟩,⟨(R Z1522 u32 32),(R Z4957 u91 91),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2434,(R Z5443 u91 91),Z2434,Z2434⟩,⟨Z3372,(R Z6646 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4622 u45 45) u109 109),(R (R Z7602 u47 47) u95 95),(R (R Z678 u16 16) u46 46)⟩,⟨(R u4 Z1833 4),(R (R Z5095 u86 86) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,Z5576,Z2677,Z2677⟩,⟨Z3620,Z6831,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R (R Z4785 u78 78) u90 90),(R (R Z7773 u47 47) u95 95),(R Z1070 u86 86)⟩,⟨Z2029,Z5252,Z2029,Z2029⟩,⟨(R Z2908 u116 116),(R (R Z5818 u45 45) u109 109),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z225,(R (R (R Z4157 u45 45) u86 86) u109 109),(R Z7225 u116 116),Z225⟩,⟨Z1343,(R Z4884 u78 78),Z1343,Z1343⟩,⟨Z2222,(R Z5358 u90 90),Z2222,Z2222⟩,⟨Z3094,Z6182,Z3094,Z3094⟩⟩,⟨⟨(R Z466 u42 42),(R Z4326 u91 91),(R (R Z7500 u64 64) u128 128),(R Z466 u42 42)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R (R Z5004 u45 45) u109 109),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z5477 u91 91),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3422,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R (R Z4644 u45 45) u109 109),(R (R Z7642 u64 64) u128 128),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u117 Z1907 117),(R Z5135 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),(R (R Z5682 u45 45) u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3682,Z6864,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3984 u78 78),(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R Z4808 u78 78) u91 91),(R (R Z7802 u64 64) u128 128),Z1135⟩,⟨Z2064,Z5281,Z2064,Z2064⟩,⟨(R u121 Z2934 121),(R (R Z5834 u45 45) u109 109),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z303,(R Z4188 u86 86),(R Z7259 u95 95),Z303⟩,⟨Z1409,(R Z4901 u78 78),Z1409,Z1409⟩,⟨Z2242,(R Z5387 u90 90),Z2242,Z2242⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6394 u116 116),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4394,(R Z7528 u47 47),(R u4 Z554 4)⟩,⟨(R u106 Z1743 106),Z5042,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5498 u91 91),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3528,Z6740,Z3528,Z3528⟩⟩,⟨⟨Z877,Z4686,(R (R Z7677 u64 64) u128 128),Z877⟩,⟨Z1951,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1951,Z1951⟩,⟨(R u53 Z2754 53),Z5703,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3760,(R Z6899 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4032 u78 78),(R Z7133 u46 46),(R u4 Z156 4)⟩,⟨(R Z1180 u95 95),(R Z4842 u78 78),(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z1180 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5302,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2953 57),Z5859,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4234,Z7310,(R u4 Z341 4)⟩,⟨(R Z1495 u95 95),Z4925,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2278,(R Z5405 u90 90),Z2278,Z2278⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6526 u116 116),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z602,Z4498,(R Z7576 u116 116),Z602⟩,⟨Z1799,(R Z5069 u86 86),Z1799,Z1799⟩,⟨Z2613,(R (R Z5551 u45 45) u109 109),Z2613,Z2613⟩,⟨Z3566,Z6796,Z3566,Z3566⟩⟩,⟨⟨(R Z964 u91 91),(R Z4737 u78 78),(R Z7720 u47 47),(R Z964 u91 91)⟩,⟨Z1972,(R Z5189 u86 86),Z1972,Z1972⟩,⟨(R Z2805 u86 86),(R (R Z5731 u45 45) u109 109),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3795,Z6965,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,(R (R Z7007 u95 95) u116 116),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R (R Z4765 u78 78) u86 86),(R Z7755 u46 46),(R u68 Z1010 68)⟩,⟨Z2014,(R Z5220 u91 91),Z2014,Z2014⟩,⟨(R u117 Z2847 117),Z5801,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4122 u86 86),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z4872 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2187 106),(R Z5331 u90 90),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3027 121),(R (R Z6100 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4294 u90 90),(R Z7384 u46 46),(R u65 Z421 65)⟩,⟨Z1565,(R Z4964 u91 91),Z1565,Z1565⟩,⟨Z2445,(R Z5448 u91 91),Z2445,Z2445⟩,⟨Z3378,(R Z6662 u47 47),Z3378,Z3378⟩⟩,⟨⟨Z719,(R (R Z4628 u45 45) u109 109),(R (R Z7617 u64 64) u128 128),Z719⟩,⟨(R u4 Z1838 4),(R Z5104 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2690,Z5586,Z2690,Z2690⟩,⟨Z3637,(R Z6839 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R (R Z7052 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1088,(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),(R (R (R Z7781 u64 64) u95 95) u128 128),Z1088⟩,⟨Z2038,Z5257,Z2038,Z2038⟩,⟨(R u57 Z2914 57),(R (R Z5822 u45 45) u109 109),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z248,(R Z4161 u86 86),(R Z7235 u47 47),Z248⟩,⟨Z1351,(R Z4889 u78 78),Z1351,Z1351⟩,⟨Z2226,(R Z5364 u90 90),Z2226,Z2226⟩,⟨(R (R Z3103 u116 116) u128 128),(R Z6226 u116 116),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z515,(R Z4346 u91 91),(R Z7509 u47 47),Z515⟩,⟨(R u1 Z1663 1),Z5024,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2484 80),(R (R (R Z5482 u45 45) u91 91) u109 109),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3428,Z6717,Z3428,Z3428⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z4648 u45 45) u109 109),(R Z7650 u116 116),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1924,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1924,Z1924⟩,⟨(R u117 Z2741 117),(R (R Z5686 u45 45) u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3691,(R Z6872 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3992 u78 78) u91 91),(R Z7109 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R (R Z4812 u78 78) u91 91),(R (R Z7807 u64 64) u128 128),Z1153⟩,⟨Z2072,(R (R Z5286 u45 45) u109 109),Z2072,Z2072⟩,⟨(R u121 Z2938 121),Z5838,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z315,(R Z4193 u91 91),(R (R Z7271 u64 64) u128 128),Z315⟩,⟨(R u96 Z1439 96),(R (R Z4905 u86 86) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2259,(R (R (R Z5392 u45 45) u90 90) u109 109),Z2259,Z2259⟩,⟨(R Z3206 u128 128),(R Z6438 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4404,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u4 Z566 4)⟩,⟨Z1761,Z5052,Z1761,Z1761⟩,⟨Z2574,(R Z5508 u91 91),Z2574,Z2574⟩,⟨Z3534,Z6750,Z3534,Z3534⟩⟩,⟨⟨Z890,Z4698,(R (R (R Z7687 u64 64) u116 116) u128 128),Z890⟩,⟨Z1959,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1959,Z1959⟩,⟨(R u53 Z2758 53),Z5719,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3775,(R Z6914 u47 47),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4046 u78 78),(R Z7140 u95 95),(R u68 Z160 68)⟩,⟨Z1186,(R Z4846 u78 78),(R (R Z7837 u46 46) u47 47),Z1186⟩,⟨(R u106 Z2164 106),Z5306,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z5864,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4250,(R (R Z7331 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R Z1499 u95 95),Z4934,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2282 106),(R Z5413 u90 90),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3319,(R (R Z6567 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4522 u45 45) u109 109),Z7580,(R Z646 u78 78)⟩,⟨Z1808,(R (R Z5076 u86 86) u90 90),Z1808,Z1808⟩,⟨Z2639,(R (R Z5559 u45 45) u109 109),Z2639,Z2639⟩,⟨Z3577,Z6808,Z3577,Z3577⟩⟩,⟨⟨(R Z969 u91 91),(R Z4744 u78 78),(R (R Z7727 u46 46) u47 47),(R Z969 u91 91)⟩,⟨Z1976,(R Z5196 u90 90),Z1976,Z1976⟩,⟨(R u53 Z2809 53),Z5737,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3803,(R (R Z6970 u64 64) u128 128),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R (R Z7015 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z4772 u78 78),(R (R Z7763 u46 46) u47 47),(R u53 Z1027 53)⟩,⟨Z2021,Z5228,Z2021,Z2021⟩,⟨Z2878,Z5806,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4129 u86 86) u91 91),Z7202,(R u65 Z206 65)⟩,⟨Z1302,(R (R (R Z4876 u45 45) u78 78) u109 109),Z1302,Z1302⟩,⟨Z2193,(R Z5336 u90 90),Z2193,Z2193⟩,⟨(R u121 Z3039 121),Z6126,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4302 u90 90),(R (R Z7391 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1569,(R (R Z4971 u45 45) u109 109),Z1569,Z1569⟩,⟨(R Z2449 u109 109),(R Z5453 u91 91),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3386,(R (R Z6671 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z735 80),(R (R Z4634 u45 45) u109 109),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u80 Z735 80)⟩,⟨(R u68 Z1857 68),(R Z5111 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z5659,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3647,(R Z6845 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R (R Z7067 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R (R Z4798 u78 78) u90 90),(R (R (R Z7790 u64 64) u95 95) u128 128),Z1098⟩,⟨Z2047,Z5262,Z2047,Z2047⟩,⟨(R u57 Z2922 57),(R (R Z5826 u45 45) u109 109),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z254,(R Z4170 u86 86),Z7242,Z254⟩,⟨Z1365,(R Z4893 u78 78),Z1365,Z1365⟩,⟨Z2234,(R Z5369 u90 90),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6274,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z532,(R Z4360 u91 91),(R Z7513 u95 95),Z532⟩,⟨(R u65 Z1698 65),(R (R Z5029 u45 45) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2491,Z2491⟩,⟨Z3452,Z6725,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),Z4666,(R (R Z7657 u47 47) u95 95),(R u65 Z840 65)⟩,⟨Z1937,(R Z5146 u86 86),Z1937,Z1937⟩,⟨(R u117 Z2745 117),Z5693,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3722,(R (R Z6878 u46 46) u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4003 u78 78),(R (R Z7117 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1161,(R (R (R Z4818 u45 45) u78 78) u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),Z1161⟩,⟨Z2078,(R (R Z5290 u45 45) u109 109),Z2078,Z2078⟩,⟨(R u121 Z2942 121),Z5846,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z328,Z4197,(R Z7281 u116 116),Z328⟩,⟨Z1455,(R (R (R Z4913 u45 45) u86 86) u109 109),Z1455,Z1455⟩,⟨Z2267,(R (R (R Z5396 u45 45) u90 90) u109 109),Z2267,Z2267⟩,⟨Z3211,(R Z6458 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z581 68),Z4417,(R (R Z7562 u46 46) u116 116),(R u68 Z581 68)⟩,⟨Z1782,(R (R Z5058 u86 86) u91 91),Z1782,Z1782⟩,⟨Z2583,Z5526,Z2583,Z2583⟩,⟨Z3540,(R (R Z6763 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4714,(R Z7694 u47 47),(R (R Z915 u86 86) u90 90)⟩,⟨Z1964,(R Z5176 u86 86),Z1964,Z1964⟩,⟨(R u53 Z2762 53),Z5723,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3782,(R Z6928 u46 46),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4078,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u68 Z164 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z4851 u45 45) u78 78) u109 109),(R (R (R Z7842 u64 64) u116 116) u128 128),(R Z1208 u32 32)⟩,⟨(R u106 Z2175 106),Z5311,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2999,Z5868,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R Z4254 u90 90) u91 91),(R Z7349 u46 46),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1507,(R Z4938 u90 90),Z1507,Z1507⟩,⟨Z2293,(R Z5419 u91 91),Z2293,Z2293⟩,⟨Z3339,(R Z6582 u95 95),Z3339,Z3339⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4538,(R (R Z7587 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1816,(R (R Z5081 u86 86) u90 90),Z1816,Z1816⟩,⟨(R Z2663 u116 116),(R (R Z5563 u45 45) u109 109),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3591,(R (R Z6817 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z978 4),(R Z4750 u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z978 4)⟩,⟨Z2000,(R Z5201 u90 90),Z2000,Z2000⟩,⟨(R u53 Z2819 53),Z5744,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3809,(R Z6979 u47 47),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R (R Z7030 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R Z4778 u78 78),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u117 Z1064 117)⟩,⟨Z2025,Z5234,Z2025,Z2025⟩,⟨Z2895,Z5810,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z213 65),(R Z4141 u86 86),Z7217,(R u65 Z213 65)⟩,⟨Z1310,(R (R (R Z4880 u45 45) u78 78) u109 109),Z1310,Z1310⟩,⟨Z2216,(R Z5354 u90 90),Z2216,Z2216⟩,⟨(R Z3074 u64 64),(R Z6162 u116 116),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z440,(R Z4309 u90 90),(R (R (R Z7397 u64 64) u116 116) u128 128),Z440⟩,⟨Z1573,Z4978,Z1573,Z1573⟩,⟨(R Z2453 u109 109),(R (R (R Z5473 u45 45) u91 91) u109 109),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3415,(R (R Z6690 u46 46) u47 47),Z3415,Z3415⟩⟩,⟨⟨Z744,(R (R Z4639 u45 45) u109 109),Z7635,Z744⟩,⟨Z1871,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z5676,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3674,(R Z6851 u95 95),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3977 u78 78) u86 86),Z7087,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R (R Z4804 u78 78) u91 91),(R (R (R Z7794 u47 47) u95 95) u116 116),Z1129⟩,⟨Z2058,(R (R Z5277 u45 45) u109 109),Z2058,Z2058⟩,⟨(R u121 Z2930 121),(R (R Z5830 u45 45) u109 109),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4178 u86 86),(R Z7248 u95 95),(R (R Z280 u78 78) u86 86)⟩,⟨Z1397,(R Z4897 u78 78),Z1397,Z1397⟩,⟨Z2238,(R (R (R Z5382 u45 45) u90 90) u109 109),Z2238,Z2238⟩,⟨Z3158,Z6362,Z3158,Z3158⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4389 u45 45) u109 109),(R Z7520 u116 116),(R Z544 u91 91)⟩,⟨(R Z1734 u42 42),(R (R Z5033 u45 45) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2501 u128 128),(R Z5490 u91 91),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3495,Z6734,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z851 65),Z4674,(R Z7670 u47 47),(R u65 Z851 65)⟩,⟨Z1947,(R Z5161 u86 86),Z1947,Z1947⟩,⟨(R u117 Z2750 117),Z5697,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3732,(R (R (R Z6883 u64 64) u116 116) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z4018 u45 45) u78 78) u109 109),(R Z7125 u47 47),(R u4 Z150 4)⟩,⟨(R Z1176 u95 95),(R Z4823 u78 78),(R (R Z7822 u64 64) u128 128),(R Z1176 u95 95)⟩,⟨Z2082,Z5297,Z2082,Z2082⟩,⟨(R u57 Z2947 57),Z5854,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z333,(R (R Z4224 u45 45) u109 109),(R (R (R Z7289 u46 46) u64 64) u128 128),Z333⟩,⟨Z1472,(R Z4920 u86 86),Z1472,Z1472⟩,⟨(R u106 Z2271 106),(R Z5401 u90 90),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6482 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R Z4482 u45 45) u109 109),Z7568,(R u80 (R u68 Z589 68) 80)⟩,⟨Z1790,(R Z5064 u86 86),Z1790,Z1790⟩,⟨(R Z2608 u116 116),Z5533,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3547,(R Z6777 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z938,Z4732,(R (R Z7702 u47 47) u95 95),Z938⟩,⟨Z1968,(R Z5184 u86 86),Z1968,Z1968⟩,⟨(R u117 Z2782 117),(R (R Z5727 u45 45) u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3787,Z6953,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4092 u45 45) u109 109),(R Z7155 u47 47),(R u68 Z168 68)⟩,⟨(R u96 Z1226 96),(R Z4855 u78 78),(R (R (R Z7848 u64 64) u116 116) u128 128),(R u96 Z1226 96)⟩,⟨(R u106 Z2179 106),(R (R Z5316 u90 90) u91 91),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3003 57),Z6010,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R Z4270 u90 90),(R Z7360 u116 116),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1517,(R Z4951 u90 90),Z1517,Z1517⟩,⟨(R u106 Z2391 106),(R Z5427 u91 91),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3353,(R (R (R Z6598 u64 64) u95 95) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z669,(R (R Z4590 u45 45) u109 109),(R (R Z7596 u64 64) u128 128),Z669⟩,⟨(R u4 Z1825 4),(R (R Z5088 u86 86) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2670,Z5568,Z2670,Z2670⟩,⟨Z3596,(R Z6825 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4754 u78 78) u86 86),(R (R Z7738 u47 47) u95 95),(R u4 Z986 4)⟩,⟨Z2005,(R Z5208 u91 91),Z2005,Z2005⟩,⟨(R u117 Z2833 117),(R (R Z5790 u45 45) u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3828,(R Z6990 u116 116),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R (R Z7000 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R (R Z4761 u78 78) u86 86),(R (R Z7747 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z2011,(R Z5216 u91 91),Z2011,Z2011⟩,⟨(R u117 Z2844 117),(R (R Z5795 u45 45) u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4106,(R (R Z7167 u46 46) u47 47),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R Z4869 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2184 106),(R (R Z5325 u90 90) u91 91),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3014 57),(R Z6086 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4290 u90 90),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u1 Z398 1)⟩,⟨(R u96 Z1530 96),(R (R (R Z4958 u45 45) u91 91) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2435,(R Z5445 u91 91),Z2435,Z2435⟩,⟨Z3373,(R (R Z6650 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z705,(R (R Z4624 u45 45) u109 109),(R (R Z7603 u95 95) u116 116),Z705⟩,⟨(R u4 Z1834 4),(R (R Z5100 u86 86) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,Z5582,Z2678,Z2678⟩,⟨Z3632,Z6833,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R (R (R Z7036 u64 64) u116 116) u128 128),(R u65 Z29 65)⟩,⟨Z1078,(R (R Z4787 u78 78) u90 90),(R (R (R Z7775 u64 64) u95 95) u128 128),Z1078⟩,⟨Z2030,Z5254,Z2030,Z2030⟩,⟨(R Z2909 u128 128),(R (R Z5819 u45 45) u109 109),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z228,(R (R (R Z4158 u45 45) u86 86) u109 109),(R (R Z7226 u64 64) u128 128),Z228⟩,⟨Z1346,(R Z4885 u78 78),Z1346,Z1346⟩,⟨Z2223,(R Z5359 u90 90),Z2223,Z2223⟩,⟨(R (R Z3099 u116 116) u128 128),Z6190,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4338 u45 45) u91 91) u109 109),Z7501,(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5009,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5478 u91 91),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3424,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R (R Z4645 u45 45) u109 109),(R Z7643 u95 95),(R u96 (R u80 Z792 80) 96)⟩,⟨(R u117 Z1909 117),(R Z5136 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),(R (R Z5683 u45 45) u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3683,(R (R Z6868 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3986 u78 78) u90 90),(R Z7098 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R (R Z4809 u78 78) u91 91),Z7803,Z1137⟩,⟨Z2066,Z5282,Z2066,Z2066⟩,⟨(R u121 Z2935 121),(R (R Z5835 u45 45) u109 109),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z304,(R Z4189 u90 90),(R (R Z7261 u46 46) u95 95),Z304⟩,⟨(R Z1415 u32 32),(R Z4902 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2247,(R Z5388 u90 90),Z2247,Z2247⟩,⟨(R Z3183 u46 46),(R (R Z6398 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z555 4),Z4397,(R (R Z7530 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u106 Z1749 106),Z5043,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5502 u91 91),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,Z6742,Z3530,Z3530⟩⟩,⟨⟨Z882,Z4690,(R (R Z7681 u64 64) u128 128),Z882⟩,⟨Z1952,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1952,Z1952⟩,⟨(R u53 Z2755 53),Z5704,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3761,(R (R Z6900 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4034 u78 78),(R Z7135 u116 116),(R u4 Z157 4)⟩,⟨(R Z1181 u95 95),(R Z4843 u78 78),(R (R (R Z7832 u64 64) u116 116) u128 128),(R Z1181 u95 95)⟩,⟨(R u121 Z2123 121),Z5303,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),Z5860,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4238,(R Z7316 u46 46),(R u4 Z346 4)⟩,⟨(R Z1496 u95 95),Z4928,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2279 106),(R Z5406 u90 90),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z6530 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z620,Z4510,(R (R Z7577 u64 64) u128 128),Z620⟩,⟨Z1802,(R Z5071 u86 86),Z1802,Z1802⟩,⟨Z2623,Z5552,Z2623,Z2623⟩,⟨Z3568,Z6798,Z3568,Z3568⟩⟩,⟨⟨Z966,(R Z4739 u78 78),(R Z7721 u116 116),Z966⟩,⟨Z1973,(R Z5192 u86 86),Z1973,Z1973⟩,⟨Z2806,Z5732,Z2806,Z2806⟩,⟨Z3797,(R Z6967 u46 46),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R (R (R Z7008 u64 64) u95 95) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R Z4766 u78 78) u86 86),(R Z7757 u116 116),(R u68 Z1013 68)⟩,⟨Z2016,(R Z5221 u91 91),Z2016,Z2016⟩,⟨(R u117 Z2848 117),Z5802,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4125 u86 86) u90 90),(R (R (R Z7172 u64 64) u116 116) u128 128),(R u1 Z180 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4873 u78 78),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u106 Z2188 106),(R (R (R Z5332 u45 45) u90 90) u109 109),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3028 121),Z6102,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4296 u90 90),(R Z7385 u47 47),(R u65 Z422 65)⟩,⟨Z1566,(R Z4965 u91 91),Z1566,Z1566⟩,⟨Z2446,(R Z5449 u91 91),Z2446,Z2446⟩,⟨Z3382,(R Z6666 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z722,(R (R Z4629 u45 45) u109 109),(R Z7621 u116 116),Z722⟩,⟨(R u68 Z1848 68),(R (R (R Z5107 u45 45) u86 86) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2691,Z5654,Z2691,Z2691⟩,⟨Z3641,Z6842,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z7057,(R u65 Z33 65)⟩,⟨Z1090,(R (R Z4792 u78 78) u90 90),(R (R Z7783 u46 46) u95 95),Z1090⟩,⟨Z2040,Z5259,Z2040,Z2040⟩,⟨(R u57 Z2916 57),(R (R Z5823 u45 45) u109 109),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z249,(R Z4162 u86 86),(R (R Z7237 u64 64) u128 128),Z249⟩,⟨Z1353,(R Z4890 u78 78),Z1353,Z1353⟩,⟨Z2230,(R (R (R Z5365 u45 45) u90 90) u109 109),Z2230,Z2230⟩,⟨(R (R Z3104 u116 116) u128 128),(R Z6260 u95 95),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨Z517,(R Z4348 u91 91),(R Z7510 u116 116),Z517⟩,⟨(R u1 Z1668 1),Z5025,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2485,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2485,Z2485⟩,⟨Z3430,Z6718,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z4649,(R (R Z7651 u64 64) u128 128),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1925,(R Z5141 u86 86),Z1925,Z1925⟩,⟨(R u117 Z2742 117),Z5687,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3696,(R (R Z6873 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3994 u78 78),Z7112,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,(R Z4814 u78 78),(R Z7810 u116 116),Z1155⟩,⟨Z2073,(R (R Z5287 u45 45) u109 109),Z2073,Z2073⟩,⟨(R u121 Z2939 121),Z5839,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z317,(R Z4194 u91 91),(R Z7275 u47 47),Z317⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z4906 u86 86) u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2261,(R (R (R Z5393 u45 45) u90 90) u109 109),Z2261,Z2261⟩,⟨(R Z3207 u128 128),(R Z6442 u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4405,(R (R Z7545 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1765,Z5053,Z1765,Z1765⟩,⟨Z2576,Z5521,Z2576,Z2576⟩,⟨Z3536,Z6754,Z3536,Z3536⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4704,(R Z7688 u95 95),(R (R Z911 u86 86) u90 90)⟩,⟨Z1961,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1961,Z1961⟩,⟨(R u53 Z2759 53),Z5720,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3776,(R (R Z6916 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4047 u78 78),(R (R Z7141 u46 46) u95 95),(R u68 Z161 68)⟩,⟨(R Z1203 u32 32),(R Z4847 u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z1203 u32 32)⟩,⟨(R u106 Z2167 106),Z5308,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2977 121),Z5865,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z4251,(R Z7334 u95 95),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1500,Z4935,Z1500,Z1500⟩,⟨(R u106 Z2284 106),(R Z5414 u90 90),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3323,(R (R Z6568 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4528,Z7582,(R (R Z647 u78 78) u109 109)⟩,⟨Z1813,(R (R Z5077 u86 86) u90 90),Z1813,Z1813⟩,⟨Z2659,(R (R Z5560 u45 45) u109 109),Z2659,Z2659⟩,⟨Z3585,(R Z6809 u95 95),Z3585,Z3585⟩⟩,⟨⟨Z970,(R Z4747 u78 78),(R (R Z7728 u46 46) u116 116),Z970⟩,⟨Z1977,(R Z5197 u90 90),Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z5738,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3805,Z6972,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7019 u47 47),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R Z4773 u78 78),(R (R Z7764 u46 46) u116 116),(R u53 Z1032 53)⟩,⟨Z2022,Z5229,Z2022,Z2022⟩,⟨(R Z2880 u64 64),Z5807,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4130 u86 86) u91 91),Z7205,(R u65 Z207 65)⟩,⟨Z1305,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1305,Z1305⟩,⟨Z2198,(R Z5338 u90 90),Z2198,Z2198⟩,⟨Z3052,Z6130,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z430 65),(R Z4303 u90 90),(R (R Z7392 u46 46) u47 47),(R u65 Z430 65)⟩,⟨Z1570,Z4972,Z1570,Z1570⟩,⟨(R Z2450 u109 109),(R Z5455 u91 91),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3390,(R Z6674 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z736 80),(R (R Z4636 u45 45) u109 109),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u80 Z736 80)⟩,⟨(R u68 Z1859 68),(R Z5113 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z5660,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3651,(R Z6846 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,Z7082,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,(R (R Z4799 u78 78) u91 91),(R (R (R Z7791 u46 46) u47 47) u95 95),Z1100⟩,⟨Z2052,Z5263,Z2052,Z2052⟩,⟨(R u57 Z2927 57),(R (R Z5827 u45 45) u109 109),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4172 u86 86),(R Z7244 u46 46),(R (R Z275 u78 78) u86 86)⟩,⟨Z1367,(R Z4894 u78 78),Z1367,Z1367⟩,⟨Z2235,(R Z5370 u90 90),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6282 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4362 u91 91),Z7514,(R Z540 u91 91)⟩,⟨(R u65 Z1700 65),(R (R Z5030 u45 45) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2493 80),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3456,(R Z6727 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),Z4668,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u65 Z843 65)⟩,⟨Z1943,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1943,Z1943⟩,⟨(R u117 Z2747 117),Z5694,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3725,(R (R Z6879 u46 46) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4008 u78 78),(R Z7119 u95 95),(R u4 Z147 4)⟩,⟨Z1162,(R Z4819 u78 78),(R (R (R Z7816 u47 47) u64 64) u128 128),Z1162⟩,⟨Z2079,(R (R Z5291 u45 45) u109 109),Z2079,Z2079⟩,⟨(R u121 Z2943 121),Z5848,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z329,Z4199,(R (R Z7282 u64 64) u128 128),Z329⟩,⟨Z1469,(R Z4917 u86 86),Z1469,Z1469⟩,⟨(R Z2268 u42 42),(R Z5397 u90 90),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6469,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),Z4420,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1787,(R Z5059 u86 86),Z1787,Z1787⟩,⟨Z2585,Z5528,Z2585,Z2585⟩,⟨Z3543,Z6768,Z3543,Z3543⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4718,(R (R Z7696 u64 64) u128 128),(R (R Z916 u86 86) u90 90)⟩,⟨Z1965,(R Z5177 u86 86),Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z5724,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3783,(R Z6929 u47 47),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4085,Z7145,(R u68 Z165 68)⟩,⟨(R u96 Z1213 96),(R Z4852 u78 78),(R (R Z7843 u46 46) u47 47),(R u96 Z1213 96)⟩,⟨(R u106 Z2176 106),Z5312,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3000 57),Z5869,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4258 u90 90),(R (R Z7352 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1508,(R (R (R Z4944 u45 45) u90 90) u109 109),Z1508,Z1508⟩,⟨(R u106 Z2385 106),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3341,(R (R Z6588 u46 46) u95 95),Z3341,Z3341⟩⟩,⟨⟨Z657,Z4542,(R Z7588 u95 95),Z657⟩,⟨Z1817,(R (R Z5082 u86 86) u90 90),Z1817,Z1817⟩,⟨Z2665,(R (R Z5564 u45 45) u109 109),Z2665,Z2665⟩,⟨Z3593,Z6818,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4751 u78 78) u86 86),(R (R (R Z7732 u64 64) u116 116) u128 128),(R u4 Z980 4)⟩,⟨(R Z2001 u47 47),(R Z5204 u90 90),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),Z5748,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3823,(R Z6980 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R (R Z7031 u46 46) u47 47),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R Z4779 u78 78),(R (R (R Z7768 u64 64) u116 116) u128 128),(R u117 Z1065 117)⟩,⟨Z2026,Z5247,Z2026,Z2026⟩,⟨Z2901,Z5812,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z214 65),(R Z4142 u86 86),Z7221,(R u65 Z214 65)⟩,⟨Z1311,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1311,Z1311⟩,⟨Z2217,(R (R (R Z5355 u45 45) u90 90) u109 109),Z2217,Z2217⟩,⟨(R Z3075 u64 64),(R (R Z6166 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z461,(R Z4310 u90 90),Z7490,Z461⟩,⟨(R Z1574 u32 32),(R (R Z4994 u45 45) u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2454,(R Z5474 u91 91),Z2454,Z2454⟩,⟨Z3417,(R (R Z6694 u46 46) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z746,(R (R Z4641 u45 45) u109 109),(R Z7639 u46 46),Z746⟩,⟨(R u53 Z1874 53),(R Z5131 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),Z5679,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3675,(R (R Z6852 u46 46) u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3978 u78 78) u86 86),Z7089,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1130,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z1130⟩,⟨Z2059,Z5278,Z2059,Z2059⟩,⟨(R u121 Z2931 121),(R (R Z5831 u45 45) u109 109),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z281,(R Z4182 u86 86),(R Z7253 u46 46),Z281⟩,⟨Z1398,(R Z4898 u78 78),Z1398,Z1398⟩,⟨Z2239,(R Z5383 u90 90),Z2239,Z2239⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6366 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4390 u45 45) u109 109),(R (R Z7521 u64 64) u128 128),(R Z545 u91 91)⟩,⟨(R Z1736 u42 42),(R (R Z5034 u45 45) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5492 u91 91),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,Z6736,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),Z4678,(R (R Z7672 u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R Z1948 u46 46),(R Z5162 u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2751 117),Z5699,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,Z6895,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R Z7127 u64 64) u128 128),(R u4 Z151 4)⟩,⟨(R Z1177 u95 95),(R Z4825 u78 78),(R (R Z7826 u64 64) u128 128),(R Z1177 u95 95)⟩,⟨Z2083,Z5298,Z2083,Z2083⟩,⟨(R u57 Z2948 57),Z5855,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,Z4228,(R (R (R Z7291 u47 47) u64 64) u128 128),Z334⟩,⟨Z1478,(R Z4921 u90 90),Z1478,Z1478⟩,⟨(R u106 Z2272 106),(R Z5402 u90 90),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3237 u47 47),(R (R Z6490 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R Z4483 u45 45) u109 109),(R Z7569 u95 95),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1794,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1794,Z1794⟩,⟨(R Z2609 u116 116),(R (R Z5534 u45 45) u109 109),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3550,(R (R Z6778 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z940,(R (R Z4733 u78 78) u86 86),(R (R Z7703 u95 95) u116 116),Z940⟩,⟨Z1969,(R Z5185 u86 86),Z1969,Z1969⟩,⟨(R u117 Z2784 117),(R (R Z5728 u45 45) u109 109),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3789,(R Z6956 u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4094,(R (R Z7157 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u96 Z1228 96),(R Z4856 u78 78),(R (R (R Z7849 u46 46) u47 47) u116 116),(R u96 Z1228 96)⟩,⟨(R u106 Z2180 106),(R (R Z5318 u90 90) u91 91),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3010 57),(R Z6018 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4281 u45 45) u90 90) u109 109),(R (R Z7361 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1518,(R Z4952 u91 91),Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5428 u91 91),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3355,(R (R Z6626 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4596,(R Z7597 u95 95),(R (R Z675 u16 16) u46 46)⟩,⟨(R u4 Z1827 4),(R (R Z5090 u86 86) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2671,Z5570,Z2671,Z2671⟩,⟨Z3603,(R Z6827 u116 116),Z3603,Z3603⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4756 u78 78) u86 86),(R (R Z7739 u95 95) u116 116),(R u4 Z987 4)⟩,⟨Z2007,(R Z5210 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2834 117),(R (R Z5791 u45 45) u109 109),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3829,(R (R Z6991 u64 64) u128 128),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33885 ok33885)
