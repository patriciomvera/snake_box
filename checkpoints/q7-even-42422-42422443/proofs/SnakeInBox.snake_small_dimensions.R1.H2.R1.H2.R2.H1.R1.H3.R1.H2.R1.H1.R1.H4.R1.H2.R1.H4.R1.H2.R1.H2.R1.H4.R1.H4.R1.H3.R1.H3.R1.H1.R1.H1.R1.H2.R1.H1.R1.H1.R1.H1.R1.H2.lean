import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32073 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 6125012668180596998164) (lf 90117)) (node (lf 8486285992611741450374) (lf 1135033558861054054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 112162668904506) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 124809334915092) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 3359103) (lf 6493974572352735019030) (lf 9597722763)) (node (lf 846771849111306380) (lf 1080976068271767582) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434573) (lf 14362001492) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 1022424878693253158) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 125351036878855) (lf 91270202834976) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 963864884297777196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103971162662587912732344344) (lf 1080977167783460942) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933528) (lf 5460875833932270125068) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4093911061) (lf 112159112200268) (lf 127554489745446) (lf 4093911061)) (node (lf 34638576148511) (lf 139646433132596) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474179749) (lf 9372081019704308629600) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490079) (lf 5903624714399380570126) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3375457) (lf 7231844334202947633172) (lf 1204363)) (node (lf 11879653543) (lf 918829986595848222) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 927843783457488954) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 16845553686) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835723) (lf 8926167070) (lf 7010591492808599076886) (lf 112711552835723)) (node (lf 105015240155303) (lf 139646433132574) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353737) (lf 139652339056726) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 846777891659677752) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 131950321729590) (lf 7674728328156437577760) (lf 84022336846697872777953286)) (node (lf 94300641405253634983526424) (lf 11677679662) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1558312547386998810) (lf 117653784674388) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1711436586065756220) (lf 8559955859918876213260) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 34636696838159) (lf 1080977169192976462) (lf 990896383974686776) (lf 34636696838159)) (node (lf 4765294659) (lf 1144052852273938484) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1022399588180606988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408175) (lf 5903651735997144842254) (lf 3408175) (lf 3408175)))) (node (node (node (lf 122887) (lf 3359083) (lf 990893083023835156) (lf 122887)) (node (lf 11611234443) (lf 113254932594718) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 1080966172667232314) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194319) (lf 1022408385615937568) (lf 16175194319) (lf 16175194319))) (node (node (lf 927837190414786694) (lf 918828890909671468) (lf 6936696432321592819738) (lf 927837190414786694)) (node (lf 1450033) (lf 1035953265466703902) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 136354743648356) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549861) (lf 124809335242812) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893717) (lf 13691297868) (lf 6789149506826970382372) (lf 5972893717)) (node (lf 105016045559979) (lf 963865983809404974) (lf 105016045559979) (lf 105016045559979)) (node (lf 17047486670) (lf 1117019159478976596) (lf 17047486670) (lf 17047486670)) (node (lf 17114783935) (lf 6789122472035066576908) (lf 17114783935) (lf 17114783935))) (node (node (lf 1335331) (lf 136347495596039) (lf 127555966140476) (lf 1335331)) (node (lf 8412634141899923931268) (lf 16643981366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 1044959917515800588) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277113) (lf 7305658328797149446158) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3252619) (lf 114359142055956) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 13825064990) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300559) (lf 125358016593996) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074417) (lf 1022420480512458788) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940559) (lf 95666437832750) (lf 101165404979226) (lf 14026940559)) (node (lf 1080961229026328720) (lf 94564040228908) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384919) (lf 1035940071327039564) (lf 14564384919) (lf 14564384919)) (node (lf 17114783975) (lf 1022435876628267088) (lf 17114783975) (lf 17114783975))) (node (node (lf 6107160603) (lf 15301910628) (lf 1044956070835716132) (lf 6107160603)) (node (lf 4094124077) (lf 737332) (lf 4094124077) (lf 4094124077)) (node (lf 123709890961569) (lf 9298276023513268551766) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162383) (lf 7969822179145682452492) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044227608580) (lf 126452897726554) (lf 8560262142076933308496) (lf 88255274414894044227608580)) (node (lf 8486466157489704943750) (lf 139646433132598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 693635713119502356) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375437) (lf 990899679691046926) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 7305604288900155785236) (lf 548875)) (node (lf 1384489) (lf 1135039056419192944) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 12482986042) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 1022401787874983958) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 3473791) (lf 7231844335302459260950) (lf 10403045515)) (node (lf 34637904994343) (lf 113255738097694) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553310987325458780586000) (lf 15435874388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 1044959919260631078) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 136347495333895) (lf 990888685782564896) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 11677368366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 136903762043081) (lf 8855401038958056620110) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531562716496056) (lf 990869992742436876) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1279055281669750796) (lf 1035940073407561804) (lf 990895283926171696) (lf 1279055281669750796)) (node (lf 69823216705567) (lf 131948912263220) (lf 69823216705567) (lf 69823216705567)) (node (lf 1044961022799544484) (lf 9372026978707803340900) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178789) (lf 990873291411587086) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3375461) (lf 87970862596116) (lf 1597587)) (node (lf 12416524453) (lf 1116988373152940062) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 9150512904345811009594) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 792718203456716826) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 123154362794014) (lf 990895282181341206) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 1135024762163740702) (lf 131404458762415) (lf 131404458762415)) (node (lf 8855378520966094717072) (lf 16107044954) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389599349) (lf 1022424879901212728) (lf 8389599349) (lf 8389599349))) (node (node (lf 83573018345606) (lf 12483338298) (lf 7674737335355692335136) (lf 83573018345606)) (node (lf 16644513944) (lf 136351119769646) (lf 16644513944) (lf 16644513944)) (node (lf 15034196172) (lf 1117010363385823316) (lf 15034196172) (lf 15034196172)) (node (lf 139104664395965) (lf 6125012663782550487052) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 1144027564110495822) (lf 114361557975096) (lf 1318945)) (node (lf 13624729795) (lf 1080966172666970166) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 1022408384273760268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 7969687072256372719630) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3285391) (lf 103364025614356) (lf 1171591)) (node (lf 12550758563) (lf 136347495350302) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769924) (lf 9371954898024021098554) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911023) (lf 1022421579755667488) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 94566926204972) (lf 7674566195271317061658) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 1080990361923141662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623812) (lf 136354877866086) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 16845865020) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 1089620) (lf 6789194542823244169252) (lf 10268893333)) (node (lf 103916399583387) (lf 8855473078959908634670) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287299617) (lf 1135039055815114836) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260675) (lf 7674566187574735667212) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 117656670388310) (lf 14765506622) (lf 11476967587)) (node (lf 1630279) (lf 1135019264605519926) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 1022399588314824718) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 7674638246268285353998) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3449251) (lf 14765162516) (lf 1384581)) (node (lf 103915728511147) (lf 15033171998) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 138552156323916) (lf 16040730831) (lf 16040730831)) (node (lf 132507124957360) (lf 1022431475628900388) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11879587985) (lf 1144009971790233646) (lf 103364428267546) (lf 11879587985)) (node (lf 3691421747) (lf 11543412780) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 1008918473160212556) (lf 16577650887) (lf 16577650887)) (node (lf 66528440164409) (lf 16846028880) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10403070090) (lf 16107044869) (lf 7010591501604692099110) (lf 10403070090)) (node (lf 68723570810925) (lf 16107044916) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 1117018059967332442) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 103363488743436) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 138547525812314) (lf 14765719640) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 1135024762163740726) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 1022408384810631188) (lf 893027) (lf 893027)) (node (lf 3539277) (lf 114358739402766) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 8559982885914686996500) (lf 1138821)) (node (lf 7046766631) (lf 11543085086) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 131953878499386) (lf 6107537483) (lf 6107537483)) (node (lf 1126030763894587562) (lf 1022413882503069718) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 13624369291) (lf 1105925) (lf 6125057705276382412822) (lf 13624369291)) (node (lf 91276186993368266130636814) (lf 117653516222494) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085573325) (lf 17046683732) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 1022424879364341808) (lf 2056439) (lf 2056439))) (node (node (lf 5704687637) (lf 1089590) (lf 990893083829141536) (lf 5704687637)) (node (lf 34638307581975) (lf 1080959575597170734) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570696) (lf 1080977167783510094) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1040507) (lf 6124985642184786214924) (lf 1040507) (lf 1040507))) (node (node (lf 18144022454287) (lf 1135019265209892940) (lf 990906279042613296) (lf 18144022454287)) (node (lf 69823216607263) (lf 1117018059967332404) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273252903) (lf 9298240003512342544486) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227943) (lf 6493929531958414721038) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106501) (lf 3506533) (lf 6789149498030877360148) (lf 106501)) (node (lf 15637881001) (lf 117653515960350) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386380) (lf 102260621869114) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 1022421579353014298) (lf 8523735143) (lf 8523735143))) (node (node (lf 43433863667727) (lf 138546786844679) (lf 990900779739562006) (lf 43433863667727)) (node (lf 105015105872015) (lf 126450683035678) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 125359358771296) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 124809335210040) (lf 8389566565) (lf 8389566565))) (node (node (lf 117657878806662) (lf 927843786745823290) (lf 7969930276531855818784) (lf 117657878806662)) (node (lf 1531963) (lf 7896134300734210031662) (lf 1531963) (lf 1531963)) (node (lf 138553499295948) (lf 131948912263252) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054572732) (lf 7305604284502109274124) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6509830161) (lf 9060434004) (lf 990899682778054716) (lf 6509830161)) (node (lf 1613893) (lf 13825065014) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 1022420478901846028) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424565) (lf 6789122473134578204686) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204817) (lf 3457393) (lf 104463537258516) (lf 204817)) (node (lf 26941055131661) (lf 102260219002910) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 9372026955618059157562) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 1022435873407041568) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 95666437521454) (lf 990882088310046746) (lf 3288473613)) (node (lf 97318524526737) (lf 1144046255204073502) (lf 97318524526737) (lf 97318524526737)) (node (lf 48934106587159) (lf 138554572243056) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 1022435875822960708) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780629) (lf 737285) (lf 990893084097576996) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 5637586996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556703776) (lf 1144052852273938516) (lf 193520556703776) (lf 193520556703776)) (node (lf 3383707) (lf 990883186882166796) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 1080981567239487574) (lf 8560226106682844512324) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 1117005965339246646) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388489) (lf 1022413881966198798) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 7010591488410552565774) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646737) (lf 3219847) (lf 6789095455934860443670) (lf 1646737)) (node (lf 103915460059277) (lf 16643981342) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197967) (lf 13825163342) (lf 13893197967) (lf 13893197967)) (node (lf 974965) (lf 15235055652) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 1089588) (lf 990899680496353306) (lf 1204243)) (node (lf 3959840787) (lf 125355869110316) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 8412724216084984234060) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 15235481688) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102264984453258) (lf 16912449541) (lf 101166210285606) (lf 102264984453258)) (node (lf 12685099180) (lf 112155823800372) (lf 12685099180) (lf 12685099180)) (node (lf 1859779) (lf 1117019159478976602) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 990906276626694156) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 1035953267681312868) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 138546787336246) (lf 5973352521) (lf 5973352521)) (node (lf 1007727) (lf 1022418280415428628) (lf 1007727) (lf 1007727)) (node (lf 3457359) (lf 127552879132686) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 6493974571253223391252) (lf 1138823)) (node (lf 3825606697) (lf 1144008871808172062) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 918836584202731578) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 1022435872735952918) (lf 7584194605) (lf 7584194605))) (node (node (lf 5167521805) (lf 1089566) (lf 6936768487716607623190) (lf 5167521805)) (node (lf 91277957943849737030778894) (lf 126450682986526) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595473) (lf 126458199326806) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056419) (lf 124809335144496) (lf 2056419) (lf 2056419))) (node (node (lf 10000416900) (lf 8926167094) (lf 103364830920736) (lf 10000416900)) (node (lf 1515577) (lf 112161863598126) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843141784) (lf 8412724217184495861838) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089211) (lf 7010429357724455305228) (lf 2089211) (lf 2089211))) (node (node (lf 34636831121423) (lf 113255335444487) (lf 14765391920) (lf 34636831121423)) (node (lf 17047216314) (lf 1117019159478976564) (lf 17047216314) (lf 17047216314)) (node (lf 131407277777095) (lf 9298276037806919712880) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440941) (lf 7231799294908138962958) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155205) (lf 3457383) (lf 6936768486617095995412) (lf 1155205)) (node (lf 3959808043) (lf 138546787024926) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 8855401027962940342330) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 124809334964250) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198713999) (lf 94566925893676) (lf 14765178902) (lf 113811198713999)) (node (lf 8781442908838841073806) (lf 1026943867054456862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 138553498501216) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 15235219512) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410071) (lf 1080966174076698682) (lf 118757993938976) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 963865983540953134) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114521807) (lf 1080987063388209236) (lf 17114521807) (lf 17114521807)) (node (lf 1720444884832141374) (lf 8559982881516640485388) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 15033704600) (lf 126450682986503) (lf 114361826410556) (lf 15033704600)) (node (lf 97926090784102505085681668) (lf 15033172022) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 1022425976460066828) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408183) (lf 7969714093854136991758) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 107762072190996) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 1080966172666970142) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758551566) (lf 13690896460) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510992464) (lf 15235022880) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 918829990421299246) (lf 96767358402586) (lf 5436219409)) (node (lf 132503030833297) (lf 95669054717996) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419007622332438) (lf 139654889193596) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986667575) (lf 124809335324742) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942553) (lf 15033171973) (lf 103365099356196) (lf 14563942553)) (node (lf 1548349) (lf 13690830900) (lf 1548349) (lf 1548349)) (node (lf 15101272273) (lf 1117010363385856086) (lf 15101272273) (lf 15101272273)) (node (lf 3260681) (lf 7674638245168773726220) (lf 3260681) (lf 3260681))) (node (node (lf 55528894308389) (lf 1144031962157006934) (lf 127556503011396) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 126450682986550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803241) (lf 124809334865934) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 103363622961166) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7674539171474529533974) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 112155823800350) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 131955220676686) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 1022420480646676518) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 8926167092) (lf 14765211674) (lf 10403094675)) (node (lf 33538930286629) (lf 138550008840236) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769429) (lf 9150621000632472748108) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238745) (lf 1859804) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1812111373) (lf 17046741118) (lf 104464745218086) (lf 1812111373)) (node (lf 138551150198956) (lf 6040485940) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280644) (lf 1144052852273938522) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440925) (lf 14765096972) (lf 3440925) (lf 3440925))) (node (node (lf 88859811084653856798556166) (lf 1135032459349426276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 1117019159478976566) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 1130511268542185492) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 7969669061156398088212) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 6789095454835348815892) (lf 90119)) (node (lf 1035920284480454790) (lf 1135033558995271782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 113262180548666) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 1044959918052671508) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 3383707) (lf 6789122477532624715798) (lf 10403029131)) (node (lf 846773498580074636) (lf 1117004865827602462) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62128917192783) (lf 737364) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 1022425978204897318) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 126452763508788) (lf 6936768493214165762080) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 9371954890327439704108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297584074776) (lf 1135020364117213262) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933496) (lf 5903597691702104670220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093911053) (lf 963882479369502796) (lf 990893084902883376) (lf 4093911053)) (node (lf 69823216705591) (lf 117653784674356) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705543946405) (lf 9298194966416557129828) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522847) (lf 6789068429939049660430) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3408225) (lf 7674566191972782178324) (lf 1335435)) (node (lf 12416524455) (lf 95663149137950) (lf 12416524455) (lf 12416524455)) (node (lf 927853687049044106) (lf 7896134307331279798330) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389500973) (lf 1022405086678351898) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552868493) (lf 9060384798) (lf 990893083158052886) (lf 112711552868493)) (node (lf 97318524477583) (lf 117653784674334) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353681) (lf 15033172058) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 1022420481854636088) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 136347495350279) (lf 7969876233336327274528) (lf 84023517438318590189256710)) (node (lf 11511308765289750265880) (lf 123156980039726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765696388194831515674) (lf 1026938369496236116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 81373255860236) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10551816850933027127318) (lf 1080977169327194190) (lf 104465953177656) (lf 10551816850933027127318)) (node (lf 13356277955) (lf 12482723894) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1022401787203895308) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440943) (lf 6789095451536813932558) (lf 3440943) (lf 3440943)))) (node (node (node (lf 188423) (lf 3391851) (lf 101165002326036) (lf 188423)) (node (lf 11745452195) (lf 5637586974) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 1116994970223067194) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 1022413883174158368) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190347636870) (lf 927836090164428844) (lf 7010483408616565243930) (lf 927837190347636870)) (node (lf 62125695688749) (lf 1080989262411497502) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 138553766936676) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105316) (lf 1044959920737026108) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3825475609) (lf 13690830855) (lf 6936723459416915230756) (lf 3825475609)) (node (lf 105016045559963) (lf 9150548926545760272430) (lf 105016045559963) (lf 105016045559963)) (node (lf 139653010866382) (lf 1135033558256894036) (lf 139653010866382) (lf 139653010866382)) (node (lf 17114718399) (lf 6936696424625011425292) (lf 17114718399) (lf 17114718399))) (node (node (lf 2617548835) (lf 138547391594580) (lf 990899682912272446) (lf 2617548835)) (node (lf 1026930679425286276) (lf 16912449590) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 15234859020) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309881) (lf 990883187016384526) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3375481) (lf 990910675210141716) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 688158) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448519) (lf 126457528238156) (lf 14027448519) (lf 14027448519)) (node (lf 132507191877809) (lf 1022421580024102948) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715085) (lf 1080959577006932014) (lf 7010609509406131847194) (lf 10805715085)) (node (lf 1080961229026295952) (lf 102266124582956) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441649815) (lf 1135019264605585484) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 124809335406672) (lf 17114783959) (lf 17114783959))) (node (node (lf 6107389979) (lf 15301640199) (lf 6789194543922755797030) (lf 6107389979)) (node (lf 68723570860077) (lf 15033172020) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890896033) (lf 1026943867054456922) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 990893082486964236) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565667) (lf 131950321729626) (lf 118761215164496) (lf 125905692565667)) (node (lf 4899528773) (lf 117653784674358) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579047833768) (lf 1022401787740766228) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440973) (lf 107761669537806) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 7674539170375017906196) (lf 286739)) (node (lf 2751782949) (lf 1144046255673950320) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 1022405086409916438) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3506559) (lf 7969714098252183502870) (lf 11476787339)) (node (lf 26941189316623) (lf 1080977167783411742) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901283135817486237712) (lf 16107044948) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 15235072038) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 139646432870405) (lf 96767761055776) (lf 1220629)) (node (lf 34638441930791) (lf 95663551840302) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 9150548944137946316878) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121530463204868280) (lf 78074720927756) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1279055281267048460) (lf 1035940073541779532) (lf 103365904662576) (lf 1279055281267048460)) (node (lf 34638307647519) (lf 1144037459110920244) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003056068993060733092) (lf 9298276031209849946212) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 81373390077966) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3391845) (lf 7231862348601457147924) (lf 1597603)) (node (lf 15637749925) (lf 426014) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 9298086856935755857978) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 1022413882771505178) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891447050372) (lf 125353386082334) (lf 103364159832086) (lf 918828891447050372)) (node (lf 131403519221903) (lf 1144031961552699422) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906966672) (lf 16643981402) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121131109) (lf 1022431476971077688) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 12483354682) (lf 7969885240535582031904) (lf 963853893275631750)) (node (lf 136351858360472) (lf 138550143057966) (lf 136351858360472) (lf 136351858360472)) (node (lf 16913268957) (lf 1135024762163740756) (lf 16913268957) (lf 16913268957)) (node (lf 139105000128732) (lf 6789095450437302304780) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2214846489) (lf 117656670355540) (lf 118759604551736) (lf 2214846489)) (node (lf 14161600707) (lf 1116994970222805046) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 792710506875322380) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 990876589946519566) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3375473) (lf 7305766418486741418004) (lf 1237127)) (node (lf 12550758539) (lf 138546787041310) (lf 12550758539) (lf 12550758539)) (node (lf 936861435992506508) (lf 9298185936127558189114) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718415) (lf 1022424878290599968) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 1116987274514333740) (lf 7969714100451206758426) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 1117019159478976542) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486623764) (lf 138553901154406) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147479) (lf 1022431477373730878) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780631) (lf 688135) (lf 990888686051000356) (lf 10805780631)) (node (lf 105015911276699) (lf 9298194936729743179822) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556769360) (lf 1144046255204073556) (lf 193520556769360) (lf 193520556769360)) (node (lf 3416479) (lf 7969714092754625363980) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 117656804606038) (lf 127556100358206) (lf 12013838499)) (node (lf 56630687948871) (lf 963883575726948406) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404841) (lf 1022401787338113038) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 990888684574605326) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3473785) (lf 127553281785876) (lf 1646725)) (node (lf 97318390292621) (lf 15301640222) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448463) (lf 139651667968076) (lf 14027448463) (lf 14027448463)) (node (lf 1085498367650955440) (lf 1022435873675477028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14027071633) (lf 1144009971924451374) (lf 7969849208440028119066) (lf 14027071633)) (node (lf 3959857203) (lf 117659287601196) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 1035940071327088716) (lf 14430036119) (lf 14430036119)) (node (lf 66527500640313) (lf 124809335472216) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12483518610) (lf 16107217008) (lf 7231952430489609371686) (lf 12483518610)) (node (lf 8389107765) (lf 16643981364) (lf 8389107765) (lf 8389107765)) (node (lf 843875) (lf 1135032458745249882) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 990896381021896716) (lf 3162391) (lf 3162391))) (node (node (lf 1026913085091496068) (lf 139646903238746) (lf 127557845188696) (lf 1026913085091496068)) (node (lf 5436416069) (lf 126450683035702) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 792714904921833492) (lf 893003) (lf 893003)) (node (lf 3359055) (lf 118756785979406) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 84672327663636) (lf 1204357)) (node (lf 3288670245) (lf 94564040146974) (lf 3288670245) (lf 3288670245)) (node (lf 5167996939) (lf 136351925076026) (lf 5167996939) (lf 5167996939)) (node (lf 7584194661) (lf 1022418280549646358) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 9060122654) (lf 7305649325995941199894) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 6040485918) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595533) (lf 14362034262) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 1022425978875985968) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840614172431630340) (lf 1105974) (lf 101165807632416) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 1116988373153005614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 1117005965339344974) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 6493920523659648335884) (lf 1007707) (lf 1007707))) (node (node (lf 34636831121435) (lf 1144026464464650316) (lf 114361021104176) (lf 34636831121435)) (node (lf 140200551866543) (lf 1135032458745249844) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 9372026979807314968678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 6789077437138304417806) (lf 3260711) (lf 3260711)))) (node (node (node (lf 172037) (lf 3359079) (lf 7010510426915794632724) (lf 172037)) (node (lf 1400875) (lf 6040223774) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 1080966172667183162) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 1022425977399590938) (lf 7449927759) (lf 7449927759))) (node (node (lf 81604190059559036492267526) (lf 138547525812254) (lf 114359276273686) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 131948912263198) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 126458870415456) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 120958628094008) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 102263507550266) (lf 990906277968871456) (lf 1253401)) (node (lf 34638710399003) (lf 8265069182209072152622) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101255887) (lf 136347495645268) (lf 15101255887) (lf 15101255887)) (node (lf 2089087) (lf 7674539165976971395084) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164884619280) (lf 125353251864660) (lf 107764756545596) (lf 10625756950164884619280)) (node (lf 55530505150531) (lf 688182) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642343) (lf 1022421578413490188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473717) (lf 7010483402019495477262) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335889) (lf 3482023) (lf 7969876226739257507860) (lf 335889)) (node (lf 24741897609229) (lf 963872580610506782) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9298276008120105762874) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 124809335013408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 95666571755566) (lf 91269800181786) (lf 5435957261)) (node (lf 132503030849709) (lf 1135043453861691422) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 139654083887216) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 15235317828) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393365) (lf 1089626) (lf 8560118002699601379364) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 6040240180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305049) (lf 1026938369496268886) (lf 15101305049) (lf 15101305049)) (node (lf 3178761) (lf 91268860657676) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1080981567373705302) (lf 990910678431367236) (lf 1351717)) (node (lf 118211393151171) (lf 1135020364117164086) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835899593) (lf 1022425976594284558) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 990893082621181966) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384601) (lf 3375485) (lf 6936669408524805292054) (lf 1384601)) (node (lf 103915728511141) (lf 16912449566) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 123159127523406) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 16845668388) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 1105972) (lf 114359544709146) (lf 1543675923)) (node (lf 12550824099) (lf 126455380754476) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 8486529206778466173004) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643491687329514818043960) (lf 16846094424) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214813717) (lf 16912523388) (lf 990895283255083046) (lf 2214813717)) (node (lf 138551150198956) (lf 1135019264605519924) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 1135033558256894042) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 114358605185036) (lf 3293463) (lf 3293463))) (node (node (lf 56628003282983) (lf 1080989262411497479) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094345) (lf 1135030259721961526) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 1022420479438716948) (lf 909387) (lf 909387)) (node (lf 3490127) (lf 5682272796012252938260) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 6789122476433113088020) (lf 1204359)) (node (lf 7046832169) (lf 95661135872030) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 918836584605384762) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 124809334931478) (lf 8389501029) (lf 8389501029))) (node (node (lf 5167751181) (lf 1105950) (lf 7010555464011580047382) (lf 5167751181)) (node (lf 97318524510375) (lf 131948912214046) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178579145) (lf 131955757547606) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056403) (lf 1044959919931719728) (lf 2056403) (lf 2056403))) (node (node (lf 10201768068) (lf 8926216246) (lf 7969849211738563002400) (lf 10201768068)) (node (lf 31339772813353) (lf 113261375242286) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454455960) (lf 8855446074954330406990) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2056379) (lf 7674512144379207122956) (lf 2056379) (lf 2056379))) (node (node (lf 17044242358287) (lf 113258758045774) (lf 127555160834096) (lf 17044242358287)) (node (lf 139650796044462) (lf 1117024657037197364) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777063) (lf 124807187226684) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457325) (lf 7969669057857863204878) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3506535) (lf 990888684977258516) (lf 1220741)) (node (lf 11745468587) (lf 139646432870430) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 9298122885732774887482) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 1044959918455324698) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198697611) (lf 11543085061) (lf 127553416003606) (lf 113811198697611)) (node (lf 8781505959783715651726) (lf 1080987063388209182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 139653010145376) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 16845832248) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893719) (lf 1135009369605242938) (lf 1044956070567280672) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 95663552102446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139653010866382) (lf 1035953265466703956) (lf 139653010866382) (lf 139653010866382)) (node (lf 1720444884832075838) (lf 84671790792716) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 15033704592) (lf 126452897726548) (lf 990910677894496316) (lf 15033704592)) (node (lf 97926681079912863791333380) (lf 15301640246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 1022431474018287628) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424567) (lf 990879888481452046) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1106053) (lf 3473779) (lf 108861583835156) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 1135009369000722462) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920480632667160590) (lf 117661435084876) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992432) (lf 16845635616) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 95666437783598) (lf 7010591495007622332442) (lf 9731956877)) (node (lf 797232803100295312) (lf 11543150636) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384979) (lf 8412643151291691417676) (lf 14564384979) (lf 14564384979)) (node (lf 17114800375) (lf 1044959921408114758) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139161) (lf 15033475168) (lf 104464611000356) (lf 14564139161)) (node (lf 33539064504365) (lf 13825065012) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272225) (lf 8855446079352376918102) (lf 15101272225) (lf 15101272225)) (node (lf 3293449) (lf 990888684440387596) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 123154362794074) (lf 8560226107782356140102) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 131948912214070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 15234875406) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211591) (lf 7969849201842958352398) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 3473789) (lf 990876590483390486) (lf 1138699)) (node (lf 846773498580123812) (lf 112156226453534) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 136353267253326) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1130506871703568422) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 117656670355508) (lf 127553684439066) (lf 12013707411)) (node (lf 33538930286613) (lf 139649520484396) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426865737) (lf 9298194953222417596492) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641238713) (lf 2056412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4093861909) (lf 17046757502) (lf 114360350015526) (lf 4093861909)) (node (lf 16912982188) (lf 125351037141044) (lf 16912982188) (lf 16912982188)) (node (lf 107598678076773038304280612) (lf 8486529217773582450784) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490077) (lf 127552744914956) (lf 3490077) (lf 3490077))) (node (node (lf 127005338443943) (lf 1144039658604183652) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 1135033558256894006) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 1022425976996937748) (lf 614443) (lf 614443)) (node (lf 3375445) (lf 990874391325884436) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 6936669407425293664276) (lf 155659)) (node (lf 1035923583082487942) (lf 1144040758115811430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 12482936890) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 15234924564) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 3408255) (lf 6936696430122569564182) (lf 11476770955)) (node (lf 1433647) (lf 1135019264605519902) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 15033172052) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 1022431475763118118) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 131950321729588) (lf 7010555469509138186272) (lf 12013756563)) (node (lf 93091568007182266614972436) (lf 8855473077860397006892) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103972048137830297449857048) (lf 963883575995449422) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521802424) (lf 7674485122781442850828) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4093812749) (lf 112159112249420) (lf 8560118009296671146032) (lf 4093812749)) (node (lf 34638576082975) (lf 1117010363385823284) (lf 34638576082975) (lf 34638576082975)) (node (lf 1099005867797004484) (lf 9371981942711529554020) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178785) (lf 7010429358823966933006) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3490145) (lf 7969714097152671875092) (lf 1597579)) (node (lf 15637749927) (lf 95663551791134) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 927843783860142138) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1022407285701640218) (lf 7315497005) (lf 7315497005))) (node (node (lf 774698310208405636) (lf 9060433950) (lf 101165136543766) (lf 774698310208405636)) (node (lf 131403519221927) (lf 1080981565829988382) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855446076609906966728) (lf 15301640282) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9224480056518695862450) (lf 1022421581366280248) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546404981246148614) (lf 139646903238710) (lf 990899680899006496) (lf 84023517546404981246148614)) (node (lf 12416516248) (lf 126455514972206) (lf 12416516248) (lf 12416516248)) (node (lf 139103322218701) (lf 1035945568885194836) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 990874390789013516) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551816850933027127310) (lf 1135020364721520718) (lf 107764488110136) (lf 10551816850933027127310)) (node (lf 13624713411) (lf 927843783054671926) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 1022405085738827788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 7010456380421731205134) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3457387) (lf 7010609506107596963860) (lf 319495)) (node (lf 12550791339) (lf 117653515976734) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 1135009369000984634) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 1022418281220735008) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 94566926155820) (lf 7231844337501482516506) (lf 1187857)) (node (lf 62125695672361) (lf 1117018059967332382) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327403610181) (lf 139653278580836) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 1130531062436134972) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 13825515598) (lf 7010510435711887654948) (lf 5972959257)) (node (lf 103916399648939) (lf 1080959575597465646) (lf 103916399648939) (lf 103916399648939)) (node (lf 17047404750) (lf 1144040757645852756) (lf 17047404750) (lf 17047404750)) (node (lf 1148555360443678910) (lf 7010483400919983849484) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2885984291) (lf 139646903238740) (lf 990906279982137406) (lf 2885984291)) (node (lf 1026932878448541828) (lf 17046683702) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835916005) (lf 16845471756) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359035) (lf 91268994875406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3408249) (lf 8560262109091584475156) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 14362001438) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967751) (lf 131955086458956) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789224625) (lf 1130511269615927332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456909) (lf 1116988374025961518) (lf 7969840201240773361690) (lf 11879456909)) (node (lf 1080961228892078224) (lf 112161729380396) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134471) (lf 1144026463994544204) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 1044959922079203408) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738740763) (lf 15436128358) (lf 990888686185218086) (lf 50031738740763)) (node (lf 8389107771) (lf 15301640244) (lf 8389107771) (lf 8389107771)) (node (lf 1013430876934635680) (lf 1135030259721961562) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260687) (lf 101164465455116) (lf 3260687) (lf 3260687))) (node (node (lf 125905692598437) (lf 136348368306266) (lf 14765654096) (lf 125905692598437)) (node (lf 5436416071) (lf 1035945568885194806) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052578913616040) (lf 1022405086275698708) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457357) (lf 990900779202691086) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3211609) (lf 7969687075554907602964) (lf 548899)) (node (lf 3288670247) (lf 1144050653720461432) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 125356808634426) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 1022407285433204758) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 3539327) (lf 990879889018322966) (lf 13624270987)) (node (lf 34637904994319) (lf 1135020364117164062) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461298454544) (lf 16643981396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 16845684774) (lf 2007251) (lf 2007251))) (node (node (lf 3556941843) (lf 139646903238708) (lf 7010591498306157215776) (lf 3556941843)) (node (lf 34638441930775) (lf 11677384750) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930377) (lf 1026933971449757774) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056315) (lf 5682263784414951669772) (lf 2056315) (lf 2056315))) (node (node (lf 1279055281669701644) (lf 1080976069681348684) (lf 990899681972748336) (lf 1279055281669701644)) (node (lf 69823216672815) (lf 1035953265466703924) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099004218327990436) (lf 9372063007504822370404) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309861) (lf 5682272792713718054926) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 990882087907393556) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 113254932578334) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386436) (lf 9371873833230728282170) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 1022418280818081818) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401540) (lf 126450682544135) (lf 990896381692985366) (lf 918828891648401540)) (node (lf 105015105904807) (lf 123151745499166) (lf 105015105904807) (lf 105015105904807)) (node (lf 8855446076609906933904) (lf 16912449626) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121131093) (lf 1022435875017654328) (lf 8121131093) (lf 8121131093))) (node (node (lf 963853893275631750) (lf 918836583665713157) (lf 990900780410650656) (lf 963853893275631750)) (node (lf 136351858360472) (lf 139649654702126) (lf 136351858360472) (lf 136351858360472)) (node (lf 138553499295948) (lf 1144031961552699476) (lf 138553499295948) (lf 138553499295948)) (node (lf 139105000128700) (lf 6936669403027247153164) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 6509830175) (lf 117653516222471) (lf 1044956072177893432) (lf 6509830175)) (node (lf 14161633475) (lf 1135009369000722486) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 1022413881831981068) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 84671925010446) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3408241) (lf 7674701299961603538964) (lf 1368199)) (node (lf 1417261) (lf 139646432886814) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 9371972912422530613306) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718383) (lf 1022425977802244128) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 1135001673023848492) (lf 990879889286758426) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 1144040757645852702) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308434414017740820) (lf 139653412798566) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147447) (lf 16845881406) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393367) (lf 1106004) (lf 8560081973902582349860) (lf 12416393367)) (node (lf 105015911211163) (lf 9372026949020989390894) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401054597152) (lf 1135043453861691476) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3449251) (lf 990879888347234316) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 1026938369496236039) (lf 990900782826569796) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 113255738097718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 1022405085873045518) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506491) (lf 96766553096206) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3506553) (lf 5903651740395191353366) (lf 1253521)) (node (lf 103915460059301) (lf 15435874334) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 13825114190) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507124760752) (lf 124809335046180) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14027202705) (lf 102258474123269) (lf 990896381961420826) (lf 14027202705)) (node (lf 3959873587) (lf 11543461932) (lf 3959873587) (lf 3959873587)) (node (lf 16577650839) (lf 1117004865827717196) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164312) (lf 1044959922616074328) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12483518602) (lf 16643981317) (lf 990893084231794726) (lf 12483518602)) (node (lf 8389107757) (lf 16912449588) (lf 8389107757) (lf 8389107757)) (node (lf 1876195) (lf 1144039658134208602) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 104463000387596) (lf 3211543) (lf 3211543))) (node (node (lf 1026915284114751620) (lf 139647037456474) (lf 15571058792) (lf 1026915284114751620)) (node (lf 5973286981) (lf 131948912263222) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1022413882368851988) (lf 892971) (lf 892971)) (node (lf 3408207) (lf 1044956069359321102) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 6051252713483388846100) (lf 1335429)) (node (lf 3825541157) (lf 1008900880973791262) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 138550948364346) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 1022425977131155478) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 102263507337246) (lf 7305658333195195957270) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 123151745450014) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858316945) (lf 123159664394326) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023635) (lf 1022431476434206768) (lf 2023635) (lf 2023635))) (node (node (lf 83572884127876) (lf 112159246352438) (lf 7010609512704666730528) (lf 83572884127876)) (node (lf 93696104730989123407855638) (lf 102266258800686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570648) (lf 1135020364117262414) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007675) (lf 6789068428839538032652) (lf 1007675) (lf 1007675))) (node (node (lf 18144022421519) (lf 1144026464598868044) (lf 118759067680816) (lf 18144022421519)) (node (lf 12819316910) (lf 1144039658134208564) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563847118798886) (lf 9298276032309361573990) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 6936651389728249266190) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3408231) (lf 990883187419037716) (lf 303109)) (node (lf 3154485291) (lf 131948911951902) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531337228) (lf 1116994970223018042) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449927727) (lf 1022431474957811738) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370651179753903570950) (lf 139646432690183) (lf 118757322850326) (lf 81605370651179753903570950)) (node (lf 7010555477762724118670) (lf 136347495645214) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 131956428636256) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 1044959920468590648) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 1026922976333217797) (lf 114359947362336) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 8855364992568851546158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114603735) (lf 138546787336276) (lf 17114603735) (lf 17114603735)) (node (lf 1720444884832141422) (lf 7969687071156861091852) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805772432) (lf 125351037140999) (lf 108864268189756) (lf 10805772432)) (node (lf 46734412161093) (lf 14362001462) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 1022424876948422668) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506485) (lf 7231844330904412749838) (lf 3506485) (lf 3506485)))) (node (node (node (lf 598033) (lf 3359091) (lf 990899680093700116) (lf 598033)) (node (lf 33538393350181) (lf 102260621656094) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 9372080998813587701818) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695761) (lf 1044959918857977888) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3288604689) (lf 11678031918) (lf 7674638252865355120666) (lf 3288604689)) (node (lf 132503030849681) (lf 1144050653250650142) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419557713788998) (lf 138555109113976) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 16845930564) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 737287) (lf 101166076067876) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 126450682740788) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305041) (lf 1035945568885227606) (lf 15101305041) (lf 15101305041)) (node (lf 3211529) (lf 6936768482219049484300) (lf 3211529) (lf 3211529))) (node (node (lf 55528894275619) (lf 1117010363385823237) (lf 8560262135479863541828) (lf 55528894275619)) (node (lf 127008023044291) (lf 1144027563506122806) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899561) (lf 1022431474152505358) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195205) (lf 101164599672846) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646745) (lf 3391869) (lf 7010456384819777716246) (lf 1646745)) (node (lf 97318390243469) (lf 17046683678) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893165199) (lf 125358150811726) (lf 13893165199) (lf 13893165199)) (node (lf 958547) (lf 1022413883576811558) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 112159112134708) (lf 990910675612794906) (lf 1812127763)) (node (lf 12550824083) (lf 131952938975276) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 9150611993433217990732) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 127558584336488) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214813709) (lf 16912539772) (lf 103365233573926) (lf 2214813709)) (node (lf 16912982202) (lf 1144026463994478644) (lf 16912982202) (lf 16912982202)) (node (lf 1876069) (lf 1144040757645852762) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 990910674673270796) (lf 3326231) (lf 3326231))) (node (node (lf 56628540203047) (lf 1080989263955099748) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 1035953265466703926) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 1022421578950361108) (lf 909355) (lf 909355)) (node (lf 3178833) (lf 5903633724897170210836) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 6936696429023057936404) (lf 1335431)) (node (lf 7046897705) (lf 837765192095219742) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 8412634134196832010298) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 1044959918186889238) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 112159246352414) (lf 96767089967126) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 136347495596062) (lf 105015240155307) (lf 105015240155307)) (node (lf 132506252353741) (lf 136353804124246) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056371) (lf 15235153968) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 9060433974) (lf 990896382364074016) (lf 1237015)) (node (lf 31339772813337) (lf 11677630510) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558312547387064394) (lf 9371954909019137376334) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1711436586065756268) (lf 7969660049559096819724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636696870935) (lf 963883579015348302) (lf 990895284463042616) (lf 34636696870935)) (node (lf 17047216302) (lf 1144046255204073524) (lf 17047216302) (lf 17047216302)) (node (lf 135805324288167) (lf 1022395190134030348) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522861) (lf 990874390923231246) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1351813) (lf 3309929) (lf 96766955749396) (lf 1351813)) (node (lf 11611234467) (lf 442398) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1008908577555562554) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 15234973722) (lf 16175194343) (lf 16175194343))) (node (node (lf 783705509597364358) (lf 11543814188) (lf 6125039693076896153626) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 1135030259721961502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 126459138850916) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 1130512370738184252) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797333) (lf 1144016568860000314) (lf 14765260832) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 1080959575597416494) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15034138830) (lf 1117018059967332436) (lf 15034138830) (lf 15034138830)) (node (lf 14093884496544902529086) (lf 6125039685380314759180) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123156108083344) (lf 131950321729620) (lf 118759872987196) (lf 123156108083344)) (node (lf 125907840344261) (lf 15435874358) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751456828358694338600) (lf 1022435872064864268) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473719) (lf 87970459942926) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187975) (lf 3506547) (lf 990906277163565076) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1144016568389681182) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300615) (lf 13690945612) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510795824) (lf 1022408385884373028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715087) (lf 95666572001326) (lf 7969822186842263846938) (lf 10805715087)) (node (lf 1080961229026328744) (lf 1144008871808237612) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384967) (lf 9298086866831360507980) (lf 14564384967) (lf 14564384967)) (node (lf 16712130791) (lf 15235334214) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 15033491552) (lf 114360215797796) (lf 1269787)) (node (lf 4094124085) (lf 688180) (lf 4094124085) (lf 4094124085)) (node (lf 15101206689) (lf 8486529212276024311894) (lf 15101206689) (lf 15101206689)) (node (lf 3326217) (lf 96766418878476) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 125353386082394) (lf 990910678565584966) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 136347495596086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 16845488142) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260743) (lf 990896381156114446) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006739467) (lf 3506557) (lf 84672461881366) (lf 1006739467)) (node (lf 792728653582860428) (lf 1008918473160097822) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523156041) (lf 138552290541646) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 1022421580158320678) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 8926216244) (lf 990882088712699936) (lf 14161191059)) (node (lf 31339638464533) (lf 918828887621337132) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 963883575726997582) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641107641) (lf 15571116136) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4093861901) (lf 927853682350473292) (lf 1044956070969933862) (lf 4093861901)) (node (lf 1564735) (lf 136347495596084) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 8855473106447699329120) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522845) (lf 5534689832924518449166) (lf 3522845) (lf 3522845))) (node (node (lf 127005338427555) (lf 1144039658738401380) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 1135039055815114806) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1022431474555158548) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424597) (lf 82473304375316) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286731) (lf 3473751) (lf 7010456383720266088468) (lf 286731)) (node (lf 1035923583015338118) (lf 1144040758250029158) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 117660227125306) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 16845537300) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 3441023) (lf 7010483406417541988374) (lf 13624254603)) (node (lf 26941189349391) (lf 113255335444510) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192721) (lf 15301640276) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023669) (lf 1022435873809694758) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 136348368306228) (lf 7674638256163890004000) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 9372080991117006307372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930391) (lf 8486466157483194499150) (lf 136904298930391) (lf 136904298930391)) (node (lf 9187586568371679461560) (lf 7969633027961332547596) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1279055281669750804) (lf 112159246467148) (lf 101166881374256) (lf 1279055281669750804)) (node (lf 69823216705583) (lf 126450683035700) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099005867797004452) (lf 9298240002412830916708) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244321) (lf 7969660050658608447502) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3514795) (lf 990879888884105236) (lf 1335443)) (node (lf 11879653541) (lf 1080959575597105182) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 8855364999165921312826) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1022408385213284378) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 123151745007623) (lf 7010609507207108591638) (lf 918813498284261508)) (node (lf 105015240155279) (lf 1117010363385823262) (lf 105015240155279) (lf 105015240155279)) (node (lf 8265082710607389065360) (lf 15435874394) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 882806688678707256) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546408279848181766) (lf 139647037456438) (lf 107762877497376) (lf 84023517546408279848181766)) (node (lf 16644513960) (lf 131953073193006) (lf 16644513960) (lf 16644513960)) (node (lf 138553499295948) (lf 1080981565829988436) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585663037500) (lf 5903651734897633214476) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10551816850382935736334) (lf 1144027563976278094) (lf 108863999754296) (lf 10551816850382935736334)) (node (lf 14161584323) (lf 963872580610506806) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 1022407284762116108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178801) (lf 7231817309306648477710) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3506539) (lf 990895282047123476) (lf 581639)) (node (lf 11745452171) (lf 6040240158) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1144016568389943354) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1022420480244023328) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 94563637493767) (lf 7305631313796454940698) (lf 1140973581)) (node (lf 62125695672337) (lf 1135032458745249822) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 131956831289446) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 15235252284) (lf 8523817079) (lf 8523817079))) (node (node (lf 5973155865) (lf 688133) (lf 91270471270436) (lf 5973155865)) (node (lf 103916399648923) (lf 8855446057362144362542) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 1117024657037197396) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7231844329804901122060) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 139647037456468) (lf 990910678028714046) (lf 11208532131)) (node (lf 1026932878649892996) (lf 1117004865827602486) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803303) (lf 1022398488803180558) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 7010555459613533536270) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3424633) (lf 1044956069761974292) (lf 1253509)) (node (lf 97318390292645) (lf 737310) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 136353133035596) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507124957392) (lf 1022425978070679588) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14026940557) (lf 1135002772535476270) (lf 990895282449776666) (lf 14026940557)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 8486466156383682871372) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 15235416144) (lf 2039929) (lf 2039929))) (node (node (lf 102264984453258) (lf 15436144742) (lf 8560081975002093977638) (lf 102264984453258)) (node (lf 4094074925) (lf 15435874356) (lf 4094074925) (lf 4094074925)) (node (lf 1859683) (lf 1035953265466703962) (lf 1859683) (lf 1859683)) (node (lf 3195157) (lf 990895281510252556) (lf 3195157) (lf 3195157))) (node (node (lf 774711505958748292) (lf 138547391594586) (lf 1044956074325377112) (lf 774711505958748292)) (node (lf 5973286983) (lf 1117010363385823286) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1022407285298987028) (lf 909421) (lf 909421)) (node (lf 3490125) (lf 108861181181966) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 990876590349172756) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1144052852743716988) (lf 3825541159) (lf 3825541159)) (node (lf 5167996995) (lf 126456320278586) (lf 5167996995) (lf 5167996995)) (node (lf 1663147) (lf 1022408384944848918) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 8925904903) (lf 87970996813846) (lf 11476885643)) (node (lf 34637770711055) (lf 1144027563506122782) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 16912449620) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 1022418282294476848) (lf 2007219) (lf 2007219))) (node (node (lf 5704458261) (lf 139646432870407) (lf 7969822190140798730272) (lf 5704458261)) (node (lf 31339772698647) (lf 918829986595913774) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930329) (lf 1035941170838716494) (lf 136904298930329) (lf 136904298930329)) (node (lf 1024123) (lf 5903624713299868942348) (lf 1024123) (lf 1024123))) (node (node (lf 18144022454295) (lf 1117004866700378188) (lf 108863462883376) (lf 18144022454295)) (node (lf 69823216672799) (lf 1080989262411497524) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 9372081021903331885156) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 5903633721598635327502) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3457381) (lf 90169885884436) (lf 1089541)) (node (lf 15637815465) (lf 5637570590) (lf 15637815465) (lf 15637815465)) (node (lf 12248998395249496195084) (lf 963872580610719802) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584210991) (lf 1022420479841370138) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 138546786844677) (lf 104463671476246) (lf 1171471)) (node (lf 105015105904783) (lf 125351037190174) (lf 105015105904783) (lf 105015105904783)) (node (lf 8855446076609772716176) (lf 17046683738) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131061) (lf 120958627897400) (lf 8121131061) (lf 8121131061))) (node (node (lf 117657945956486) (lf 918836587491065914) (lf 108862389141536) (lf 117657945956486)) (node (lf 136351858360472) (lf 918829987132964910) (lf 136351858360472) (lf 136351858360472)) (node (lf 16913244364) (lf 126450683035732) (lf 16913244364) (lf 16913244364)) (node (lf 139104999932092) (lf 7010456379322219577356) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 6509830169) (lf 8926216276) (lf 14765457464) (lf 6509830169)) (node (lf 8338874188302428700867) (lf 13690830902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 1022418279878557708) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375413) (lf 6493974567954688507918) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3441009) (lf 990896381558767636) (lf 1630343)) (node (lf 26941055131685) (lf 12482723870) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 9298239979323086733370) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 1022431475360464928) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214731789) (lf 1144008872278605868) (lf 87971265249306) (lf 2214731789)) (node (lf 97318524526761) (lf 1135039055815114782) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 136355548954736) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 1022425980218163268) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877015) (lf 14362386518) (lf 96768029491236) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 442420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520556769312) (lf 1144050653250650196) (lf 193520556769312) (lf 193520556769312)) (node (lf 3514795) (lf 87970325725196) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 1035945571099918422) (lf 7969930296323065118788) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1035941170838618166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 1022408384407977998) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522875) (lf 6936804512115580141582) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 3187075) (lf 6493947550754970746902) (lf 1384593)) (node (lf 95119232770189) (lf 16107044894) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 117661569302606) (lf 13893198023) (lf 13893198023)) (node (lf 132506722107568) (lf 1044959919126413348) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 7674638256168252850316) (lf 425989) (lf 104463939911706) (lf 7674638256168252850316)) (node (lf 3959840803) (lf 123156845821996) (lf 3959840803) (lf 3959840803)) (node (lf 9076770979996205891734) (lf 1135019264605634636) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 14496325720) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102264984453258) (lf 16644087928) (lf 8560118003799113007142) (lf 102264984453258)) (node (lf 139100906021037) (lf 17046683700) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 1080990361923141722) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 990899679556829196) (lf 3227927) (lf 3227927))) (node (node (lf 1026915284316102788) (lf 1035953267547095140) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047028805) (lf 136347495645238) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 828743701940862996) (lf 909411) (lf 909411)) (node (lf 3440975) (lf 14765113358) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 6125039689778361270292) (lf 1597573)) (node (lf 7046766629) (lf 1080958476085461022) (lf 7046766629) (lf 7046766629)) (node (lf 6107521091) (lf 139650460008506) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 1022431474689376278) (lf 7584194637) (lf 7584194637))) (node (node (lf 3020038157) (lf 245765) (lf 990883187553255446) (lf 3020038157)) (node (lf 91277957943850287122137102) (lf 125351037141022) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353743) (lf 125358687682646) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023603) (lf 1022435874480783408) (lf 2023603) (lf 2023603))) (node (node (lf 83572884127876) (lf 113258757996598) (lf 990895282852429856) (lf 83572884127876)) (node (lf 93696104730988573316399126) (lf 8855274920576303972398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018962432152) (lf 1144027563506221134) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072827) (lf 6936642381429482881036) (lf 2072827) (lf 2072827))) (node (node (lf 34636831121431) (lf 113258623828046) (lf 1044956071641022512) (lf 34636831121431)) (node (lf 139650796044462) (lf 1080990361923141684) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 9372063008604333998182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 7010438366023221690382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3424615) (lf 91269397528596) (lf 565253)) (node (lf 3959791659) (lf 136347495333918) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 963872580879171642) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735119) (lf 1022435873004388378) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723237347941498886) (lf 783720902088310828) (lf 1044956069896192022) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 139646433181726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 136354475212896) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 12348842040) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797335) (lf 1080966172666970117) (lf 990910676015448096) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 9150512897748741242926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114603727) (lf 139646433181780) (lf 17114603727) (lf 17114603727)) (node (lf 14093884496544902529086) (lf 990876589812301836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123156108083344) (lf 126452763508820) (lf 990906279847919676) (lf 123156108083344)) (node (lf 55531042086981) (lf 737334) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 1130511268005314572) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522869) (lf 7674566188674247294990) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3391859) (lf 8560172037099036901396) (lf 598057)) (node (lf 26941055082509) (lf 1008908577555300382) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758551622) (lf 113263388508236) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129454063665) (lf 10738229280) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 11678048302) (lf 990888685379911706) (lf 5436088337)) (node (lf 132503030833321) (lf 1144052852273938462) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104419557713788950) (lf 139654620758136) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798647) (lf 1022435875957178438) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 1106010) (lf 990895283120865316) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 12482723892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 1080981565830021206) (lf 15101304993) (lf 15101304993)) (node (lf 3227913) (lf 7231916387398939181068) (lf 3227913) (lf 3227913))) (node (node (lf 55528357437477) (lf 1144031962022789206) (lf 14765555780) (lf 55528357437477)) (node (lf 127008023109831) (lf 125351037141046) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803273) (lf 1022435872199081998) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 990895281644470286) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646761) (lf 3416479) (lf 7231817313704694988822) (lf 1646761)) (node (lf 103915728511117) (lf 927853678659469342) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714383) (lf 126457662455886) (lf 16040714383) (lf 16040714383)) (node (lf 958515) (lf 1022418281623388198) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 113258623778868) (lf 118757591285786) (lf 10134659219)) (node (lf 102266595197074) (lf 136350985551916) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769431) (lf 9371972922318135263308) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 1802339) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4093911067) (lf 17046683653) (lf 990896382766727206) (lf 4093911067)) (node (lf 138551150198956) (lf 113255738097716) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731139018789) (lf 1135043453861691482) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375389) (lf 118756651761676) (lf 3375389) (lf 3375389))) (node (node (lf 88858040197222780681601030) (lf 1117018059967332359) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 1117018059967332406) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 1022424877485293588) (lf 811083) (lf 811083)) (node (lf 3244369) (lf 6789077440436839301140) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 7010483405318030360596) (lf 1597575)) (node (lf 11342766245) (lf 11677319198) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 9298077849736501100602) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 15234940950) (lf 7315693613) (lf 7315693613))) (node (node (lf 112709673787531) (lf 113258757996574) (lf 6936804516513626652694) (lf 112709673787531)) (node (lf 97318524510351) (lf 138546787287070) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 138552827412566) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 16845766704) (lf 1859795) (lf 1859795))) (node (node (lf 47832447049751) (lf 125353251864630) (lf 104464342564896) (lf 47832447049751)) (node (lf 66524279136309) (lf 117659421818926) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558312547387064346) (lf 9372081009808703979598) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 14020088513050675347516) (lf 990873291277369356) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636696870927) (lf 113258623877198) (lf 103366441533496) (lf 34636696870927)) (node (lf 139650796044462) (lf 1144050653250650164) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 1022398488668962828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359023) (lf 82472901722126) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1613957) (lf 3342697) (lf 7969822183543728963604) (lf 1613957)) (node (lf 12550774955) (lf 112155286749214) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849485) (lf 1026922976333479994) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734831) (lf 1022407286104293408) (lf 17114734831) (lf 17114734831))) (node (node (lf 927820697673220230) (lf 11543830572) (lf 6789122479731647971354) (lf 927820697673220230)) (node (lf 8781505959233624260750) (lf 1144037459110920222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117661905731730) (lf 131956697071716) (lf 117661905731730) (lf 117661905731730)) (node (lf 16712114405) (lf 1022431477239513148) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410069) (lf 13690830853) (lf 127554087092256) (lf 3825410069)) (node (lf 105016045559987) (lf 1144009971320127534) (lf 105016045559987) (lf 105016045559987)) (node (lf 17047486678) (lf 1144039658134208596) (lf 17047486678) (lf 17047486678)) (node (lf 17114783983) (lf 6493974566855176880140) (lf 17114783983) (lf 17114783983))) (node (node (lf 123156108083344) (lf 136348368306260) (lf 14765490236) (lf 123156108083344)) (node (lf 918844288368394372) (lf 16107044918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205487591464) (lf 124809334849548) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522871) (lf 90169483231246) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253511) (lf 3539315) (lf 8560226080294565445652) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 13690830878) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027448523) (lf 123158993305676) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074449) (lf 1022418281489170468) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456911) (lf 963865986829303854) (lf 990893083426488346) (lf 11879456911)) (node (lf 8855234388183685070992) (lf 11543167020) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16577667287) (lf 1026932871938080844) (lf 16577667287) (lf 16577667287)) (node (lf 16712130775) (lf 16845946950) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959676955) (lf 15301640197) (lf 118758262374436) (lf 3959676955)) (node (lf 68723570860085) (lf 14362001460) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890961617) (lf 9150611998930776129622) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195149) (lf 7010591487311040937996) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 126452763508826) (lf 14765572166) (lf 88255274378863047984037892)) (node (lf 8486466157489772093574) (lf 138546787287094) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8855486620552901755048) (lf 1022399588717477908) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 104463134605326) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1812062219) (lf 3539325) (lf 6125039690877872898070) (lf 1812062219)) (node (lf 846773498580123788) (lf 1026932871938015262) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412365) (lf 139651802185806) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 125353251864628) (lf 990883188224344096) (lf 10403111059)) (node (lf 33538661720085) (lf 9371873825534146887724) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 113255738146894) (lf 66526963769369) (lf 66526963769369)) (node (lf 136904835801273) (lf 16846225512) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214764557) (lf 927853682484691020) (lf 14765309990) (lf 2214764557)) (node (lf 34638576148527) (lf 138546787287092) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644005) (lf 9372026976508780085344) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408159) (lf 5682263785514463297550) (lf 3408159) (lf 3408159))) (node (node (lf 783718705347707014) (lf 1080990363466727526) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 1135043453861691446) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 1022435872601735188) (lf 1958115) (lf 1958115)) (node (lf 3473749) (lf 5903651739295679725588) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p32073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x330a922d3330e364cf476485cf1986173c922533d8d221a24380815b0e054916922835f18194ce62a39338a677149c77d53398a563bea99bc05903be4cd63c58754a6671c6c1ba53318a0a1d6602c875910214cbe02c848f264f4c9c3ab532d87e205142a485052657123c994c80f264f21843fb532582b60c92991c60d0c02498403c8049057d27ee4fd89fd00f14c860708078a63f056c03c416d8e3605ae0b6802102d54c76169931b8c860aea98cd1f90d6617ac38e531785ea0bcc95a52c78e32193496353158f9e1f4c40e53138e321b843228744a6231c541c192d8a61f154490ed21d10250c5e36c8316a5cf4b9c3a2480590d22012986c8270fe54c2e0ad822d01da01e2984c7d30f9d4c1e3de883990a620e2948c71507064a42982c3d70b491cde38887370cfa0cd2981c8230a9d4c069118872a5ff01dc17252fd87963b7297dc71b0e5a1a3c1a747eb91061faa94bc56b252d4be636786310e694bde06f80be862f047c18b52f58796164a955c82525554bce116832ea5e3026c1db8432a5df124c23c52c188321122421c81510864b02976c75900b11f0e40f87c2a5d712dc26b52e98c561d42973c697069d4b963158734a5c721142fe48758c860ada3a5c74b10e94a7e38984110c424a7a970c2450c211d4638988252556204c39a87510ce221cc38e52df9106204a955c7130a42147c2f992aa8e771c4439d52dd80e201d40db52db8c6e1cea96cc6d30e7120963878881110a1d443a58873102a4b623a7c74f10494b66290851f0bd619d438e52d781fe04c296ac62b0da61cd2964c4f309ad145631192c90e69144628880750a290b8611782da85bb0b8403782dca5a71904308441f8842107c01652d1a5064b3e38886cf0c621cda2cbc56b0b2d4b362b7864707ae1b942d452cb883249a2393c6b30e4d4b269418722a58f0e4c3a252c5844a087c2c352c38ade15cc10052c18a3a19fc2fe48418ea221042fe52bf8e4a17f4439888310814af6936827b05a6080240dc74f10354aee38892b90e3a484e43987511026220490952b9882a18dc38886710cea1cd4255851ca56f21dc40a52b5883a106c01652b38e6a12ae2558814a56300a40b443ad81220eb4083802ca55f0dbc13d52ad85420b8a955c67b0e694aa62b8857300594a9e36887348fcb214c3f252a58a4a1cba951c6190902103404d8430a54321d443b884ca53f22143a5881511021d44439871d0cea147294ec7110e6d4a6e2b686c10b0d4a0e94188808f4716543d1929990d220da94bc3cb0b2d4a5641c8853100d4a4e2fe881910a62112948c2ed06690a1e2f685fb0cba0a1c22c528f89060a642fd8458a51b047c0d347358e221cd2945c51d08624a1e9438812a5132204943c8830fc14a164099283910621ca3d2c8530f4904ae06180c1004201b4095528183fe1924101527f809a07fc32492408f830c8c02c87c10eb321243ac459b87460f6a152c04d0b360a94100527d807a087c0e381eaa4f703a40df5279809a088415081fe814b00e413b80a481fb03f407d86a4823700ec08d52778aba19b2895c4db09be1a92894d12922560f94898512987ce0fc489452758076054c03c52598b3e0ff492c52738ade16843085271838e07a2937c04f075210641ec526d8442087c13d526b88de0ea41ec51efa3de49ac1ef83dd08c60e8c224526b87ee0fe422451ef88de47ba934c71b047e1842933c64724cb10643085259809a4962931c2a107294986026822300f1045607c8114a4bf0e543268398a4bb03e492dc15302294966101802b07b913a627484e50d49495e0ab81b4a4ab0fe423184aca4a744fc32b9134a4a309dc172524f8e360e62926c56f0e321b84352524b84f2491a924c27b248f00e4052478b90e21e2a3ecc04d0fb1490610f9240a48b173c5b2524382ae06f2920c04d038e080a001c2a100051f66101801500f1000e0268221040900060048003000201641e687530f8f21bc3ec477f8f8e21dc3bf523f8e1e48ec2908337102619dc91ec75110e61c9291dc70f0f8a1f343a8874f10e6206c28f85210cea17ac3925239870a02c40d25237847e0a0413d8355010648d607280a68e9b076c1b3874ca4671c5c360872ca4631c44369838f0e7948be2038078a45b48b439288730ea21f1442a83350bf21a12916c5e90bda1a1419a922b90b221a43e447e381ee04623a6c3b70d6e026c2b4857d105a1d343cc87e304c617ec219522980da144a913c7e70bfa1d3c4235225896613cc26a522391061f12910d2070e6d487e905854aa43b220c41044ab8e962212252c4a500e212aa90dc7110f8e1f343a5874f110a206c39a85f30a41098e3128262a40315a435c861f24014866279854aa42f15b42c252158ede21843b152138e2218dc20a87350cf61472908c7110712057c1b082370671483e2008700a41b059419e520ba3e220820d1c11f0345482635a862306d21c7a903c885240b21dc3e342638136098a901c2eb066948060ed857ca3ff1c4440988150ea21d2c43988850e3a179c39a47f58ec221bc3fa43298bfa221443b8842864f0ca40398326a3fb0bb419d51fb85e6080a8fcc71323ef12d428e51f587460fdc35f83c2a3e71c4c0b28338a3e3220c44041bb8e9e222a0dcc1b900da06ea8f7c3a907c11776036807305c9176e2ed80770bb9) (ReplayFast.packedGroup 6 0xf411f926905020d0c739895b035a39fe85e8f3d02f2405a739c05b00d614d429b894f24d6251408f83cb212939962e386dd106d396e13486109c4340a4703cf4f02f2433a6fcc641092e19b26e2c5c71b6f18f43344a0f896e147a3f8c8530fe1279e4e18f4302f243024e1c17302fe3cb2422c03b007200fc8108f4702f243123e2d23d0f8910a638792d10e3d109e30e86b90ad21c5411c82eb066a1f143e5888310a620a442285790bfa10a42138dba934b1c5411c837f0669267644692ce905f0c043d9c82f10a61eca4c8c37322b125d61bd834e927700e401e893385a608ec13e492f84ba1e6641688690f31239e302866c91af1e943e548cda4561a123d1c6350dae07d43d182968f3f220c3cf48c984163a22462c03f23b1230e32084970ccd2306169837a917f18fc3a248b9807200f4334860504f9210e01e803f228245bc2bb916a906f18f42d348139026220c410854a8e1b1b7c28387008a2b15b428a4601906e21a43f745158d7e173c2c241c1838200e401e88bf0b8e16ac4ba87190e1a1834300871b11ae11ec332827d0a2a124c42188b91182233a45cc61b1182230c95d88c8908715a44f38a0f1276280446689a5046e1b3c318861f082a210c43b87ed106a221422c85950e7a02bc14781f10572239a28ac5c70ad21c64386871b0a2a187445c89e7141e24ec50088cd082208dc31885fd108a214c40c91f7138522e630e85ab0ad21c64386871b0d6222e446248c1807200f446048df90a620ba460ce9f1ce6095c6e2451593262624497899111821b3c31883630a29235e0e08039007e182c22588d6918b24cc4628981138a26dc4d78363046e18c420892be91731ac430d803b007200f401f85690e1a0edc2bc8db71bf23994416886910f21c9412c82ff1171235e01c803f12823ba476a842b1b89203e38c871b054e0e6a3d5ca4f0f0b0e3c5d147618c62164a3abc8610eae0162348c48d0a0b4c9c02c41c1933a1a243489343117e176430087ab0cda25d446b88df1226171c2ba86510dce3ba472d85050dfe1d8403c850b029e05547038e7f1dbe0f940198e2100863aec0a18ee901ae1804336880f049a0b4c3c2802b03820f0c7468e73042a0bf4762c059266a0772746ced51c423aec774860b24fa09d47468dc508960c3c2158bae9d7b20b44348878901f1c6c4074e7f9c0e00cc06b871b07ba00ac1d18ed507d61e14169880f86e6234c76447859c42010c75d814304023a34187820f0f811d8675d81431dd2035c07280df05aa37146ee807d0082203c05a876110de1e1499c81b2901f1c6438d81991cfd141677486890d22244c72d80d70dce1c1477983f1028a152424687f710c2203c2828503099e3af41ee802907463b54263925b1c0d3af626787190c16180476f84d31c42053403c80df08f215124cec6890d224d0c45f85d90c021eac336897511ae237c48985c70ca21b9c2298ee91cb6035c76287051de605142a48ebd1dd23bcc1f884530d361a442678503101e21843fb848f246a267427780df029a01e291ac42507b6166c0128ed5085648d46e24ec59d8a142c03c80df09ba2672762c4530e320f7c4ce80df00f2143c29d496783663b14281491392ce244c3824ecd90161dae437876a9d7b1c642a2491d8a1e01e248bc8391031244e0ab891291bf180430d860b0092013c23c88df0dfe245c4ce891c90af21dc42b8684933b3ba476f84551bb9247634d804b009e1a44277899d1de6134c76f49178096388246fc60b00921804027847900961c6446f8e21122e0c3c75d4917809a3a3246fc91d122e4aec49347ab92ea22fc9a1933b0f55234e4698ae306be2b6a469c36306d22d5a3d5c6910d12234c38286650b8e17642ba86511d3e3bcc46f807924ea04cc0ab814d1c0e396c710803301aa010c76682851d7a080c93e802b1ce60f0c1098ed507da0b2e02c875710c21eac1654ecd8e321c6c10283971d1a3b3418882891619237e7798e9f0d361a44306860100960124026804f1c42377474682b91dbe13bc14584d311bd4cfe406876790e21d9a99dc4a3093e4cea991c3ed0a09234e46984a309321c642a048d38dfe19942ec85592676124c99186010092183402682b900963aec74f8e211bba3a34187828b11a54cf60798122a6471c6403c850b0a7549860a78128a49f128c03c48d7a49e1c6438d88d719b11eee43487baa49f3b3438c924ea48b1ae442cc86910b21a12910c861101d3bfe43787609d8b203c43087869d7b1c6430686010e360e6415b4e7f872e3b3246bc8d7182939ee41c87ca94071b5426a92950b251d7e438875e92cf0564489c0e900f1235e1c18bc2917f25d49a186990d22180434486690cce1c0c99e822d01da22fc489807924c2013c2d388d7140522fe45f8913807a00fc77f8e730aee3b5245fc0ed0d121a44381933d117d235e77f8e8d0b223b7a45fc6010d321a4493085a7045a01e438c870d0e3625ec49589670c621b3c46b82d3264622fc1be823706c6244c910929091af1c644bd871b1256235c1c38397122607d473f4975a6861a6434886010e361a249999245267e173c33486670b0a1c0c11680ed007e01e4930804f0b4e25d449589671cf60d7c4794e7b9d8a39ec2c88ebca6871a4430086890bae199c9a0c4050e014cfe9998ec9267e1c6c606533f86ca)) (q (ReplayFast.packedGroup 6 0x20ca007c849001d1e4e42487928ecb21243b247d390921f723c8c8610f211dbe430876e8f7f1f4c3df47b78fa61eda3cec7d30f391e0e3e987828efb1f4c3be4809904e2022400c82710011f9e41387e68f03209c3c0477b904e1dea428c85325c520fe4298850905b21a443347b190d21ec23fec8690ff91f5e434882c8fa31f443eb483d8fa220fa3fcc7d10ff11f7e3e887de903f207c41e47ad903e1eb23cac81f0f291e3640f878c8fab21c43ea474790de1d1a3c7c86f0f1d1a1642f8684908f2174342475d90b61a123adc8550d0917f642385fc80b31d7402c47558eb601623a9c75500b11d263a98058801f1d240075325876e187435b8433012a0a040e9857c8f9f1f3c3e9888d253920561c48165066e1a0c38883390bf619f42fa929d110a21dc40a8522a5b71c4496d43358e2a0cd219ec71506790cde38a833686771c5419d471d8e1e1c72391c70f0e45148638985208a3b1c4c28e451f8e26147a291c7130a4515ee2b4857a8afb15a42be474d8c4a1d328b4c04f22d145e60279178a28f01248a35261809649821cbc719072d22fe38c88bea5ef012497b48378ade20da0e0c71703814c7611d931c854b0884152527f843e49fa940c04d2501029607280a4a58b15b4962459b809e166a957c23f255d4b5e02592d6a54b1c5c952526b809e49aa938c21f24e1497601d925ca4b3089492c411580760452982c083249507fe02681fe840301341004203809a080a103c04d040d0f7602783dc87c3013c1f043db809e0f6a1ecc04f07b10f7e02783de8e8b1c643a24205809a08120f4c03d03d147ee02691fa86af1c6c1ab40ab807202aa053c039014d07462b981d0875f15c41d7411980760462061c049018516a62b785a88fc700ec3f1412d809604b2098c04b026104be025812e8183012406040bd809202f205fc049017d02a601c80a8815b00e405641178076045a094c04b0251161e2b685868b1715b42c545a78ade169a2d2c56f0b49079e01e81e683df00f40f741eb807a07aa0f6c03d03d90f0601f83c0877f00fc1df43c5807e0f121e1c03f07850f1e01f83c6869f1c6c1a743518e360d421a9c71b06a50d5638d8354a4131c3c90445898ada16222c6c56d0b191cc638b87308e5f1c5c397472d8e2e1cb2395c7170e5511860248460a2871c3c8a150958e1e4252961c04d258547d601f91f4a5a30d8c95fc165247647ca3a3c747001d496e05e808b011a184291ed1810cae45ea8cdd19b232a1bac8c3523599a22cac1618af887570f742b883ab0d4947de352810923ed48ae304824b04921a94907c4bb097a00b2901d119237215248de51f78c12181c04992a88fe700a401084228e7b117c2aa84a683771c4431b84590e7a06ec3f9446181c211848a351d98476038407382b9248209f28bcc45d22d30ea41ed515b8d161a4c3805147811a02fa8a2c049009a0ae28a1c7130e2a31128a0c6bf0ada161c38182291f09431635f85cf0e0142f630f81db04b9425638987111af1424e36f86410ade171c98250918ae618240f5827ca11315a42b58d82a0ab3f7c14591788b0b1afc9078584a09f43640ba8f5c9697410c0b990e08e1718e43188b4a8e131c24343870aa09b24742b2504b9ed6413c0bf911ca06705640df491d8a1a2472810c17302fe3cda80bc14f029a1c127dac50b09dd3e1638093250e053dbe7c2904d08aa412a7a3cfb52112066c8624f43a19a42340cd8fba9e7b006400d81689e5b415487881791edd3ba632084930cd9126632084990cd926763e787d313391f1638787c49dbf47c44144e658ad618d436b81f50b292646358861b0e3f1c3c38f49758ade399202dc05b11e10e5e36d88be80b70e5c49d8973007e145401e8961117a0da40ed8991072e016c4bc88818db64b1a02dc397048a24ec0e0805b1dd2016c033806903820e5c01f851512c224ec45e81db064a24441228065007a01ac8ad91550616451c4ba87d90d1e171c381405b80ce01a44b98397007e14544b0893b117a076c19289110c361ad4032801300b600f403581291dbe22042b78e5f1c1a1f641878e5c9dbf2264009806700b604a4488856900ca005c01e806900d61b7436f89650fb20f744a78631023e424484992310b22222446f857a91030e5c44c8973007e14544b0893b117a24441b4861b0d6a1c3c76f89650c6248c491e88808f37214c3cd4ee98d2e25d276fc6430b8e169c1508dc49dab456482482fd233d3aee01c803f093a1142739c41523f10e5e47883970ade259446a805b00d24b0c033803b007a244419281f51cee37a417e8e5c8e4b05e4711439791e225cc01f851500b6005403481ff1cca39cc392873300ce01a4192805b002a07fc01d803d072e2354494891112ca0e1c0fa8eba8e4b1c944b04ebba2d240cc17e91448e4b244446a896503ea186c02d8069002a07fc35a803d0e4a22f40ed91468e4b0e3436986390e1e00e401e823f05020d6439288731106220439e4e7380d200fc03380650072004400b81c11ce625e436d863f117e06f42ab92770aba14dc16d8451084649a41ca4e73838239cc4bc86db072a22fa390c70f0e413a3611c92029ce7016c034801503fe39944b9803f0a2a019c009803d0382258446a89791222259436d863f117e07d40948e73117a0da40ed837b228539ce44c803b0072) (ReplayFast.packedGroup 6 0xe4c437546f8d7a1c02a36c36f0e5951ae3688738a8d31884391546781fe04b2a32c2e90629518e445887d0e761ce42f394618ce21c72a2fc1b928bb05ac867545b872a1d12a2ac35903a60c22680d45b1036222c680945519a5516ea178c8aa77313c49dc54598da62efaa21c81d10364c244459442a8af026c088818aa8ab51245df545386ba2052a28c1d30af5513e32386e507ae1692a26c4090bc9512e0ed86b90af551261c78848a88f0ba442c544587221ce2a21c3890e76510639c85f50cfa0cf2a1fc56910b14fd696d8c26a7db1acc3904d01a7da30440b2943f1a02147c29c93f4a87f2efc9f68c1102ca0bb41c0881d26120cdc608835d16d14fb69f693f318f214e464d943d896e50960b0851ea7e710540b08520a7db205c4028bbf27da14e429b93f2a7db20743c18817100a2efc63c93ed0a6a322c9fa8c9b02c2047c36c84d928260f2c6678cc711024c4c1be9424a7db2efc29e86e3258e2c9c0b093eca8774f9439654398d7a1c12a1bc23b057550d611d8610a867059419d4d019a0205946198e73184d50c60ed8300a85f0584a16c4b50a3d50ae1db857ca853105431d845aa7e732d464593f31935340628f8521096a10546805427868e1a929f6ccb518f206b49f65425964e326c08f81a7016231e2a11d11f0686433aa06c2ed07025032a10c1f5062d507e20f86108f7f1efc342541da4560d52a0dc5f70a395066311871c8f4702c43d154178dba16a29cac6b527292cd631c8b34a82b18dc9185413823e13d426b54118162069aa07c11f07961362a06c81d10364c2444588670bea48c2a05c6d3102e206c42c888b0bde48c2a04c6e50b4d4c1e36b81f51cca4c1c18954078da64eeaa02c56b0dae2162928c63b24a14fb61c593eca8070daca00c6b50e414ffe058863b0529351e35486b31a8d4ff63ad8872a7f701cc28d52c9823e1b6425992c8a7f34c5429053f7823e4baa9c2c5f927094fd625b84b51a4d4fce08f86d909e64baa9f8c11f0db24baa22cc415016218ec22c53ef835a433a9f6c415016214840d2878310391ede3db8684a7d7106429e53e9844608129f3c5ab0b0d4f96343868f0e8a18141a7486f8c9a091443753e380e206f29f0c15f066d4f7e1a1816aa7bb052c094539189664e429edc6b326a64f66942920ca7af08dc19c53d58c9e18429e9c34307314f4611f834ea79f09141ce450587e60874245c50509154f3636386a927814f2e3a5871ca793186c358871c8117022c06153c7810a491a9ddc4b527754f160ab8078a7871dec0c453c1a3fe14742f585f30e3a4a0c39a53bf8d7621629ddc6b3138647fc28e888527754ef68f8851d277717cc39a53b98b561c029dbc5ab079216929d5c81b0a3d4b1696293ab03fd4ed6941871ea76719242d253b18396079a9d7c11106d613349d6c71f100221f29d5c1c70b0d4d169a2887ca6031c7c9808336a7531f943ff53a79012211a9d2c5250e554e8e0c790aea7434c5440a539fa26a44bc22a8fbca73b08940ff539b90fa1c729ccc1cf03fd4e5e95b851ca72b0dac38f53938d664d4a3e8c3b90fa201629c8c4f509a94e3e360872aa71b21c4376938b8fba218a9c4d139225e134c84745d38e96200a2c2c5d30b090ef61de9216a70f1c441c482eb253a215c44253859036211a9b1c3b726c54e0e04480bca7031d2c432537fa6f21c029bec0ff26f7053409453798462177a9bbc6ab0b5e1bba981c4f313864c0a9bac22d064920ee20a84b7106a20ec95b930d1012148c22d819b09b14dce15d82bd0486080a8fcc4b709ea47e49b8c4d526df201440b47ad8f5a1d529b6c153022d4dae122834ea6d30e243e78814a6cf02240615365a27e44e43759112a5a318749685363a63248329b0d2850e3d4d7e311871ea6bb0edc8eb454f835a05842a749c3a56e1d2c4e1535b824a1dac3a453598d82485a96cc6df00e6142c38492d90e094d5e04492f6a6ab022405f521d8b5613c4384454f8a3e48742a753538c421c729a8c62126864d3e942871ca69b0384060534b8fe220629a4c4f90a954d1e07581b6a68b1d3c2a55343896e4cf6208851ca6773ef40cb8f9ea673089c0f753358d7a1c0a996c22f0bbd4c9e20a851ca633132497ac7fd102d4b9e07f8128a5c71ab427c86ec859b1d543d682cca5b31afc2ef52d1876e15e295ec4f70dd94a2e11785e2a4b7037c0605251846a214291bc3a307b91f060a187c0a45b13d4376520d882247e2143c63b050d47f6389928aa3df1c6c91b51d98e1e48b2848c23725a13ed6024925a9d1b0b448ec4a0f8ada4242501c56b1405270e38793189107013495e45858ada16123d1c56b0f4521de06b932c90e31b5497a486f8e324b9a434c04f23dd219e38a920c8e7b10dc39e48618302270a42fc7151d192176021933c8ec315ac3b0485b8e22283a42ac6df1f69214e0a683248257012c09548498e224b62419c0e524a10ce638a83388af315a42bc45938ad6164a0efc03503bd077601a81dc877700dc1dd43b9806e0ee204ec0310139049602181248247010c09141278086049a090c0430241044e01981128167010405940b7808202da05ac041016907e602281f883ef01140fb41e1806a0782415c71523f90f3e02383ce879b011c1e647398e221ce22cac56b0b29209e43b882a8eb7220c3ad47dd9106))) (q (q (ReplayFast.packedGroup 6 0x39ca8841b38eae06ca3d6c7ad0591564e0ad8079045a564aacbc6930d163774acad0330e09564e114827cab13177c7c2551f81ce129a9a0c5d70ccd47d6349868b080e4d027f3c22903d53efe7228e3f05fa37926eec901248527de16986688f0f0dbc605878702c6057c55649c184620c924dac0f901064aa2484c56d0ade01d403985de920301bc07480e3141d1e1e1b7816b1c791d6640e9309066d168e20a85208b4303b4256458b8c561b1c94e412d808604b47cf45838eb214020e7c1cf05ed138e90b927c865b0e8c1e1412d808e3f9c27584e3008a3f140238fe724b23fc42c58feb0b0601d403b83f7025a3f8c01380f704063e2c2d084c713821bac1968fd48b07162c7f580471fce01147e292591fe204c427180471fce00a401380f707ba3e2c2d084e3008a3f14a8f8fd50dd6270448484c705fa3f8c7df8583078516860238fe7008a3f142d0868723ea1afcac48fe31f7e131c2bb89b48b17011c7f380451f8a49647f884e3029e0fec096851701ee47d437e86bf1f163f8c7ea927d1f7e0bf42bb890089c701147e280471fce37746ed858b029e138c1fd812d005204042d183dc8b17162c02384eb1fcd162e0228fc5008e3f9c2c585a313ed06ce3c381b293ef376c6ee89cd820204c22c5cfeb008a3f140238fe7246e3f8cac9924124b23efc2c58ff10aee26d44e684f513ed564e92c9593029a1c22ac9c12d24b2009c38495918446080aac7c0f7029204b2ac6c1c703cd562e0729246ab1307ac93e822b0b4d561e2d4939d0b4956162c6822b242d560e0aa8114aa7b1aaca9e558181ca03b4225557f8cc61842abec0e9206555ee25b8522aaf31b4c94e555f92ea3714aba82212abd55de35e946caaeb18f42e38666a7831b4425b93c0aae74ed439a5571893a199a438c56b10e155be38e9285264d55b69c086ecaad7522c40b539b903618549cd5569804e07faa8bc2172a2d4e36316856b0b664e32ab3c14d025d55963ee8872aac716dc37652678ade499aa9dd53b0af5558611382da8f5308fc1ce834e8ebf1d7c3d4555f81da0b6aaaed29d0bea0cd2260c7b1105a216418184c10de1556e216847b0ccd55662e1863d0ccd555e4208796aaab237c40c55538af210b43f3c7e71061554611581eeaa9f100c1e3554d85d21d6aaa5d36d0e095526993881b10fa1c8a26bc6770ce219d435387bb100a0c5426b9547863213c438255458c56185c2428658aa8708dc19a554189224b02a9ad53511112136413884c90db21b4443553f8b6e15eca9d86eeaa7b16dc2bc553b904e2192a28c8df28a154e60ac9346aa6f47c494e5535907e196aa99c6b30e394e662e693990b5154c62ec805b00f11bd637c86f50d49040e096810182060404352552f8102036c92380a729d202f4a96c4190c9e50d2a95c0dd036954a6263952781e6044aa92c6030895505e2ef94170bc9548e21f8610aa430bcc1248354aa3f0534111832a8f1f1e3c0fb82850179547632f86108eeb1f7c3ba551b80da029aa8cc2fd098e2deaa8bc045006a070c2da81f90f1e1e243a485b903bd545603b80750649544e07684ae8a3301b428c5511888a12baa87c0e709595436a7e84aea8ff01cca3f400b8242002c0fb550b87fa0f7a99bc603089916d601a85b50b5a4cdaa84c07700de12b2a83c6ff0bc5541607f9260aa07038c819550180ee0b8aa7fc60f04f553f621c8610a9f7085401a804302724bb2082c10501060d1c0b7475d90721d72a7cc1050d49072e0e581eaa9ef087c0ff54f58b021792a79c4cf0a2553c62c083c2a9df020c05354ed874648dc2e283c2a9d713741ec54e98102036c05f4737a3e2488c39b54e78e2a1a0442887cb11121cda340c6790d02539694e92070669538e04280e7014d538611381eaa92f107ca4b54df81d2490aa6ec195026e01fc07a87630ede048aa6dc3f10a92035c34854d996da2be41ad8c1490db20b43774809901221b25bec6b70d721aac5be54d784e2491aa6ac5e72539534e3ad8862a9a30bb48ec54cf8cfa0cd2a66c0cb0192441aa65c153065d01fe03f80b4a993035c0668faea05700cc01b80352055531e158839c9dcb0fc477254c5854e0e72a61ced71d0e164477654c181be0a9c4078fb4a97f1e343aa45c18eaa207c2e054bd80ea01dc19654b980de52e2a5dc4b7096634da5cfd4bb173e1aec6a754bb8d5a1abc5c053af8d6a4ebaa5cc06d065952de03a832ca46f0fdc91b54b5905a221a91cc1c303b9482e13a81e895c70d741b38ae28eff0e1411c92390efe0ce22a8c73b24161542a59cc6508fe31e29e7c355279e0d42a58c36d0c461c8aa57c23f294e51b2a56c119047e528aa55c155023552a611f8352a7c705649f18512a94f1a3c1aa54a588aa13620c6c09b0319528e17a8354a943080c15c549f89e6044425984caa93b038c056549b829604baa4cc0dd0181525e3238610a92b020c0b45493811205a2a48c0db0159523e31c929c9f67066c7d9548d82220c0aa45c2e928094e9e2b593a69a033404654548987260914963869706ad521e3548720a6bf0db49af54858966504a9afc6b326bd520e1a883530d2e18143a2542b8c3a50aaa40c46f09dd51fe03682e2a8fb09141ab547b882210caa3cc111099951de96f8776a8eb1b1c39c547391165122a38c107097f12fc012816890df) (ReplayFast.packedGroup 6 0x4aa2a6ec0c929b957be71b85491c6957ae30495ea8f571eac60b8bc51d470e0453a47ab8f560e0c1c48a3c9be737cc72f8ea305fe37c2af6c0c91ba957ae14095db04fd57a66f281411ca134ee2d98d3aa97f15b42b78cc1197e33e62d98cbc971f16b467c4b8d8ada15bc5c68b910b662e3a464d4bf119239ba91cc2ff2471579e0a2813d1bfd579606d80810179578e71781751b61578601e80390501577e304856d0ae657760f5827aabb715b42b994e0abb3055428d55d788020f0aaeac56d0ae234a2ae9c16318252e6e0a881be97332e6c5cc55d1861e2d426f9d5d11be60be46f355d185f60bf473055bd888a029aa5fc217042239720f0d4bf03c13b160e18ec4ab7756ec0c081771bc556ee6f981731c5d56c606780d71b7534a622383c49a47348c69455a99d3636c40bf8df29d37060474d5597803201740534dcf808a01046e75323a4da080a74dc1831b3d39d673a8e9b041a3a2273ac21b042239d21d9c3fb2b7506be6ff85491bf9003e00781af0d16154c39541d99c9e05cc71a400faba256c40d7854706de1a4c34593a52b4e565c37387011cb2003c70241d58cca4de2086cdfb09a6377a007c00f1de101ee0bf8da6801f56a403d87872b4e15b42b883c5205653bc769856d098e003c6418c0502c6389203dc5ff0ada15bc03895bd2b864de2007c13d07da131c99194b718b2252c643881103b2075408683b325da003c062807b014d565eae88e592b6252e40d795a70d164e94702817f2b2e53bc6e14e998cae3a62ad8d5b12ba306bc34585570e55573e0a8811aab9b0cdc0c395cb8ef61f32ae4c5ad199d350669e85ad1a8157160918ecd0a0156c6ad88eb8ab8303e408c55b98b5a3322ad8c1af1cb256c42b685710d164e9470283c502fe3b4c6e194b704f20bf47384b9b8b5a2e6aad8d5b11cb156ce08a805f136956c60d7868b274a046c08c806d004203e40538e3d02ea370aa5bcb5d16ca0edc5ac4fe787fe56fa6fbc56d0ade08c4a5b85e08f0f15b42b98fe6884f488c3d741af884e1e1c0d7856d0ade32c465985af1df9109e3c381af0dce0dbc1ac86930bfe181c2b6856f0b56176c6fb85e1080e100c336827705a6112c213874506fa32c45b18cb31816317cadc8b22884f15b42b78cb116c632cc6058cbb18be2c8c3188387084d37dead786092a2208bc13e807300ee06bc373856f0ada176c3c385ff2b7e19b42228cb116c6321408d8df718bd4fee18f8bb89da30084053481f9c5a389417e8de28f0f06bc373856d0ade207c76884050f0e4fec2f04e4b8aee392a6eec13702451e1e7688ddd035e52ac72c8efd0bfe1e1c33482771c0a56a60bf8dc29c2b011c0218e14859b03541664ed1903e06bc3738ed100ea01dc203832f2a35564e0538fbf8042045a768c1af1da213e47784ed1903e06bc7688fbf1dfa17fcac94fbf80e6046c6ee881f2b7a18243459511046208bc3958e0504fa2d7422280a71f7e020cacbc1731c79564e3c382d70cd13b462b8856d07861b9c2b7857303d61784ac98ed11cd63bb42bb8c86ab2715bc2b686e70bc213dca8d832f029a240477e8d238ada15bc69285af1a45377640f95bd035e1b9c2b6856f1bba564a480c6930d3e15bc2b884ef08c60f6a40fc1af0dce15b42b7881f1bba56a44809593a06606fc03a80730bc2546e77e8ef10dd63ae240fc1af0dce56dc40f86e70ade15b42ed87871df9207e2ff856d0ade199c33682d7081217823c3c7870ada15bc66385af197d1e1e2b6856f0b6616dc65e41b1835a29ba0d7c7872b625704acb81af103e56c4ae0959706de06c401c803b2b91283e19d88f38bf6148a0d8c7872b5e5704ad89597035e06c434586930e0a52ac70288f31cb2283c5ae55118ada15cc11581ea941f15b42b7817f02e6283ca8885df045639c417e8eb8aa2317fc2b685730bb219b40f582771ce20bf46d74a0f8ada15cca8885d90cca07ac5078445014e020c71682fd1c495446304856d0ade177c9969511045609f2479d5af0d1656c434987872b82565c0d781b10e0a52ac4798e04a47b4bd426548f3ab621e1cae09597022239640d68a2a836306c400d805f11e6045c7028111129906c611886ff00f249d40d88e0492c73b4c2638ef0836306c472c45b588d653a20d8c17f02e656dc6e18e3d088a020ca8d41afab6256bcae095970f0e1a4c2ff86090ada15bc345824d0e061c04ae2807700c201a41048223045a08a4ad995bf2b26544472c8e711da63bf42bb8963197e32f40d781b10b6a070c91e8e749bef04441db8df6ab9324a4009801102de254c0b18e231bc605fc6d155c7896e147aae2d5b10d261a2c7c255c180ca2404ae08e58ab870b6433655c18f0e56bc03289012b7a56dca558e0502fe370c0518528ab7f15b42b883c2ab7b019403780e701da283a40fd1f5081256da3aac81f0ea956ee2b7857109ba0f72acbd5a92b2d56e631a8426ab6f3bc477385491cb156d622083ff078156c6ad88786ab670b5c1188668ab6306e472c81ad14e156be345872aab5b0c3c70549b5807626d2ad5ce6f1c060bf475a55a980ca019c0df55a782a6046aad2c2fd1cd9568e1ff80e7088612baad0c885240a0cdaacfc56d0ade018c03085de933b0e1c4ce885eab3b36fc0bf8e00ab3724243834ea99cbe15dc7544ddd9bba055c03281beab33)) (q (ReplayFast.packedGroup 6 0x213432c5687ad0e5b9ab84d2df0a455c1e0b990deae0b1f2429185f710b15c0e86f95c120812ade0b18ab6ae031b5442c56ff8c8a1b842d356fd89ea132ab7dc715102e207442c93090bf20cf2260c6ad098120ee1e5883b10e10a0e01e803905055be60f885a6adeb0094b7a56f788321132b7ac02902e15bcea7c8170a88f1b34a2356f1a972495a130c09b0c4a098280fc07300da0b6a7a2d01f02f23d12b77d0471ece05fc88b56ed830a445a6ccc4b5082a148a6c8c61924a1361e6cc8d870b5e3642b75c5b71b295ba621e8610a8fb0e4ca3e47b98ad61b5c0fa87b8adcf12d4b7156e5a1be44440ba8f62aa7f184ca9f56e38822148aaf5d5ff014d0a06af5808305015b8607280acadbf180c22456dd8d6e184c2db84b5076e10442bc95550a455b6e317865aadb31714b6bc6dd0b4d42a67eb9117032a42a2b5ad6af2d6a0efa958c02525615b561d283beada701643fc84888b0f1afc2e28586ada301c403a81b4ad9f1b2c27a86f0ad9b16ac0e98586ad97410486f81791ec5479e27a91e6ad93039cb2456c78bba5b1607481b49d6708bc1724eaf9d663abc3ad4d858b663612b61c64903fa0744aa885a6ad8353e40b456bf896a148ab5ed5870c060ebab5dc0ed05c95ae60888b9ca5ef0adc97b82bead6f0bccb4e8356ab0b56142f19216ad6b5abc03b840303ce161ab59c633079620ec2cb56b18e2612d442b538d8d5a4e32b57c58d2b0a079ab56c8390b2d4e5e95384b7272e2212b55c81b0a4154d604180aaa8a316dc35586132a6a162c160888928a209eab54c1f506260a4cb53c7a50f792f7636386d317b94aae0b092aaaa435a74a9056a58d561ac46a655358c56184c2c585b72a695a8e36d8744ad4316bc732569f87fa0f623c0c63901621e0494e54e18502538413f569d8046009c0b45557858608d4aab8260a5f708fc97d4b7196f210445b8569b86d208d41619209217a1e7443f53b5a76a4a72927c4a1249d550e175835d27c10d6e175835b2a8534ee2db8d3aad330c7c36686eeaa1b039ca8655318bae54c2a4bc56f292d507638d941c8ba3182c2e853998d2e4e62a6dc14529b547e636591f8a8271b64a09540b8e22502a915c71b24550eae02783aaa3fb10448fe56938da65a4a28cc19b0a31591e36396468d0317bc34054858db252129b1c6b726c54b6603a92d8ad230bb4b48568f8c8a5a3aabcc62b2af148e61059238aa5304eca9455078462541aa76c40329d94dde3649376acff0394b3f569788d64d32b36c22b2cd916661fe8598abe71564af954f5845653d2ac6c4032b1958ae112962aaa7b184ca9e48718c6621c2a57c36f295d482e113920aa99b0334a6654c981b2532242ec13510b91d863678760906708b441943b981020ee21fbc151022904b6020812c865b0fdc1965695880256fa8bcc3f922f149fe0e3927e8b370fdc2cd5271807a49c2b49c3830f9e4a42b48c23707060cd2b47c6e12b0d1746a7c809102e10ef62e883bcad1b058c290568b8b9e145431e961b0b495a262e195590882485ab43d31506755a1629084ab25395a0e2f385ed29c95a06204851aa63f08b498f567f844e09d4172567d845e17923dcc8570f720c4ab3dc0e7015959e61fc846307bd59de03b807105b6190c1725675842215dc0e181deace71afc2c3567181c211ac9aa566f8c9e11e2b36c58103d559ae0729648acd3037c9c147f58fea1222b33c0e7088a53bab32c01f0785598e1578610a45f08bc917408f8122023c30845998b3211941ed54f7838e53da932c64124c9598631084110859597e37188beacbb0994b2dc0df1f695966206842cacaf4a8432e56558d7a4e929fed39505d24ff2b29c68d0d2a1c12b16c3f907b51f6e0a881b48a331f6c07a962c857b01c428c42b5857a181415a4bf397a614dc5f95651a626177a2bec87b11be15f23c0c7810349593e06e93548f031e04445564d86ba0cdab25c0e32c93020c923538d8daa13d49c656478d5255ca501c3cb0b5a280a976c3cb0b5e280a408d2ed1022140a5c2c6eb05fa2e12a7cc10729f159161378610801b00340ef564380e601bc0da5641a9fa029a1fdc3fb00f158fe23a94e8ac7b055c192563b8a8e06e2b1cc557037156f607395bcac6f11ac07080beac6b156c0dc41b78ac206dab19c467017d58c62b081590a3558be3ba83ceac5b4854090562b8b3e080ab14c4030785589e1fe83dcac4b485c0f55623888e029ab10c15b0dfe102428b561f81c6029ab0ec0e3248d586e1d183f7077d58661188078ac2f1f0c3b9561584460c92b09c07d018e02d2b08c5cf0cd1583e1fd83d8ac1b020406d80a6ac17020c92456098026006c03c56078022006403c560580da01c428d560382024982b00c3a5078153ae202846329d557fe04280870c2157ce202814f2be556362c083c0a9e3100ca78421f843e56323edc19b00fd0ee606d9246855700e40718078853f0f8c1d083cd07721f543ed4265853e0aac308425b84b617b413254f5880653d2afec557036d57ee2389146abf3055408b522980e248a2afbc47526a906ce06a81b2a45f03b4917486190c23c340bb8f16abeb1b040f5400f8d16003c39655e3abc6060c0bb8da2abd709ec14080e5014d5776304856d0ae657ac053806f01ca577241ac4d31c39209e4138834abe7138428955f18112) (q (ReplayFast.packedGroup 6 0xae29e1d3c30f99099e1338610ae8b05f47a7571b893a19ba3aec56b0eba3992b82c569076e5c6ab7dc23f04fd5b3e4798bb8a38f02c4a1448f3a38e23cc53496cf0dce328cb7d8cb124660d0c5b18327063e058487056fb994629a4b7d971919295bee2b48ca32e0a14e463984b50e261ab45b197451ce5519618f9464ad9f5b3c65d96fb06b232e43568ca32f061c82be1c23f05b55bee65c852b2df55e0e534887910e6201496f88cd1ce65e0c64a56cf99721b34b675719896a1b3427a92eaae0b328c65d8a69096a1b348e3837d0e72221495b9424adf71b9c5b18327063e0dac8ce48f38d9a471c1be86ad18161c5417688f306b2328c25a81632df65c14b8c48f3af86302c17687150d9a471c1be86ad246632c42b48ca3096a23cabe1cc0b238e0df43568cb906ca534425a8ca2a76b5a0c9da5447896a511a948c8730bea488c948579588325e52be0c16121f14beeb7d970525f50f4e35683d2af7f08e419a57bd8c9e5d32b66c6ad063e0444b4c96cd06095eee0b18aacaa6f0c7c9fbc11106ba0c0a466c6cd09ea4fda3e2c2ed0e26233219ac7c50669511ea2385e90bde54dc38e56f98c8a1b84b7c57b98f620c0226ac63d09a95dbe0b0976f0e695ede9af81612f015bf635696fcaf6b185438e57b38bee4b7cb5f57b1a56e12d429185f72d610f4e18f82e906d652321d7c3d3075d5ebe01f8039089d5d0627a86ad2e815eb61c0954284b30964a3d4681863e0e0c17686c70e2a55743409728ad230d84b4857ab8d0e22fa9b7c1110eb64dba8fcc41523f120aeb95882aad5b5ab440357a9ac1a09f2bd1c36523b14dce15a822526e54f2e9e5886491e7058c42c96fb0f9223ca97dc16311e723cc19e51c7af46471c5dc86ad0dce328c25a8b63064e0c7c17481112f521ebc181835906ce4bec57757a9863e1c4c75b954ca6df1ebc18152eb823e0584975936f0a3d5e8ebd18c0aaf4f089410257a583ea5c9abd1cbb90d9a1ab45348ca32f430e041768715096a23360b2979f0a46219e2fd85f7119a219a8e3ccb917721b348e38cbb2d9f4eec65154478e1e215c42c888510f253528e3d447192a2ee465c8ca31386200c36684f525d6219437385112d9e0c348e3544799721c3c5dc86ad0a7231cc65184b51ce6205c40d887d0e3a17a4a238b62af3f0e0417681652df54a9e2d9859290b71b1c97244ab90b612ac953579d89965e6e3758308af3318ac95357778e261cd4443977711095e5e2b785db1df91e6630982c328961e6485e561f8106587aba0c75b0ff6218cba047b383b6512c3d98306af2b1904249973d065a1122ad0c6372b41109e175823703b60cec2138306ab97057c90895cb031553961c3863904725392bc9c08f02cd56860af83892b424a72bc8c88b28895e3e42c978d902e147297ac4cb25ea1472bc5c0af057d5e2623d866eae5f1054b9757878e8a192c29e4847896a044435682eb02c60d7442385230bf617dc466833aa38f14ac8e354d5a9aa1c72bc2c6370e69165e31885969af716dc6bd484785d61ab440b881d10361ff43d8930909960c0c19d86e90bf2211a9dbc3650e41135636584f50966201441684d5276e48b2bc1c53918e547e61e591f8af034a14a165433a44650caa0ec0dd017d4416b3d96e10cd9426e37186a49f8f441484d81951f8d4ace372941c8e8f4acc90642f18b86513a177c2f105de1d1c3c481dcaab718741db84110c7e483440c88df0fca556c968577faa9e0f1c1ff8666aab716acaad577d89ea47a2bbdc3c72ef341a48f484c723ad5dde42c941ba56e506a342c7110d095cf6249973d2ebd5dd689c90b5031e43daa9bd53710e55dce0889028aee312ac993555d8f925572342c6810d0a2164984955d910e5572340c5f90d015dbe255942cac8f18acb23576d8c864b82bb5d1bd2366131c824409d80fa031c04e54358c8650d2bb4c7190c9a4b82a80c0712a015d9e89e906902fe3de2bb2c4c110f14d3e9a78e728eff057c3bf576382be433ab9dd73b06ad5d861a48610aebf124cb7b575d8dc220dabadcfdd215a065488e575989265d5e20c844aaeab0ffc1e3575382ca5b9a9f3c1d30d824f9ab79c08f2de53c9e0c28f26aea30dbc9e8479d8f3a2072b86d68108125c329b5c39326d55536366954cae9f19142d2574d801e50d2ba5c401078d489e9139658ae931b042c65747807e00f42c65363896a4d8a61fc3b7187d5d16a2388169d5f0ba475756fd89665bf2ba1c42b1ecd5d069169733ae661322b9fc64307395cf61dc8478a3b30bb435991d8ae7708fc1bd51d9896647621ddc57707755ce635f96aea94b047c36c94a5034d5cde0bc8f4cae6b0edcb2c490d82222432b99c5ab0762485ab98c6dd0b495cbe31d8850a3b31b648ec572d82c63662b95c17309951e4e026804f0b5107de0fb87930ee1534636694d0ae531b3417484c0ae4f18a42d986c90b295c96019803709995c062b597009da301b4768572381fa0462329c3b70d6e15a4208861711be1f9442892d10ca610b2b90c4c7226d536e20694daae3f18f4335571d8fce51eab8dc4c91002211a916c6ad24595c6629185fb06715b3e35696ceae2f020c0b7571587861142b89c1632dcd283e96f9223141d5c463be8186a45b1b2c916570f80ea5c3603985e4a8ef5b9ca3b818aae17184c2db8658909b) (ReplayFast.packedGroup 6 0x20643f894288b2f011c0228596ad6319343a255658c2a5c9cab2871c9a83120c739934b08b121b6363886d10b534ee69d8d40ac33322c64385b71919362e2d985ad1b15312e6259363183d1d5603a80730bbe1c222c2c6bf0b09094e12984328b0b18fc36d85848b7f1d542df54ada41a55549c5530b83323fba2c2c5cf2c2243142c2866726161c0a0b8c08902e14f2e0b590f8a72f101cb0c52b38c564e5a91ec625013647f239ac6c70e6947be1db9058a33b39cc08884b52479215e17486bb10ad2e9e33a871c974b2e9c5d24ec58442073414d81fe974f513c5d34eb78d5a18549e5922c8f231fc422d476f84163b12005c76f0f22002a757c2772cd53a8609781290dbe040272bc6bd0e5537be8939139098e40a23b4c2f506ad044e3b4811292f74b441db971c8eb710642498448860b0c14648875b2a0e305c37383271cae2dbc8ce811106ce5c0c8208afb02ba52b2182ccaf19220c14650971914e90c1664883050f6b04445b74305995e1ed464884b50e261d6c3568eb719b225e4a838c170d9a1b9c1938e5716de0ba41b38afb12f65ac4aa688650f5e1fec18284cb099a074c27c8cbb0a4a31ac8f783b70d1e5b34662497b92f625e42b4856b1bde331466681192b8203ec36092b28f6b324465784b50e261d6c35686e70f6a1fec72b832716de3a84aa647b5992212d43ad86ad1d6e336426584cd09f232ec2928c6b076e48cc662475b99221ab475b8cd92a0e305c38d86cd0dce0d641938e5716de0ba4088948d0f5e1ed44008caf0e2612d43ad96fd1d5e15ac2b38def19421ca466686e52e455bb6010806d022d5ade0fa8cccad4b4b7c290482f86ce20ba757c6cd0dce0c9c72b8eaf16dd5a1ebdc8878ad07124c3208666a7ab09149ea5571896e4c9a75bc6a90e1e1b9c1938e5716de0dac75b872110f25ca4648550783be132464854d18c8608ec16997a90571512e2088850a8570d7c5b754138ada5e5aa02c71b2ed90eee1f783baa7fb05fcb7653b784925ada9c5c6b72855165e3678596a70b1c5cba652d18d6e4b429a4c6b72d494c4630f944aa5f71024a83521b8d6a4ff28afc06f0bc920be30f944b03b620ba6c4c5af1b113bde30e96589ddf0d741b08adc9cf7269473d97a494f70d745b74a1394f62abc3a68a129d471c540b19713270a5a1a72bc31f16dd23ce370974e90b312742268451266e106cb1495709057127433645f9902e207442c93090bf20cea3c6c5ab287d13269a484c9096612d464944c9a6921b3437382ed09921e34479851109f23bbc356871510b221e49db478d89921ab436682ed0e2a4edc43c88730ffa2164a0292230bf23bdc3c684f51dde15844158e568f1b1ab42648ea326921b34176938b06ca53441be93131aa913262648ea326921b3437382ed0f1a23cc28884f91ddd1e362b5878d09ea3bbc2a98ef68f1b3264989837d25f6324a264c6ad0d9a0bb438a88570eb621943d793110de20c7cb4184c916da5c2c5b244c9ad061c5436682ed0d5a215c4328ea30eb61ebc98886ed0b561bc418f87fb09924d2437385750f1a16bc2bb970511e61444a09915f24362d9c93e975cae0b1ab4b8285ab16d22d64b99c63f2ae1504e38a86cd05da1ab442b8803282629cab41c2ed0d5a1c54366875b0f5e4d24b415311a69213d4b41521b8d5a1b34176871510ae219498886c109f21ab442b921aae171b04ba0482b86ca20aab2cc3b72cb15a662e18588a44f1034913565988fe5962b48c8230a954d269a483312d2223cc0b581b914ce06b4bb153498d9a3a8c9a486e305da4bec1be88bea6935a444798ea30d9a1ab425a87c505da058cbd888230a7229bc9a48a60ad2314d475154d385da0e049f0543f8c5a120c32c4ea383be3a8c657534989064d22751c1df0d9a0bb475192faa717058c25a8715276e21e443997b310b14b8e9c592e2a7cf2da458482c315b54ed618f8b08a6231b34378831f16d255745b247c587021f124d2c2ed1349486e3ad88650ff65ccc971478d8ad2534caae41f98c5a120cb8541dfa622077c44292050d9a0e0c176969124362bb20efc78d03f2077c353872c83bf077c44393e70f621b341768715276a50fa9f3c1df0f1a0e0c36682ed25f64f9a0efc24d16ba221c41687bb07061b34176831f03bd4f9e9f38b608f1b5a641b2878cad330e0c36682ed191e4bec65641dfad320c54189821103bd27de32189f6ab8b190423c54d589061972a0fc4850c2e19723afc75f05911a1643288630e9647c4a6a44d18c82507a180c13b2b89077e443882d0de2221490287b106ba550ca7283010d0a0c0c0ef84d10ee62172b26c1632c995a16301844eaac71abcb4c521b82c6486cb4252fb82c64beaaaec6ab2ac54f9e1c186cd05da0c7c357835d2aba1ec4416830127ce5a6266dc483090a336abdec7172f794bee38a86ad096a4beabb8d7712a6d5a1619e85f50bf65a12be4d2b70a414dde327943683bf070c0ef52918476190c16982b68f2b190c15c478d8d9a1aa4948468185a637e20fcc3830e661b9c1988681063e0c9c1cc91a283bf1e543c681f926ee077a340c68116b95f1e0b196e28d031ab41ac83830d9a0bb43428681096a2d82be2c5f525395a0e9da8b5ea87f2d845b284b5287d54de31b929ca76b1ab41769536a5230bb41c196830e3e4a449da57838476))))) (q (q (q (ReplayFast.packedGroup 6 0x19a43969515045a03b497982032c12581c02d802d07f6281c740ce8b0b223b726f4cd451b2e334a6a2c1d51df92f8677e8ed30aee39c259fd7cb19ad075611881d512120c924eccc17285633624d4c6b72e090f067488e9685ab112c29741d59bee1bfc1e081d505aa1a4c2ff86070d3e15bc0258049009e281c23c84ef13524bf44ec42d58ade15cc118820305aa3a2a493c42b1b510b5649382d50ada37dc37f85712c52258c64842d5878237dc2eb823124ea0b5459649278ade23aeb5b8bc4878337dc2eb94df0dfe15bc2b98231040617fc2b685710cda20ac6fc84a3078260c4a6888eb24ea249c59f8d4503ea2f826a2c56d0ae237dc2eb94df0bfe20ac1e082310cda128c2b7857304061bfc6fc983129a223ac93a89631a892cfe2b685711bee175ca6f85ff10560f04118866d094615bc2b982030dfe37e4c1894d111d649d459f49279d0e3a046f484c7192123ae2b7804b124e281c475890103ea27647438e0f09a63a0aa68d4df0bfe20ac118866d094618242b7857304060adc15c8df92a225344c2983990c121a849aa8354b0a71a2c1bd85550e55537ea6f8cba83ab15b42b7840703a9537ec2986090bfe15bc2b982310406615ca6f8665057203846fb85d70dfe611c480846b0a85611e0a6960926f5537ec2b8df70dfe56dca6f9846b0af15bc2b69855aa2a4de21bfcc1706fe2f12c29c5710ada58a46fb86ff0ade15cc1188203064a054c745985530a62cfe4b18b3eb0ab37dc37f85710ada58a45f0c96317c1614e2b796b6b0a3581c92347258e4a613e0bf81751bc5613611797f6b09706b453a584980e2126c05358478bfe19b2b82c61b2e09258e4b18e04b08b03ac336584383d609f2c20c28b1c811c963928de49d4b01a403282da9cc7398c75282fd1be960fe349868b0e0960f622183c0b07739742bb8e80ab4b35142d78d4e9c97392c71f54179c0256947584ef58812505a748cded098e3a4274cce991de960e60ed8afab06f39c474e82571b853ae67388eb905fa3812c1ac56d0ade60ce038806f0bbd60c62b785712fa136162b78d849b2f15b42b78cc50b5a33326c6cb2d05862bea6c2cd850b6e16b46cb4d858ada15bc6c28d8cb05f195c74e582d8ada15cc139822703d160ae22683c4b0531c14204932cabe303fcaf858278812177a6e9c56f0ae2114c05883cb07c2374a8abc2fb05fa455ac12d6052d7310142564d4bad72352a3ccc2350f31608e20397f68f6b1ed464858218a0e51bac0fcba102223542c0ec6050cd1606e828903d051a3e2ac0cc411082a315a990c4052641605e30a92bab02b02540c552858a3e4a149f6581396420b0c5765811a27a47a42a491e4ae775cec1a8580f8dfa44aac06cdc31c0a05fc72c5691ad223de29e6c4b72799602e2eb85d900f15a4689e817f02ea41a408a90f8a6a74d4cb485809a5f2303a9a9d2b70e964cf433a9352a5df1904027804908324bba6c8cd911031601e31b8734b00b0f2c60758038c8a1b843c957318c82117c33349a38b8e5cc24d0c9a3134200b2962c6bf0b8a4b12c00d2cb0a615ffe1328fb48f030e443c049499292253403c43fb809e0feabd7c60f2f5d4f0e1b0809b27864f5ab53c3172d4e0a62b26c2eb2c994f5e1b093d6af1707c4bc557fd922e47cabfdc14d28cd5fe68d89047098e46ea14bc4110a410a4614b85f50521269631a89a4a6df1c4c25a86bb26dd4ffeb2c8888a77f0fe41ee52978da24a728f9c6d5252d45ce25a93be91af08e49ff88d723e521fe984887f0e4510d611c9172885f10d42f5842eafef15bc2b685e0afeb185438f57f38ad2187420685fcafe316a42d383a92d3d26961bf89a503ea235c14942f385e609241ab57efabfe0292bf6d01f02353d7e7af81752219427e85581951fb13f3e7e78195213d5fae96f91f10a42147c2f9867b25394a5e3199296aae71b3cab957e98d76044418354a382325704a5157e78c424e52a39c81b28e55f96041802cafc7132451e56a194a6132452252c58dc2191496285a6a5db18cc97652e38d9a16bc97196a0afc316dc2d78cc6afbf5f7c5df57ddafba301abefc4c918215f762648bb4948f29542648a46987730ec5f44c4f97fa132462757db8a6a327a61dc4c918751dbe022876eafb318fc33357d78a7231b2beac4b702ca148abe9c53718d94af636592bca85302c4a148e72afa30ff41ed54b58ad252d23f3c61d0fce4b42be7c4370ccd5f36135958aaf4b5e9496844a78cce19a407684a6a7231b2c9c857cb860a2f12bdcd3551fdd5ece2648bae961f0e3c58757b1871e2f22bcbc3872f2d5ea61c78bb6af4b3af49c95797871a2e8a9ded2df27795e0627c96ceacb3237c96854b58c3e4942170c0e505c14626363885b296a55723f3c7e72cb115360c384c70a9945ce1c283389faf46247eb828b22e55bee0b594ef2df5094e2fd8252a99f1cec39c85f5299d5db61db9226aec74d84739523f86ca48fabaec6d92f41133625a83b709995c7620884b50c3a0edc3888569295a48349b18819102e237c3f288510ffa4b44219842d0c62133410b83f301a605042df538b876e5c749c556adad5a1362565c5ad15952f765ee92e4ae9f1b4c5e0574d8da24eeaba0c62b0e755ca636a883aae4f16b48e8570baf0254cab82d2d11d7a1c7ab81c6152a655b36b95942ca853) (ReplayFast.packedGroup 6 0x15b42b88d451da60ffc74097cb13aa0ffc7698e811d9e16f432a8d931ad22e64be58145063237c470a8a071b8601643fc81751b8e37ec92e8e329b8f3a046e3878702a656fcb82811500e201dc24784551c4a372c32886571c560b9415182e3049a389c14295169b8f114c6fe8de3091e115432b8dc726ae37b270ad5d51da537c61ff8ed30ada15c4af78d291b8535a65cc97cb028a0c647698e810ada15c4adf83c500ea111cad88a0700b21fe42448dbb02ea05fcb824a07806a00c45034b9993f63b624eac0c5172e56c404096228cab19546b48dc08cab3b4caea83fe8b7b3b4c1ff856d0ae237c432a85bd1a5237022deced307fe37c432a86930d161c1cbe58b991d023b3c2b68571078a0cb421284471b7236f46dd8daf008e1bac2a480d7196e14944ea87e31b3e00cc74d85bc93ab36e40238dbd0d261a7c2778da109a627544084df18c1215b42b78573041237c410d821d042e08447478e5f1cee07a4c1693229be308242b785731d6a083c1018e888cab19546b4d7cb1da605fc0ba8e032d6e38ea32ad7cb1da619540bf81751be25adc71646559fce5f2c349868b0e0e2e6476983ff1d023b3caf786551bfe56fc03a883d822a05d471b4655af96033c0188ed30ada1bac0ba8183065a32dc740856d0ae256fc1e28075084a1494b8285bd008e38543f18dfa8b7b15b42b7805926621fe441e848f091219546b485bd1ae236549a4934e9ad3362c2d686b32ec635a2b82cdfd022a38d2af7c17f2f953f9ebe58ed307fe3a047f3817f035d364e6c98ed29fcf5f2c76983ff1d0256fc03a811502ea57ba1ffced31fce0ffa70dc49f3069281e6d387871b5d0ffe769856d0ae20ffc303982a87ff3b4c503856d065a5c141ff97cb1c363a6671c81731c01386e34f86931d6613bc70d8ee30bfe38040c08ec11d5e19ac74c8c9a940f281c08d585f9c7205dc760585d81020ee416980bcaaa7012caa94a07940e3b4a43bc56d0ade5fdc2ef86e70ca221daaf6c0d5019e36b276dc145026e386276cc047008a3a0a70dce1b1db12e660a281431d592e5e06b95ec906b3bb441a8eda971b15bc5c68b99063a16dc5cb5705ae0a3b4ac2dc0f5060161661189274b05f60bc77e4b998ade2e645c6584d8bfe15b42b785db309a19b2775c56d0ade19949964e1b9dd6134c70d585381c61f6ac1cc0e3307110a630d86b1085160f677e982f1dcd60e62ad903287ff15b42b883ff307960a60a594669d67012c07f8eb2afcb1564a9c57cb9da63964adf807100ea57f477c57058ada15c4b1456b781f256fcae4c075022d56d66778c1f02ca2a12ad6c6930d3e5696025804f09dd56462228530aaa703dc9544fbf9f7e491aa68c4930a814efe0a895fca5fb1114b3d52c382a24d1a950c04929a145162b78571277d3ace2b9857100725f92151c22105464b0a748c61d2aa539be15393829cc7055c9ba4e5d81c6495a6e4c4e1025d366e13b82dc9b0b02040524b05857e365c15d48eb87062c52460cca503b62bb23d9c0c901aa37422d8c62b0c622c1218ec5af2b910b362d8818f032237220eac31d059a0df43d98b2d03aa2f142ff86090d420adc53a8381182e23041a747b3978a0b341c58a748acf196c95097f483ab15cc007856d059a07b43458bc503aa1a4c59f8d9b0e0616ac72f8e6f06163a4472e42cd978a23ac59682cd0f66159c460c8c103aa15b42b78de90bb636126f4c6930ada15bc34598290e05365e2b785730442080a4b1c9631c890b361668b6e92ef03743ed45b19c16066c6e6431d9d224bf2166c2cd14ea058465742cd8c1217fc75991450f66159c0ea856d0ade15cc73187e31bd20ae41018e9100de01cc10481151c5a372c7158e3b063a01041bd81b51b2e3334662824d1c4616c44bb82cc9bd3534471882b11bd1534601d85730ae2022407c802c9cc73acc3d985670bfe18242b78e632482544415b83750686534471d4e638f66159c0ea8e63103e537e1a18374956f057c55b54d18b564bf60ea86930d161c0c59f4335846e0cd2759c8eb16591ed6c1a8eb28ac305642b0927a8f67003c2b6856706b207543498b6f05d2331459f8afb0d72187c99a85ab0f6a1eca748c56f0ae639f611282028acf3a4473e8567001e15b42b981ed1cc2366e5b798391989159e6cd86d70ace15b45b78cd9198a32bc30d921b096a3242772c36b06ba315273ece09001e2dbc1b38afa9c132dbc1b58cd89bd3389c704830f1c59258ead68e4091d715bc2b98285040e23ac1ce8e7c83ab07546f489629b0b361477e4de98d261a2cb4a95bf0e0252f26c6cd8d19a5364e2b6832c9b1337a47264d859b0a15b42b78ccf1b12364a767cecf07ea0fcc7704ecf9dca3bb2748c56f19993a062b685712b6937a672085911ca9351621283c49a7f3a0477e4a0780ea56fa2bec61b0d6215f49e44963940e258c0a98324940f17fc0ea8de9045a19a24fdc56f0ae656424b1ca071a8a37a40ea85ff0ada15bc2b986670cd2545411680ed305a080c4b1815b13f660ec66685911cce25e41fd496383aa35144b18d3e9ccf3b3c2bb8e669a7f1a4c34587011a7d281e6a28de903aa1a4c2ff868b140e3a42979ce6b098e379a6dacdb51b7a131c6cf4e918cd21c04979815312c634fe2b6856f2b4a34fa503c15b1a8a37a40ea85ff0ade15cc2b8868b0cce)) (q (ReplayFast.packedGroup 6 0x211630a872288cf430c7d99086860b0c142338978904312d417687df82ca1f663ac851e8a9b1acc30a934e88cf019c032806900d6252436d864d00ce0194009801112a624040df81690fb214ac35e872d11021d141ac87df06fa50b440e92df0efa1e0c98488211132256c38c8067007601ac0d688451c460694233854d0a2614e426e912b218e0b9c22a833712611f664ad87d9035a22623ecc03b00721f62480c6db0c9a5a8c29a837d07261f7ca1688171132253c4948911112b5d7408f84d68fbf058c0b088948fb3409cb9b90cc8f674494b9090268f1f24f401d80130022058c0b79012884f0d9c0b1842684af00ec01c803d1e3e095c81647898d7e16323bac3b701363d5a383c41909591bae78b901d02ea401223ac143207d119e86584c71ffd0c164b7830507f224a4264891087f3019c032806900d62522182c30529120914182839307f10eee1b783ba87f31934033806500d201ac98987d9057e004ca494305924a0c1450643358c460cd21f0c4812e4d0f3e3609746877708ecaf043a1874201643ef94f3079900362bb800d07750b2e32b83f305950f0638b9332838709ac9e340558dae1d72028c05500a215740e1405180a20f040d783b10c0e1124b068ee3019a37621e0c0550aae070e0dc80548133155c92140518386034402883e108ce0ccc8a283cf1d2638440688e9709a6014c72180c5173603440638dd1018a06bc1d88ded078205e404c8e2b053e114c9aa43cf88ce0f84199914500a2014c06281af076215b42b78d29079e365c9218e0b1ca239546c48e4d09a635743c38e4a879f119c69483e10666451402880531b2e0f3c1fc86930d161c1c23a8e4487f3365c6948333228a576c96183f888eb15bc7288e551b121bac5fc43cf9b2e258c1e7927a86671a4c34f833309dd0f3e6cb8d2900ea054448095db228a0fe423a81af0ada386470e8ddf1c1a384c1e7951888eb1a2c349870708ea1dd43c48e89061e3ad23c4c56d1a460f3c08f8a968eeb06bc2b692f3098e5e04701810d0aee357a23acead061e3a1a1fcc1af0d161a4c383856d0ade1dd4979847529860fe477647758ada15bc5eb8bd916a235a4ad54475835e131cbc0810d17cd119e1f080510386034406380d300a603140d78e4f1c2e375474a8ee105463a149218eab061e06f40a88dfd2bb6131c73482fd16a10fe62bb8bf487c30314028903300a90f3e0d783b10aee60ec754830f1c1901560298e5880a3070c028855901a63b9a028c1c301a61a4c34f805109de14cc6a28ee680a3070c02983e107f201541e780510aba382a1e7c55d1ca101560d783b10c0e113c2b18e5880a3151c06880c700a6014402a81af0ada15bc2ae8dcd1c86393469482a30742134c6c483cf19ce35743e383b7101614021fcc1c301a6014c72785571dc50f860e180c701a615bc2b8914507c211d46ea41c38386014c3c78da486670fe448041c3838636e42b7857108ce451419983e088cf070c6dc83b300a636942b7857125ba0f6c480833388ea36ec0668d9c8387070c0298da508ce36743ba8dbb01b236b41518da90f120ccc3c7c5571b7d1e266cf8da1035e0ec40ab81592bb636bc6da8da705fa5742199c053066636923bac0531b4a16462ae81b888cf070c6d080531b4a031406680cb1b7636b42ae8467037e34a46e08d9f0d261a2c03a815702b22404aed8daf0e0e36f45c28da688cf03346dd80cb1b5a014c6d2855d09a655f46de4333818a06f20e1c0531b4a03149df8dbe80a701540d780cf01921ecc02995b11b3a34a41518dc11b52119c6dc83a10b22070c6d096711b4603d40c783330f120f3c3ba8ddc8f13119c6dc84cf09a636f42ac840502aa144a199c053019e070c6d080552b6203246ce87b3054636a46948dc108ce36e42c896711b46063c19981af07420124062856f1b3e1e242698dbd080a4c7caed8daf1b4e0bf41878b548f1358bc42e41c3819e014c3d995b11a5237040648d9d054636a42338db90b220ccc02495f103850cce0d7856d0ade00f43c789ee8387014c06787b3019236741518da92b6234a46e084671b72164430486a10ade368c3c48db106aa303c19981c28f1f15dc6d3478980a6033c3d980c91b3a0a8c6d495b11a5237042338db90b2206bc2b6856f305a369c2bb8cbc838736cc153969680a71ecc06b8d93172e361402482a31d7e3a1402981c30ae615b49058e69136a37f491c824d2cd5070e06b8d930f662e5c6c28ebf02ee38d2029c0d71b2615cc3d9856d241639a45cb82a31d0a070c0408d85018a1e243c78e1700a62754765478f80723accaa995ba80a7014c06283110f1d364e06485b51bb5119e2338d449ad306bc1d88e670b2260ea6a2c56f0ae258b2694c4071dd507de1d083cc824307dc09047b381aa57b43d980d70b6a3a52503c14f1b91275615380bc835f3b4cb4a8ed30ada15c4b1481ae907b37fc0bf8dbc8cab36ec0bf8dfc8b7b15b42b98e752416232203dd5a9305a01ec6f343ff81be39ba0d7c1af0b7a1e1c4fd88c8835f16f476983ff2f9615b42b881af0caa34a40a9883d1b7919560d78ed307fe15b42b88dff078a111caf78dbc835f1954769856d0ae206bc1e28ed307fe3a04be58549088e05fc6dd41afaf9619542a485bd1da60ffc740856d0ae206bc69481532e0a05d46dd46559da6) (q (ReplayFast.packedGroup 6 0x1332207c02f140a0c0c47489a707c2483436f881913ae249441c83f983ea47ca1f0c553241a1c0440c85ab2cb10b7e01c81f31cae0bbcb2a87170606004400b863f0a6e1554211866d1d4a003c72d4257807207cc72b802f0606236c4e289af0db618fc29a853704ae155433389ab132e26dc45085ab0daa18ec41d41f3952e00e4b2a83cf005e019400b806900d607cc4e28981137a1b6c29b8257132e12a44db83db0bbe12042d6982123b60f2c4d541f3952e00e4b2a802f0606019403481f311d2264c50583e1119e0b7c16183f887c300bc0f989eb007255dc486878e83e72a5c01c96550d7a0f3c181806900d61b6c29b82570bbe1c0427883e103e623649b188e087c325f49b1899e83e701a41e7806b00721b6c12b85df00ca595429b84a9152e00fc31d81f3130a278c4ef83b707c1095e29b8303002a005c035864511f107ce25a80390db62a5cb2a86bd079e01a403585df0e0260842789363131a260c501898880732a5c1e7830300ca00ec034806b03e6239420785e5089e2364292803911b6234416f88b70222095c81d444f8606103c47188e111b616dc309803b007e5b744bd83b702f2415a207c303005e23a447086ab081e2364aad88da83e700bc0f98a0d13ca113c207898f137e1dd635b955a889f07cc01d803f137e113c4838111007247bc4c740398606019401c803d00d21494bd78b96889f07cc66789bf00d201ac1e785e50606019401e803f05be232c16183f9131e14948cb918d0aee452a1fcc039007e1dd20f9c3f9005e25e435583cf03e60edc227955b11f9113e29a806900d617941db8067007600fc28b844f0b6e211c48189d0889f0edc46241f3879e019c034806b120a179429a851703e6258c47a88fb0a4a479a0f9c06900d60f3c48285e5007607cc4e889830b6e0444292906683e701ac033851700d20f3c48285e5060600e400a8017007e12cc27a81f3274a1494aa0844f0d0e0f643019587128a4bb44b241f3807626340f985b720c92416207894091fb26bc033803b007e01ac29a88fd0a2e2724088890389ea414a45cc02f0cd222e431f88ce91ff18fc33448f98a6a0f64ac348f7805e264c1db89c4881f149475d41f3920a2602017c953005e07cc4b588f7117a0b0c1e789610606019403482e3007a103c47848f792a600bc0f9830300ca01a41718639007200f414192af04fa0d6449482332d262442017c93b12e623c41e7896116a200ba447c85f06561cda42fc03b007a0be417d902e8e6f00ec01e915505fe410a209c2eb29c9103e0ed914e805f00bc2078b551179103e4a9840f11e225bc17586c706ba5392207c02f127625cc177c6bd0e5900be49d802f12e507ce49d8972805f22f4017836f06b224a4478895305d65394363896e805f22f41b7892900d61c5c45e86bd1cae11741e78359007200f401f88f904fa60742d5802f2eb2217a017c953070e18e411c8737105200540348303040223dc01786cf127a262496889b6805f254c1c386390472539c39b8829005e523ca7288890cee0bac41c88f5111e23fc4818413081e15ec2ca81f305dd23e64a98239070e01ac38b86bd1cae117400783cf06b218e401c803f04d2217c32097590c2223dc20594e691ef005403483030402254c47b82eb29ca1b3c49e861d131123de47a861d11fd217e4a983870c721cec44292b7240a217c47c88f71ce623f2253d7cf094d117631e85c71b8a1b744ba89a32aea09a438092730abe117421b84a68b1300f401f858897af0c0c0328039007a01a411f8b9785c609f25c2c1112df92d56af0823f125127be31e89a2927724ec1fc49d58d665d8a49dc93b122126ce01e803f2d31254e18188d4927b00fc28a897513dd24ee36986b3060623544a988f1071a0ba4a23491f85d224f248dc6b30c424d849064919a5ca4a0cbda4905822223d2377c3b70ddd211e08889048f1318ac32d43bba3e21eba182c6dd0b8e3e12181c303007a00fc478830507761e244b043bb96a222f2182c8f107f20c0c1828065007600e40098011002a00f4035823b127625ac48c8961108e2504a70827d06b20b0448d89730e2e0eec0079655125205bca96895312b604444a284ad02c6120c805491b8c2618ac01c803f132221ec41f865d08f6112c20c89452576254a48cc03d007e1e22423c3f9007600fc1db811120b11bbe9048ebd2401130631292f08607211c4b786a916aa0c0c260891911f248241b481db063e0ba4b4344c189820c14423896f0d8e4eec48d44c192de0c0c42383050e221b1c5aa856909824eec47e44c1a4120da418f82e92ec90c0e5aa8305108e25bc35486c70e22019c01f8069170a21e4416832b098226cc48f88ff063e0da418186f0898300f401f86ef0b110c0e3d8831f05d2130418184c71d4d1bbe5c28879105a211c4b786a9060a1b1c2d586ef13aa23c25c2c84712de1aa4a0c8b55917a24ec4b5823b060a211c4b786a9007200f401f862b0c2a09f4af082c106b25fd443d883f0cb616ac2db858912c1211e4b783050d8e25cc5aa871100ce0194034806b11e2252445e83bb12a6211c4944b5592e62a5c4788b5183b6019c032803b007a01a40358949022240ba54bc3cf12c1275618f891092c723fc2db8904929f010c9ad47078e0e113a49ec569248924c630a9548920340947a581792195) (ReplayFast.packedGroup 6 0x258246dc6d711b525be07e95f892d70ba498348c38b9e230a4b2c3190e1115f601a80370af9258e018803728f51de61b284348eef1de425a87fd2e4919de33b8675006200cc0b1818b141e1dda4b0c4b52e4925769a0822f1225256e600835f16b10046008932092a70044c0543fb80220fea2c2c0110b09134600884d09293004492749458022525a4a0c011241d24f6008922a927700448fb43ad80220eb249cc01120992476008891c92270044489492980224c5a20fc011083d249600892b492430044954402d802200b203cc01100f124467ad919108564632486c6970e090f8e02f81b487430f8c1d0416784fe090411f8166920f18fcb9f49058122108a481c719213523f610293e9044a1c2247dc69f0d2a1a6c34689cc91f357d439648f7a67606840cc908e91eb058c91f48b98c5e22e2478c71322e523a61c59420843f087ca7b400d842e0032213c6b9084d01ae175806a91cb133c6e948d7870a235a3b7c0350edd238e30e973484a717b412948e18d664d3a46dc6b32f41223e36c888e90bf190442f48d98e364f5246ac14b2bf9234630197f0899b1adc26648cf8c665ca2465c61d27152316354956490871aec421442181c258ca0fbc3e303ed02ee21080ba875f12ec1d748bd82a6055438448b98c32555a45bc70f24352286047816891330d84ae5488f896e4baa42fc4192e79211e01596bc8487090cb61484385d64fda41dc6bb291920de389972e90631abcaa646538e26194a417c6ab2a7d174630385d0836708640d943a7874e58a240fc2752cd520061b6836b15b51f4e1b294d28f331aeca4f443582be10d20dec1bd11351cc635e8730837b06f44ae478fa1723fbc0ca913c837b017c02e8049009606f479e81ad1e851d9685c819b1fdd1d760c88f9c8e6f063c85c46c990b63b7ca9e469d8d0e1a342774601828a050c37845c9a41a555496845afaa5e11e22c9d6831dd2124c20c86410ae215bc0d79627076211e4bac958130b91626a838a708b0f06bc1d895810b0e613403a840924f656da2c3c0110d261a2c11793413016244c28595b6843f49042e389f7043d159e23b84710c21130e2619781196e13cc55344c3952a2a4427b8a9c82030534094812f09da040224dd25b08ee596a227c9ef12ea15bc0e08dc52aea005c762926f2afd0f3e2e58db6879b00449cb40098eca1f4c05a800907990cbe06780d71ee50c8e2c9860108ad0c4e00886950e02594c11893c4860b1aa43598d32860712dcab742df905a1eec366831f2ac60c4c2d596f8824f083c18783232c2e049a12ec619046a0b0c12e4097812e0b1c12d428380221a7498b92e084af41240bf8f68848f032c0688f08824704ec09140bb848e02ec0494239802201e498f822f0e0507ce00880ed245e4c7c38140698c925b6410f858680cb173cb39403fa38a3dac21591c280731acc9b096be805f11649a58d98802f18f424d85c90ccd00561ca839680230044181801500d200bc0f980650b5600e4504858913f216b400b8a00807300e445e830311aa23c403285ab0b1200fcb4d896080cb00bc4b5895311e2004431789730d6a185401c88bd06d20b0c2b3403986060194034802f05c600445eb803884033fc48e5828f230101ae35a835f2f7d019e307844a80b71ad4bda403f805e25aa01dc1990342420201cc375050500be478802f12f201a4033805b065e0c0c032801500d60b7c38786b511aa25bc11c85ab007225844d989490402259448886c9007600fc174831f0eba07d48b584c3206100e64b782390b5600e448889912702558a11cc58912c20c14181801500d208e412b896484730c0c46a801500d2163c1008238860b0c0c46a801500d21b8410089650473244418f823885bf00444b9425783fe20da02dc01100b508e60fa8842807b13dc8d5401191e20044033803d00d208e412b82df22b20bf4195919e85bf08e40338069111d095e11c801100ce00ec034888f209108e600882ee8073217c39b401783fe5bfa009c4f721ed0046009801103e60f3c181801500d201ac0ff80170dc25bfc2f28395117d005e009806900220d640f983cf00d6178400b863f0cd20b0418188d512ca24a448882391349005e009801106b20c0c00b896f11aa25944948e7b1221005e49c8ccf124213244de401386de00441e7801312de25844b288f1122222f435785af05d20c7c417401380d20c0c00a81ff06de3a94033801103e600e41e7871700ca00ec00b806b0ade191437093132b0e169c1a085e50cda1844a75873d12de256c4788257129100461ac81f3079e01a435e86db05be51b40088f85060a16ac18188d512c223c445e879912d5004616f803900ce01940df83030d7a07cca368ea50db60f3c38b801300d201ac227834106863e1419281290bbe18fc0088e570cda1cf4308401180220c0c03280bd007600f444c88f1059a207a227c06903e61b6c35e83cf00d60e5cac4440f8d7250c216fc1f30db61af41e7830300d201ac7c28395072e594212bc11109f2418a0f9c02f12f1075677b92871ce500e638b802f0606004400b80390d7a595454b856903e6395c12b82df03aa23a44c988f713d61874389844f1186269c211863b081e11ec9138233046a55fc45c440faaea103a227ca970072595401782df132627ac12b86b70b564b444188801121a)))) (q (q (ReplayFast.packedGroup 6 0x420e4c26f0392079a07ac0f507e2616cbc08122854b05040a281472035099e30385ff08f1071e0e382a5009a100c2c0927104ce2494b0049a382b2144a4d0c4812479267eaa19207252d1d56a558754932f12cc36c940e9327401c861817f1e5d263e08881db2059047608e8f43031e06547d5498d82c61f624c4cab714b926162a490f293070c3c28c4981a052404c0ba8f2292f725c4bdd8a5692e3057c0b08c3c92db444c8d58549235125a620c864708f1259617486d32eed258e026822500f125860d6942f02c25c4440e47b78f6e5fa202ac2e900a922ee17584b502c6283c45d41b3828606ca4afd4ab2a95090e0b1835d2d56090a3aad7232b4e046c36e875492a3487cba049379a022aca1e8c6df07ae0f449bf492d8d6e1aec5ca4923876e206440b87e50ffa51ec0c284cc91db4364879865721f523ae2d5896480d3058c03448cb80ee01cc28948bd82c251da157c2af08c21842213c111084d21262f586750a39104e1ae84128fff1aec8ce479391e2205a39dc0c30182008c03781fe864b01b419247398822121438ec161035a4c3c29046f1863e1b34378470b86ce0444376c09b28ed19c628a8cc48c7302e416897828c03170c90b42f996fa2e4435d8d3c84ab095417c8ada8bdf039c1378505abfe5902253c0dd2bed048e09d85031d9a048a22ec539163d0cf606b86f10dda180428242f18be617bcbc742cbaf2e23ac586412198ca0b0c58c40b38ada1afc3524069a756005a005c5c927724d8a003c21b05950016106800b0ec602cc00280070241005e445873911165d04a31945911161cec19e82f1002e222c31b873910921b44034433d802e222c967884917f50bc600b82f086730bb40b1833c85e3222ca3a82f0802f222c42480171cae51d45e0424382c60ce200bc24308ba129c00b85878dba18f42c34017802e222c9678c888b0f1af42e38dc52aea1e4c99a8701080a056c0f944a79116005cba0884917b50ce644587cd066e1a0c19c445d911651d44248bc08487222ca3a824305e321f439c873b109219c42f3871d17fd090e445974110fa090c178845d25b61ce439d86710bce1c740348bfc88bb222ca3542f191162122121c88b1092222c39d888b10fa179c12194610e71090e44592cf17f5005e2a380170a5501a65f4909317a5005e25a888b0e7219c439d85f30a3a205c3fe97250da2212496d801704865d04a3a82ef00d251d4465406985e2058c4914017802e114c43e835927da222ca3a92cf0f9a533c39c873b10921b14368845d00d224b460740698c4e51d496785470a5210649778493094e01a4a028be52d06161c77444a78a52129c385872905b5129e29492ef0e3618e4313856f0a56499c9658729068a557c49e8b4288bb18e4ba092cf198e2ea40348b10802f21f41ac93ed11165d043e6801708ba533c9fa445da59e5d04663806912a1005e43e835927da222ca3a92cf0f9a533c96d87390e7621243688639094e11745e785470a5251d40348017166d1176607845d1851129e2a3852a8487151c295888b11da21f41ac93ed117a24dc12185470a521c6c39484a70ffe499c1a0834921dd1ffe44588ed10fa0d649f688bd126e090cba087ff12a34b6c59a873a8fff23b445e89370a8e14a4445887d06b24fb41218729094e51d400b92db18f5129e4459741259e331c96d8c7705b70dbc38d86410832124cb418ee9045e0b6c03880df2b021ffc23c95bf24ca0d1427442438a8e14a438d9741259e09140348cc70c86090c97792650832124cb418ee90b0e164a121c069259e4b6c63b40698a8e14a438d8951094e2544ba085470c921b743c9856f048a1c6c96d87390da214ac394836f0c2201a4294841d1252106c93386a50486268425e8d0892a35d04a3a8ccf28ea151c324856f048a1c6c96d873910921b14368879317fe1ca41b788970a521074494841b24ca5a243528243005a12f46854937911651d49678c0f2e824b6c39c88490da22ea4496cbab08bb171c5d24017802e1172253c64913de171c4ba80171b8a5a0c2538ec524e523b645e888b28ea24b447649358cfa0c1a496d7eb0ff612d4a3a974125b61ce439d88490ce21b442f397252e160bc45d6892385de2eaa178c6390bea151c38d852b125a09145df82ef17a22f9c491926705e22f1cb8e8bf6925b0bbc58948ed8a8e23b4477c2ef0a5523b644588cba59e21245fc48bd91161f34a20888b0e750ce63ec83390cfa5f1245dc7fb0f5e1aec08888432a8e132a22ec7170d7a0bbc22e8e56912f1c5c31e861091234854b09445d88ba557a2cec59d24811ffe20c958101be48dc23c47e985865b6a30bc713289515f62e7866683cb185c4b681e512a10ef636f85072189079601880330ffe079449f88cb0fd21df40c58161112d07962be895f0ffe07944a386b3275a25820f2c6bf112200c401986150c4625a445d80650b9e0ef40f2971b12f609d41398079117a3c5a465c62112c51ffe1b588ee8eef1b6c38246778b56233a30bc97112da1af4b2a8981128e22ecabb872d12a20d640188035006e19dc49688ed11961aec49a897312c2185c3ff89370fca01942e7842f04e65e2233bc0310066058c33b877703152606b2a8947127e254431289730d7623ba4bec62528f525ee25182d90cdd25e6413876092e700c401b947b2752) (ReplayFast.packedGroup 6 0x47c83c47658eca43e272fc2a724b5364e89e91bf02ee43e26c5cd931b16445a725c0e5047138d671a90cf211e067488f4e459eba3dec32b8f729c77154c2884d9d9c42339c6ce4e359c6a43bc0cb907c9c6b064c9d141cfa6261b8492685a9067e0ac4ab481ce9c5b38b481e4e3388e25ffa716d06b0cae4182715c1911fbd389e5318a731236299a70bd4ab1c2d38968f291990cae47b261ecf47187a06440c78f989c2309dcb704ba9975238447d6819520f9385e70b8e1d8aa6156c6f64e178a52385a5d5c71917553866a4895e50476159a70bd3e31bd9385632693849c2719442b7856d304e60f2708c191031e3e7a706c0df04711cde39b913c9bff0b7496383769bf740f432b906a8fbf12dc3ef4bcf979e436239bc73721f107660ec8dfc975711c45d54df1a26a41840b990f29b4f379c885475d9b4e04743ae8f4290c3218489e4deda0d244f40b990f8859b0b3471e42f791da378c0b99060803b01e4b0485df003a0bdc0594de7a07a05cc86c4de3a4a6442a6c4d04b1bbe412c0cb8d889bbf42340d08fba9bbb57946c14dd59bba37547898183207137768818f3f030a40626edcb5716ba2d3c2648b6a9bb304e46da4dd582fe06047aa40a9810602a26e9d6950c213746b4a8dc097f32fe430a8bc29b9710740494d939b263d9c0ba90e69b2705dc6c94dc9808642c26cecd9d202205fc79c4dc782e605fc7994d459a8a3e226e0c60708912c163048b0490ff21fc3e94dbb8e325b026dcc6a906050426350869f021116be20c84492d2a0cb42d74db780c6017c2894db5861e00126d9d7e314e136a6b4e81ea80ef01dc6d44db180c6017c28b4daf80e201b428b4dad8812178c6d4c0730a2d369e08e907a97fb5404a3f851697f32ecc5d88bb711c22f0a4efcbf917fa452410b918490c3408480781751e3d1bae43086eb13be3c9c7ff4da39e5605fc8014da1949e0d945394d9f949e06b46054d9d82e605d47904d9985fa26fa392c7251b4a613c6cf81731b45357e6af89209b27060c79b4d8b9e9a05f48664d899e4a05fc7fd4d85a11a44740ce90cc9b070ecc1334d7b94da16b45354d1986ba0dac60a4cf184d6184266dccdb1a32336c2408cf09ad311240534cf39ad233cc8134d69adde060c0c08f1e99e74ff47a64bd38b6e16cc6794ba5974a2f4a136c26d0c21357e0d68b949abb05e47a443d98e325bfc47983d924e535160bf8f0881df03bcb034d3d811a030a699c6130d5654ecaae478587121e124e6c3811399107e20f84789a472c6c1618ae699f3362cb758d8297ef011c02280411f81072eb1281cb17ed2f4e5e98ff50272406a673cce719f233025fccbfd17f13426022804320fd2f9e1a586a4958b287c1618a109583120c2428c569243248456285b315812b2e20c847893a32f9c10a821d22c10c46186831122d9119e4e88466924316dc565410982122482673c5b72b7132f60ce90c0987b3e9c0ca9076972f2f1c53449c981aa2e5a233c46713923e840d0906c966b2cd45cb4ba5827a2e9259ac0d916692ff610d82130432138c8a94bf989c62fd25fbc5730d49138e2718a0297eb085410e914c87b30ea41ec4be7a2a2085c8d64bd780862f5a5f2cfd1032e3e4a5edc0411f392f668858fcd032a42725e7d10b031e427247bc8f71fbe447c0ca90ae96872f3c5a14bd780823e3a1cfc2a90e860e7a23ac2a508e90cbe19780d31e9d2e565ca8cb697a704fc09e813521052f460628983009201e25e7cbcf0322063c7be4bcf9fea066c7c049d1939227440cc81971f192eb63a2853e9757497cb3183949307260c5d68baa978f12142418a76975b034c0668f0297573d240638fb69307033c06b80c91e0919d64c186749753433c7de819b211d2e960a181371fed036e02480db00f12e5ea6694c91f912e562d98d7a97232d5429e4b7d943e2c8458f8b25119e2c6a383c707095d2d56325945a817302e40774b519fee406c0ca8f82962704f45894b439efe3ffc0ca8ff2966f12046394b3581963eda221c4432b192c5607981249627050409a908a961f04dc0a28ff8952f2bbc1618b2294af039c2574a3f89d604c2510c2cb1659283e35f9216941b010c01987490ed6144c267885c8fa300dc3e849cf89a6273a505c7190a7d2826303844a940b28148c1821322a1281610a82192295280e5018a05043608348b74a059406458c10891849407083c10e821922cd28068b8820d230d23ee27388fa93f308840ff49ef89ee4fc24f5c9e7147e0e3451049e787222c3a430c6eb030621824f2c6e509dd278e04d947a93bf05ec0be8f0e8dd7279c37549d7938a3d124e8d075218606547d249cd87162c524e4c9c9033e064c0ce8f8e9393119c0c8818f1f2d00161458004938b05d40b98f22937f28ac0d68b62824f04e409349bda48656524dbc1b90aae395a4d9d1e51ef210ac8eb49af9f9a11548c749839f16115482d4255a32645748d48255237119d68218f8b20263ff481b8139130519ce20a816527f20cda18bc1f507960c5a311c623046a1c3c20a863b0ce6214440c887b264e19d4a0c46738cfe19ccab749ab8816115a4d3c4b726e255c24d2c6bb28f11ef61b792a4879b055c07583cc85071a841414791a7da21cc96f92aa8b0303e4a4a4317816218ec18b96a70f7a17ec3c8426f8276134c28140118092)) (q (ReplayFast.packedGroup 6 0x60e402386df023a020c082969d02da395c05981e91bf644f437a9417137d047627084dd0696011c285850913a2047429c8da2823b60e489e8daf1df62e942a091e520d246bc8cc91df21723be470c811c93a3011c1a584dd09c2142c2848dd130722e9477d9069235e47948cc91df217244f46d7952f023b08641f2811d141924ee00795348d13136c232cd5d02d50ebe49d833f08cd08363678746808f395c28585090ca20834344868b0df20dec6dd95a314ae10e4a87952f04f2381c229902b08ca2744023420d8dbe142c28486510e0636ec07395a314ae10e4a878963075e114c77c91d722fe466477d8037041a54bc74a8599008d36ee28593472ecd24c65318a6114e6299c25a89309b333ac47298e011b3239b26d8c4691d290e86897829f224d011e0239069235e46647f791df0742475a023c04700823f921d0c13f01960e826d7c0d501ae46426d6c0471b9122467bc90691fde42e4448885c9b472b048f249df81c25ae2271c4e313bd357638d942686170c34185909699eb23b40b98e2c82df1c5ca7c80832c920dbc0b74401a71e10045aa974a97a7032406a8fca909b21342bd41e984f2492c03781e8966b2f4c59a4bfda9d25794b0683b908325ef25fcc2d1059e01e259bc6152c8d2b065608b3697cf44cc82e817f1ee12e3e89e8f7902ea43e2469c8d329b12cd65c78cf4938b1024ac285da9347102494541e383c639d2477c0250785211e1578fb484af095c88c45d1938a2cd480945af8e560dd22bfc4b50fb1149e0c181811e4514466d1817502e63c5225fd0f920d205e47bc43ad875a402c6e390c8875b0eb46e381751e350eb66ae9022869706e4bb341098e321d0c0b8407780ee560c08441e3a16645ec18791a88393427c88c41718d4a0d2cb7940778ca204240b881c9097e36bcb248dad26264f7c3228077289a1024bfb8db10a22078c0b5852729fd078e370864501061c64a7a857f03c65914a7c96f3005a0eb49358393108d07260b88e3b0392156408484bf02e219440b58e250a4f3abc4378bfc8a2349a40b544bf8392154c2ad976687f71d045f341c98a2205c6084816b0212072404181710aa6156436d8719097e1bf41fd8dd12d8112fe08481710ab2154c0e483fb01061b6c6e88719097e1be4b6044bf82e20fecb2a888102e214dc08485532a0a5a74958960f11e6081c2d743fb82e207242a985590db6042438c83fb097e1be429345af97f246bc85c830f22fd149e041953502d25774a7c44bf821205c42ac8553039253bc0728e2487f7020c38c8eaf068604140b496a3020e17fc37a8e24839305c42ad85530a1e5a420b8c171080a0724115c15b0a25072608483fb0ca205c4202950f0db6192c3a295a30e32072411586f90b1a149c2b788cb0bbd08ae3288109080a543c36d864b0e8a1c64381868b2a1a0d340b541c98db61014a87864b0e8a039c38c967f03921c0c11584be8a4f54341a696f2897f4f7c04192472bbe36ea0e4c4050d16543446581c887f719440b892292d72192c20289a3021205ac36d874506860bbc2958cf2803b600c00e41718db65e1c0b886f902121c6432884090a262424a7c816b069612fc37a431782fe3d72002d10b1f7a36dc847800522010b8e1c5831682e31b6c08481712f0e4f7c4774171a452232c17193eb0a4e1b6c08487190a7a5e1c32581710d7e16ba0b8c64b0db61c64381817102b622041fd95e508f1149e36d810905c65e1c9ef82ef1d090b8e2e892291196042417182ef0a4d0b8e3288e2502d6220417145d19bfe4f7c08441718e0617440ad83fb08f20ffc0b8983d29f137fe36d97869b6f444c847830f22010426a558e1d02112eae13b8dfe96ab11449c7844d08360f0a2f7ce73096a4c62084ce170ca248a45d584052d72144c4d1864b02b605542f78b54814302840848e068bdf111438c86511df254349e391af227a41a42f7827122ae26fa5aac7190a221b6c6db8bab080a144c0aa865124525ae423595f31cf6385c4d186eb16aa2204a96837096ab1c6428886db1b6e101428981551cf6194491496b92f0e106432586db0e3218441a08b549d1f28ac5318a671176293a709c173030243a2703c2710c212eae28886db1d1e19343a292291196385c5d5815b07f6384c703853d1d271064b374e139756056c28984011c2e5d5c29e4bab8a223a3c32692291196385c38c86511d2e384c5d5853d2bfe54b49234bab9196194470b851124523a3c74b8e130db619343a288811d264cd429e8bab083259bca76844a9d2f1c646f482e52a5a14f2749d4ab245240cc29588609d1f48a481988cb0ca20b8c747962129560bda747c8cb0ca248a41718e130a22385c38c8e8f1d260bbc35e872b0a7a10fc3258e95abfe535c3084e939d1e5794328922911960b8c2888e170a7a37ec295864b083211e4a7684489d1f232c328922905c6384c28886db1c2e1c6474793350a7a192c20c8fb5089653b423c4e8f9c2e3a1629e852b2ded37ee2958e2485ef378c47682f702e637ea73dc68b0d421a7c49d4e078e3254bcaf282a71c253736c208dcc9303260473d8e0681030124a97808102113a060bc817b1ed139ee4c08173166b05fc79d4137826e050c85249c993922cd273ad19322f646a48598fe9019604e40024b37966e317a737c01d1f0939a63a186109ccf) (q (ReplayFast.packedGroup 6 0x78c38b84df0e5252ac2a084db08ca00142b084dd0ca214a400e82cb075e09dc139829b11e64a6c6ce401d8ca200140f184df0a821c5c39484db08ca158427085090a16106c1b782ad03ee1944117843b05a200745fc443b86b20e542338e8e88370b74963837081b7036c821429b89ba137c26d84091346106c32485a908760a6c6e9441b845e268cb3e86e50b1a1a9413993b084cb451c13243afa8fe540428d42ada6ea4cd2154c2a9089907de0248e0c83c707dc00281e308ee11c41bd852b0559078e1d780052afa011c26784e109ba0dec47b852b04ee52ac0f143af800a07dc29c94c503ee0014abe8453099e13841bd93df0a5609dca558ba911210dfe5ca848516690c5e3268d9b266d07de29580052afa011c32884e109be15045d594ab062e1d14326933724b607da18bc52b27be2182165c5dd2c0a4bfc28d42a988365c5214ec921059507de29894ab1b122e5c5f341e39fde477c8f28455112102e630a92e8808f194400284050b42544c20c804701721c5c2348e5b2d76018420281e301da146a0f4c29d0552184205cc5dd2f7a51fa023c4e10ca2001420285a108f60d6402385392a72277c47b82c109e202e453940ed8dbe142c0f44047afca194400284050b4203b423a92cd08f60b0427881f7008d0b2e85d913f162a43ea023c53906fa0d6429593df020a011a156cefb1cb507de153880f08da596a023c04703ee2b5c4a88abc83ef1854b2b884483c71af428d40b98c2a1c8c43d887d107e1d3c32e854b0c562afa023c62b0c522b32002c005008e194405c983d080a5664a5597e5301906fe349868b13f61c0a05cc0052d2a17fc304856f0d1619442678909306a102497d89c512c61b9c0fb800f037e560c819964906e20d0c15b950527062e9474e8e591c3e23dc05c41bf808e14a4002804703ee138400794ab09ba19442049835121206fc02889632d2a15bc97d8ba5055a28241dc82cd1d3a39640f18ee6855b1024acf86930d3256644ef8e7a85134154144828d1f8900160dc800482df05bc156819d033e3e7a156cfad034241f20b7cfdf215e066c877414f8e5214aa002c16f008e19440a7800508125a0403985e30dca14ac3948688844b182c225416f808e14a4328814f000a1024b4080730bc6011c0b7970d2c0a111c21f81f70e2e1ca474a858d0c8e09e425741cf87ae25a20b7c14f08120014aec8980824f0b2c1bf8a2081ab086450040b981aa02e40bf8f651ea636d478540db82fe3d9205cd043024e40da04fc317207902265278a2b14ea29b44ce8a1e800b00142948046800b011c45a8047000a19440a794ab081256644c04005829e1be428586df0812001404484e1013e053c3288409000a177c02386f90a1605bc5d484db09ba012406d80790a561c5c89580b90a8219140e7416f813e053c3288409000a177c02394ab0a1605bc21f80db03ee1c5c26e89690a824c4cc0186451b4e0284a918ef5055a2b120fbc52b008d078e2e88674800b13840a780470dbe1be40fb81e30afe2ea400241e381060eba002c04703ee053ca5586ff174a08942bf89c9000a078c26e86751bce17460b9907d21c23eb46da90d28aff2ff429540b98c8e02e49cc4089875e020c04440ef82ca15fa04fc4e10dbe053c37c81f70baa10242858047088e163413c9851013e0ebc22280db087e2ea407784af89b615049d8890281df52ac0778ac51b4d03be26e966e81130ebc04480ee875f05b4b6041f7808e22d40b7d4ab1301053e023816f0ca210140fb9605095e110428d814f304a513cb1895d92b32277c1d7852b26b24f7c47b85d0875f19440b78405008e56640fb96312bb25814c12851b00be053c4ef84af0882513c29c852b0e2e1ca49ac85d108ce136c26f83af073117464908da3227d05be02385d12a06137c0fb96052956378c295872902de33d22e8c0471c8a137c26d81f72c0a40cc456852b0e5211920fbc5d12fca17440fb95031c89002642e80090ee107de02394ab1c5a05e445a88ec816b085c10e8a0324fa4522000c12d0eae00043a487630f8e02d40fb8fe29b473dec0bf906a8ba3174445a80468ba3011ca5585090ba219446f195991c41174602394ab0ca2142417b95990ba122d636f84db0a561af423248ad9bc605d44764597916a165c45640479df2011a5fac7e32ecd277e23589de808f13840234b0f81fe5252498ccb72d9e3212200c40108a1011e0238b0f12620554b408e249263011c49881b92c0a37b4a7797669263011cb0281b9161e2fd432883591bf61024b408efb217201cc2f1893108325d9c3238e94926306e489e89311bda0654bdc4bf58ca24e3cb868e24961f011c20295d9161d2c56a6e8ff0961f011c20281b90ca25814c1284af08325d9c77d8db0960b472485c81a11fdd295e37187192c05283665b96cf152911d611092ac827b04f423a426f87ce09ba3f4c6190fd1274636a96b2912f04d4a9346fd8bfe2c1221cc13516290dce10c8bf4869704f458743238ade225a0f3c22903cd07ce36f982083d310140f9411d8c660c8a003c0d9000d04167f7913d032243e201dcfc700763e440cb8fae808f011c37f8e251df63be472b80470ca21424082950f14ae10e4234980f29fa381c1a28372820b3be402386fd0dbe36ec77d896e808f52ac02340b382ea36fa023c4db0696) (ReplayFast.packedGroup 6 0x423489684d3226d12ae31584aa89f3158464084f91939172e571836115b516865b0934316b1162664e97dd1901158627b84f31919152e1b58b628a37200457c836716d900b611e802c8a1703e4bc9450989264994baf860504d619b2076c5d701d9136e65c8c0b06be2d8a24fca231436132450e443b8c0619b20dec641092606f477442d985b2333a112c2252a4a5bca20dce5f269a19b2200cc1102c632a21a2d04b071a0a3c1a2439f999e2efc18f8b68871b35147dd4387947a162452741df967e30245db81df19550e16a7e866c868b3d4481a817f21fd0a6e174838d260d0426084838905350b9e2ff984d0ccd0b66bef8c8a85a318fc33642cf833e068483d42ad87d20fbc8e642a1a0e23e8c0ca90be847318f42e585a483c7078c6c241f783ee065c0ca8fdc83ef42b40cc8f9c83c7078c0cb818f21d9078e83d8193215906fe5d8831f16b500460df805d003600640f18011001e142c92381172066006c00c81690e4906fe0f180112b5e142400895bf0bfe181c345850b0dbe14a40df81f7083508360dc8d9883ef560411c41e38a563be400841bf800a32d40088005037206c472c41bdacba11e2034cf3d08cd004636f851b00221af40348e570e3614a40df912b067e22fc2a040118a56146c008850b0a120dec0de817083ab12d497a41bf8e3649949778345127901a600882c10a161b7c284835909e201a438c81bf0c7e22fc29c8e5f09c249ec0ea86bd2de60dc416981711256078c45189b11336235c46e41e39752224c44f87ff114906fe03481d50d7a1b7c002801114ae142c28481f7136e14e438c84f102d60dc40df846703c60e7c15084db09ba0b4416785a91cdd078e1ca846683ab0044a55957d06ee09dc29582ac80d301a41ba8e570022142c36f85090d7a07dc29494d109ba15043208aca82e30b5c16c8078821329641c38a26802305c4106850b0dbe075431f88bf09b613840f186bd136e23fc084866d0bb20044173863f0cda23fc2ec8011136e0e145d48aac870b26dc5d4863f2c2222a455c841b0eea29f20f1c20d03aa138426d86df117e14e431f961102e2142c1ac86690cda1be42ec9539021200440f182e797522a520f1c5ab03c6358c4ed8d65135254c424f8ce883c72ea455e88a9095e127ca9841d582e2001465a41bf88762a6a0b8c171041a1c6436f851b0c7e22fc19f84db0dea19a20b8c20d0e321b7c1ac81bf0a721af40b881d5117e0df489582e7180a298c641867318d907560b88005191505c610681bf0d7a14e438c850b0dbe13c40ea863f117e23fcb088a5709b644ac0b885ab05ce078c1c28c71194a255c3f3841b18b90e1631f866d08f622fc1be835901de204c25a8e73267a227c20d8a7683c723fc2ec863f0cda0044b0889b709e224ac20d974b0cba29540f18c3c83ab08340df86df0e321af4002912b05ce3044654835914de03bc1be83850e8a193459341bf841a1c6428586df000a13c40df8c8b0c7e22fc26d84e10cd219b437c85d908f654e4008817103aa2ea454988a326a6254c24f8a7883ab2ea454f41bf841a1c6428586df06b213c42a5863f117e14e41be84db0cda06fc23d8400837f06fcb0886690cda16ac37a82e703aa34544f48d6b12a61f9c24f8cee83ab12d407787d911662a34563895303aa127cada41bfac2213c4495841b037d152e0028359182229bc6688ca902ca12d4942420d8a36142c2ea820d0a96395c2948ee9190632146e28a63129a3224636841b035a058436786430f022c722a5cc8306b2323c2d08c6d21263ba4644856118b1083628d86750a361754106835914ce32b49f6887323e251245db420d8a3617541ac854b0f2217bc2ef90931dd2332c1068c688bdf39cc40d888b282a2f0a2a5ca730c16152c77485de8bab32441ac8675195e13c466c85d50d6627542f7861b076219c233ace570a523ba42a0465d98024d8c606460b9c4e297a2efcc7d0f2229822eec6430735175666c8caf18fe246c7748c6a8ba31c8c42487208b43320c2a58c8e841b18c4106457f886e19b22b0d29f25f1152e95c92130e4101a6002806919a5146e0028359191632a465a8a6f08da2da2034cc8b182232a465a8bbf070601a2257c91b14ee29fc23fc61b13a911d61c2806a88db04444b0443b946a2a2c3ff8ab2883719a4336849f12a510069a293ec875f4d7c4c88af080d312d4034437f8c6e186cab94317a93a3de2165c2e910750a6e1c88b1684e72a0423f8a8a83c730fc60d41bf98963112076c5cf2cca254a00ecc5115a20e145a64005800a0074abe80ed0ada15bc32894131abe3962076c0ed003a06bc1d88005305a19440df8de9106628220dfc56d0ade194477381bf06fe504a0dfcee7035e0ec4349856d0ade1a2c32885090a1607dc9968d8317c2336a076c005003a60b469481af0762194477e8be1297e34a42b6856f0d1606fc076804f008f34fc4f8401d803a14e400286512afa011c0f182cb04ee52acbb341e3808e395c0f14047803a078c38b80050ca2011c16583af2a5a14a2023c1e30e520014abe801d008e19441ac85090dbe142c0fb84e109ba22d42948e9312d20b741b7839b08ce022200ec01d03c6001432894ab2afa09cc708829b05960dbc156c16b10c10a6e0f1801d1cad09ce328800503c6150400e8717008e0c5cbf78400803b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367636f86bd05de00443824d9b96d60d746094d99ab82149a6c4cd892e8a433a6c4c17703063cea6c3cba116b1361688990e102ea3d926b5c029023135961448c4a9ac7606c6254d6199aa2db418f8bc281b7036c8894b4b9696444a6afd6670a4d35166a29365199d3526709817b219d149e29382569a8b37bc69d913e8a4f149c7a78185205134e63ab81750f8d34ce0bb90129a33195c8f54d13a0d243e40bd91be92033cc4804817f218d1d263a4890099f3373472142cf859e046a67ac68d0d361a5434f972299d31b7cb2984ee879f07fc1e78206909342e48bf91af233221247f74ce78e2e003c26fc0e509bd339638b80e52dc2003caf54cdba2d213ba26fc1c32bd50c4626f896e86170c4418590a299a34e74b8f82068a0b039c2824ccb996e4fec5b14c4f9eb243540ba910690271c6cbb042258ffe3574112434b8696204a1f9c3f31cfd05e67b3817921cd312e58693b51651050e11d814304f930fe363974e987b5b3c69c4c3b806600d480a4b138106581492348139626204c09d8ff4854b0a9461d91e107de473a3a4c7491e3a05d4806474982fe05cc79a43f387e63c440ba900087e705fc0b98f28856b0ad489883ed22410ad61f883eb22450a961f883f2828750dc93f82b4827b04f41528142828b05143a44143a21e04fc0a1902497f33c1c5fc8fb887e70fac1f991d498770fb41fa91d089130fc424493290a05283e2e28a0e9837010c0208f9497f74454871817320892fe60bf8f8697cf2d8c1ae8c0a97c7578c7234967828a259a5e6d5a7023652acacd972281eb152407a423d847a25025e3cbc702ee06048054bc7a19205ec8114bab989e3522407cc13063e2e8a1b9c80f06e52e86633831f175d2e561f88582837f06fc63d450387e2140a0e1c0e50386548a0bcc179208d0c960378324969b19e440b49db93b639ca59ac17920c5263625b898c9403280460c4b2f9a5e13245f54a0199ca104c59746f189ee1bc2404cc8d14023012379c4f5272220243794793af6a16ac353870089171e4c73942df85be32621f2c3e509152b8e62c809b15d1172e57185cb16ad2c9ec098ca8962b1b2c3794b078a521cba57cc64108321c5c177800f1cb63ba256ecd1916ae0d945b64a1d943a0db41b58adc95af05cc7c4484d8c262132566c6d9123e5e32565c6c70e8d277e4ef8c5c958f12dc25a8c80958302ac056967b1c224414012802300e201bc337863d2d6a1782556cb5d191a0c7c5d949df95da2d844ef8c82952f2b6c0888ae8890331c42408c5c952b0b0c58e4a8d81565bb40564a819502491c036811a9503008408c4a7fa2225c1c8204a7da08244440bf8f6290631ff426647af90621eba45cc09b082222e253bc36d15ed295e5b08bb7063e32aa33cc6d9123d0ca611a84150e2619e433d867f065254da33cc4150e264c9cbb888190cf249423dbc6bb06ce1eda52ac49d0899116e1e587f11072116cbc591f294530b4c321882a94430ebc6434a1d97420d9c5834a0982220752501cbe31a4213246ac49c5976e27146414a01aa0e2eca4f4c2c3163d277e3a68ca493b7206c445980693af1b0491994550b1927162648caa9353344c2648bcc908716dc69946e98dd2210a2fcc35d05d61aec2fc496992d2319a4d1c6bb05d6058c4d1972c8f6f15a40ed87b6934722ec36285f8933b31b45ad8ae718ae1d3463a45af8d7a16ba4cdc5692ed9264e88c8f6902ea43a24c8cd61187634aa4c2cf79237e061483445cd99f2361a0fdc1fb0b9a5b5a4b4d7b318b1209e35986a9186915e6413857892c70edc32182d313ee19b42d5847b1d2124bec039283290d20ee18c883a83fb19240fe85a891d71acc35a8b5c87530ea448242df85d20b7a45bc4b700a9191e32396d691271b6445b47f58d6a0dac38f88b710e617dcb844731903621f4a34461f8c3e076cb418ee90b560b04497931085b71af4177955f05b501fe06687f500fd1c564438885283623c22fcc7150bf116be2d787308f7323ac3dc45118a22224a4a8c0ad248e1c8ca9196e9010f021c224494d8d5255b4a43493d848a5f0a495ce991ca523feadd8e4691bb190c169866c91af412488c817321d122d654b8cb49167413c88548ad8042029c5c748a986de52a2393c3650c2a1c9a44fc9d71325224e80d8f4102f242fa448c09f22151ac635891be90bb039413a98509093032c6ec45198c06199a1b9cac1196902d61b980b522a6084c8c240c7818e1462409c34b16264092407cac1296502d610d80b48fff06bc1d88a088fcf339c65f97e1199d0b3e03a806d095906760ce8fdd215a066c876419d859e3eac0ce8f9c8fb328445398369145509ce5e38272893f127c51447c7930a433a3abcf4f0a923dca0cfc75722361d5c865819f1f711e0623086632cb91dd61c48c008ee307a41cd4763a19e3ef40cf911e8eaf1d5c87581911fb51d5e0c981991f5107de0fb8ddf2eb51d3e38487050d7e553a1f4c3f507d247723a4c13b0e911c8e07387232cf51d260a390828e474f1ca7e46f589a60022372d13d03063de2358d13d030241a2344c0e729dd19d6038915e82131acc5c0401d82120072339ca912d422a9a054c0e7015119c635986b10d6a2dea32ed13b232e46b48be8fed216e06546da460bb092547a2f7c4c917f5177e20892b28bab2bc41db8ae48ac3) (ReplayFast.packedGroup 6 0x2ea42b38540818f06e41ee87e301b6004c1bd8b8f1752031c1c98743300236c2063c0db07ba1f8c0dc80c729565dd4680837b049a2ea41be839d050a0a9c1588327116603546c28145167e332c31581ad0aa23d3c684847b065e0fc401887ac893718442b38d3c818f06e406d8327018e0f5c6c244999326437221bc71b0e825c8a063c3dd0026036c06394890e3610dc6d8849b08d6239c2b3443787ba1f8c06d81b917510f760dc83dc815f332c0d6832700261c6c1be833f06821d0430886a5081612c447d8a570a3a058440e8783034a02bc22f912b0a5210dc276445fa7d614a2063c0db00261c6c06381b90dd64f3c34786972e450f5e5158a71063e28f21e7c3cf0d9a1b4c56a43cf94921b1c52642899ebe436a063c5410372036c4c087e3171e52ac14480c700261c6c320852b115214fc67a83cf13020914bf643cf86ae184434b94808513036c00980c705e606e44c088b30fc6150438d864109a212641228fb511ee0f3c1448a1e818f150427c81b901b626043f194ab00260d0438d84530c82159c308845f2e6214fc11784cf19ea532c1eb8d850006332c063849522723faca6e90b489f3004c1a0871b09a21502276c1b90542332c52b816109291346320861108be19b2150c2a109a23ec40cd908289a306440c78f9287bb260406dc0db07ba10062b6856f0bb61f9c77e43dd81b61a2c1ee84010e590616ad48da51c8e06146f244018026036c3498343117e14fc20087e3022a560c03a833305cd10060dc980d01b50f760dc80db0a560f7206dc0db0372366206dc4010372004c1a3834309a21ca41b784f909da150429e86e312064b1c67a9367064e036a276c4f9002613441b784010e520d0c1a3834903721c6c2b3860b13061a7420c95c110262364325847305ba14fc448912b116a1f1c27384ed1ab91f1e47b8ac50362002234ec52908011a566808a6e8c17117c234881289f3004c200834306921c6c50592650a511346295840089871b948df4493812205a223cd7ab0e5510060dc819687bb570414ed59d1ca509b633088a084d32aec55e8b37157d065eae097668027004c0cb837102d608060dc8a8111ad065e009837107b900766da8197197a4212009c16b03720074009800f15ba38bc723897b1b3e06b4167401384d209b410087e3003a05ac0dc8b070e5e48cc3968d6b088a52ac08d807508f25c3c14e849317ce004c29e869d07b619146738401092b1f1c87b440182ee378c2004013837205ac00e826d0e5e09a45838445040252acad3811b246611e4b87849317ce0a7429c89e51b3613e40098d192335124e901897b21d10a761368269003a1cbc583844508f21cb43468201295648cc5fe87170fc61504a96829c88f31c1c673866c8827008c00c8021048213421eec1b902d61ffa167c16314cd09b60b5801d037214ac6c9426982d600740dc87fe840300740b581b911ad022631f95eb01ce570a00ec375001e0f041ac816b037223b4394801d0fc652ac1009723023604642948029004202242a086e30a79022603680750d2a003c20c952d017a022432585390dc20f7423c40898a7e2ea41eb8088840309a4476801d29561f8c1ba800f078205ac1678dbd08d211ac231845f270a09b42948441092a130c08d81192e921a54039970f053a55a4479874104010a76229816b0372104c29f8ba9099e0f5c14e4269803a0dd44768729001e0f042498dc92e461c1c33682691cb649949f586e30a81124e00e837511da1ca400783c11b92124cb918a0b0e82150200ec8ed06ea003c1e0816b0372182c6df827704f209c45fe8dbd1b92111ca919749003a193432287430bb60bdc6678c3d1b4e36ec0d88fbd0ec60a34513401d83721504a9692670736176c6dd82f70039372629488ec9b7b11146de4009a7120022009cccf193632d420080128c170dd400783c10c1636fe0b58b9b83722602476c375001e0f040b581b9271e36fc6e494ab023601d4b878b8f173609c46e6981112f632dc4768c3c9b9b543423482ce9b9305ac6e3c1b91bd936fe1ba83c102d606e45c7800f0c1709dc13887071c0e19b4aff838508be182a6a4c1b92b821ac2699c661011d235e46b8d491a6640a26dec0e7094a11a4af54dbba23e41440b990ee832f065c0c990729b6b4454853818f21c5129622284a49b63030cb7680c09b131114a8f4b97839a0f3a54dd1b707e246ea424cb0510910e866f7939f0741104e5d48ccf15a21b1c2094a0d972e2aea490c06f00e6564a24fc0f92e2d08060b78a0d093e08044908ccf177e2a6c56492e315852796325853913c934e60028076973709dc5404a0b8a7a597c2a04993a21e05d47b04757aeb2106491b81bc818f051469c87570f8e3ef46db80c7211d1ffe6c489928e0f18fc320854089871c5c5cd87e30232046ca558029004201d405e84c32e461b0439483c30e0e2d52261c7ff06660b342618e511c6e05d46de44139752104a14ec5db053927960728a0b2bd64fac67843d787ae27926d7c4eb04ce040252cc3eb0f59104e5688a27146a104c52c4d199a32478a281c3f12656140a004d12920523ef4847939f001244ba245c5690915358e39482250a512a5e088836728ed0e7e61f8b3e8537332c59f8b6316462ee414d8cb281b7036c16e88911ac62a5c62582c3073d368e36f85072871)) (q (ReplayFast.packedGroup 6 0x15cc2b8852f084a10041a783732cd6207c93c83ff049a615c328934105a60e7429a9627021a391c15a8de51c7e390417f876e821b373c02881af006e107c0868ed71cd6375c743820b04d1043602881af0a0621dc263810c883f37f40c08ebe86e70cbc1d08401010656f4349868b0e0254441b94401865e0e8404195bd0d161a4c38287010bfe3abc1fec66d30ad0f96269848881431a2c77c86930aa61c14ad380a086e717fc304866d306a4922050c16b06e60cbc0bd80a101ca09dc0b98376814305ac197817b0d261a2c77c85530e0215541b985ff0cda0284c1a817282f723fcadd8e2302f637920b9d655001e02b2050c3e50d261a2c77c85530e0217fc2aa866d2b3e24240b58373065e181c34c8377014204bc29a853329d205ca1f2c52f1df105ce349868b0e0217fc2b7839926e6049c7248e3102e637d21eec6930bfe15b42b7868b0e0215943828407046234a407393791056565c93a892a87431a4c2ff856d0ade1a2c38085650e0a101c694868910564de21b9c32f02d602cc2a98372870b578c5f18da502fa388a1b9c7250d161a4cad3870486db0a74349868b2b064974382432f8ab6456c34586930e0a055c2ae85ff24ae5b1417bc66d306909d613a9560822f006c02f811685eb0d841b68a5a85e72f84c1b8af085c30a74757892a854f018c03097f6816702cc729417f9cb238140b9817f1c7a3abc6e140b3816638e2152c163180909ce0b0815f181109a622a83e482eb43bc88f81751ed9095631f81ed0116126a100c43b2b8907b6238864108d65974336413d84e6283209bc6610c21031e38c863f015d02d60608466815f15fc30840a38c0a183428540139eea2cd487a4005824e36ea000c0010026001406386a10c120d54ad981b91cb23b1c0c08e04806b06bc1d895352d923702002c013000a06e4000800f0d2617fc2b6856f0d16031c540872b25fa00d405192c7015e0b742ed80b4815f5f64170866c8147031c0008005001e1a2c39592fd17fa17fc2b984010cda199c17380a500c60ff4010841f0a8100d62ff8eaf0cda1002002c37b018e000413b8279037217fc200866d0cd239646fb9823137e3ae449084451df100060028001018e08040098001295e00d2002c035018e004c1b78a81000a00d400981b90002031c38d952f064e371c3948b4b07ae09543a180ae800b004c01a836f018e2a0400981b90002031c38d952f0146001421f854111b20c9c1ce8255169500160638013006a0dbc05192fd0372000438d80051be2565c70880ad015601c403780230042092c1b989450bc602d617b8694800b02d40028540816b1ca456040a3837200046f64035837200d400080c700261c6ca9788d70fc62ea419383d7233e43840bb9112806b028c00080c700261c6ca97803503720dec05a87e3295614c421f844524d21d0c47b832704aa25b453440b5818e0dec13b81b9006a028c00080130e3654bc09e843f24d25da43a1864505e6081c05a40358146000406380130e3654bc09e8447088a06e41bd824d04ee09e409689c903da0c9c12a8fd5230e2d2c8899155234646a48d2828d0fc604dc01a821314b107b619382a706b200040dc80c700261c6ca9782a50fc62ea413480a3295604f422281ec854b06e405180c7027a111421f8447084a0004009871b2a5e0c9c1ce8b4b11b20f5c66582a50a850a9e00980c7014604f41bd843f120e49a20c9c7630332064c7d642a5899e2ea40d68a0709d60e8212ac1b907ae332c0d6876283db0f5c4b6413d8a5a028a05ac3271b4e35945a540a3818e004c0dc80010e3654bc1938ded0fc62ea41eb91ae800b1904bf78ee88003031c0098005054e000405a943b160e10fc05140b58026031c00282a700020e14a4a82f50b025a74b3381b90e3654bc2a0853f160e48cc0968453039e1094223843f0bb623643d4966b2c922c4c0f689c9297204f4152902b04aa02d46a296d30fce0cbc9014001870a525408380ff0b025a74b3381b90e3654bc1a483431d5e1ca41b78465139254d4b2484472a4601c403794b92c0a5abc39f85e503de2e942a0853f054a138c81588f708a611cc267800107ae469a1c2d6670e361c1c15ec4df0cd90a9e0638005002635240dc836f2c925b24b0283dc853718fc1c240a38e360d3473440058a5635240dc80c700261c6ca9782bd09a20f740098343057a13b498980c706f600140518eaf0692020c38d952f29fa182ca84864d095a52f4153829a89db031c009871b2a5e0af426881b907ba004c305854089a3004c1a181b92a0a23dc5158a7114de1abc69c81b911ee29bc5398a7114ea1b1c48c43ddb02224c215ec0130e360d0c1a4800524ca282a14dc20510910016063837b04f23abc009834303721c6ca9794ef0d1201b406294b9022a0a6c0968005027a604465b96cf14d2256447b9467140a47a48f284cf17290016a8282bd000a23dc537429b818e53bc344837b1d5e004c1a183492c0a1c6ca97931b037219b4044866f302218f42d5829a865f060482f854920c90a9e07f816884d309a465b40db86861ac2063c0c70372036c0a2cdc31cb205d471e40c781b6031c19383d70372361206acac514dd031e06d83dd0fc606e471a81b901b61ffc1ee80db0026031c06a81450e5210da0a2c1b9171d0356009834103720f743f180db0e36) (q (ReplayFast.packedGroup 6 0xa9c027804d009615bc7788e1f1a7e273c76e400f801e00d400682a7009e0134031856d0ae6154c2aa82e7008a60f402880471d8e482c01b40518aaa00d400682a70aa6018c1738045307a013c026982d008d0116ad68035054e013c025856d0ade274c4fa89ff063a20d2006c00d001f00d4000400d8aaa154c2ab800d00a2003c345872d008a569c0298145254204549ef86fd203d01160068051008a1a2c0bf872c808b003c01a85ff0ada0112028c525001e5b84029800f015a00d4a5c40458ade19b402985db01b100362ab800c806f39640c18dc2801b055402c87e300b226d402280a10a8e00d40d780370d2617fc35086990ada15bc2b9868b00a2039c040920b01ca04346cb80b3027a199ca8d81cb0ea6046c08c8a8100ea008412680a702e6109426783ab106a17345c6800d06d6398209ec035309a01d408d410dab4e0162040c6090d420d5401a85ff0ada15bc33680530bb61e1cc1e827b07720b3401a856f0ada176c50b8ac305ea076202cc04500b23acc0bd4059808a06c40288081014200d42ff86090ada15bc2b9810d241659ac12680590cce054c6f99323171a04f472a81811c05054e01a832680b309340288081014200d4304856d0ade15cc2ed8059110637cc0a9410d80a61e1c08641b1808a05ea02cc035309a01d41178035065501160aa8035008a569c029827701ca3efc03a807305ce0b92029c0350bfe15b42b7866d0bb660f4a8d8cce808b14bc1348425010202842a38035035e0ec42ff856d0ade19b42ed983d199e546c0d889fb0b7a014c02289f330763a22029c0350ade15b42ff866d0bb660f402981af006e01643fc848f1dcd079e1b1833483b306bc73085771d85072e0e5821d042239da0e5ceb5041e3a22023c1af076215b42b78be1008d036606c81ca8023141c00841cb8c1209f40d783b10ada0bca0d8c1af07621a4c34f86990ada1a2c11481ca830b13ac09740d98ae6079a029c0531c9e03647214173835e00dc464875310221e2c7358e872cea3bb208ec40d023905560d783b10c0e0b520a9ce710ede3a2a09ece610ede39e2086c609064a582a073cedb021902860d783eb07da3b82040d5e72bd101ee69a8d031a8634ac4678a9e806b028401a80e702aa04f40aa80e7010200d403d81532b0605ca0aac03501ce0554040840500f6004428940e78102039c0c2817b2cce3b0472981811c01039e01a807b0102101400881b104560a74073892b260a08320d8c1b10e4a00d403d80110d2617fc10541b180f6054c040c0352956020209ed5830709020601a807b01020044177852b0d61020603d86930bfe02040c2820b0e490206349868b027a1c0c01a807b010200d403d816b0a7a14fc4408ddc810317fc333817b03b220ccc1780811b06232c0d840818d32559c04041b1906617fc304856f0ae653a4101956705720b341188a27036233e209ec225027908c62b78d5b168e346c55d88e51af90896a558034827b00d403d86930bfe04f40c287250022082e9ef8bac827b00d41d986ff00f61a7c10584e11b3a215409e852b1ba104f601a840900f61a4c2ff868b2b2e58347258d830cda60d4a7780a703b2008409e92610599082ea88803500f606bc1d885ff0c1215b42b788cb304e19b41058dc112560b841409534841717fc10585930a79082e6728530806b00d4c1f41d7a79228820b9d85f1ca500d6ad38035014301ec0dc403582e6028414e892b1d660ccc34491f50d6206bc1d8856d0d261a2c380856f0e0a4de43ad8035001e17fc0eb94df0e89075e03d854282e7028414e892b006a06bc1d880830c0e35a434985ff0d161c04ae19834814301ec34985ff0ada15bc34580a102a6061439293df0a521c0438291f50e8a34a470d823126f2611c77483330a75054eac8800f25f9028603d81af07621a4c2ff869f0d161c04050852b001e1cb46b196492cd60bda050c6930d161c04382823102a605cc34f80a13062214c27740a18d261a2c38095b70e0a054c0b984cf0e4a003c1dc81af03b20fac2b9817b014201ec37380370d3215b422982671b5e0f44294805106960b3432884250a06229c55c8a150d22075c73541738e4a003c1dc807b0ade15c4b1382670a79054e03d852a801b1e2c3ea800c821b394409d8e0a816701140218e0e814309e40f3407b865e043403d855306da02ca03dc68b0d261c1403d815313821c0203dc6930d161c0408680a1065e151c0d783b10bfe1a7c2b78571030a0a7439283430aaa5a8c112852f001e05cc3da8651268201ecc1885332c4d01ee392868b0d261c1438082310dce06bc5cc826f202e5fec4fd8bd1099e01ec6d28e4f1bca394421581410a0501ee32a95e700f620f40d783eb006e2044281820b124d09be0d786930d3e01441a584ef0a8a114c13382a304de36947278e4d1ca2382c21583e484df01440d780370caa01ec1f5848d0d221fdc10592211d0e383c1378e8282e71a2c34987010e0a17fc1fe410d821a52ac34586930e0a569c086c10d0aa63be2086c6930bfe1a2c380810d2caa003c0b9910530690436197810d07ba155430480a10d420d5434586930e0a1c042ff856d0ade09a4336985484d309dc1bd410d821a595449d410d865e0e8404195bd1d660d2c028868b0d261c143808231035e0ec405085470dce17fc30486a10ade) (ReplayFast.packedGroup 6 0x2e8c60294a504ca27543f18bc683270a4463740158a6a058400a85a3103621f40c9863f072e1614415839505a6234c0eb419382c2168c40e93090a6a09a40b085a3103a4c2440b88050db612dc0c9864d2d460df40cc8bbf023e1b643e9980509b106660b085a3103621f420a8615066623d4607419382c2168c40e930910321fc4178877903260662178c1610b46205c4028335167a2c444cb8b48802b14dc17f8291002a14dc32696a306fa28a417842ff9a0e2f2c67e88db18450a460b095c7103621f463c8c6d0e4e300a0d3c8810a6a14dc36d81610652168c40c87f1065e02c48e383c9034e1914b4785a92d3a1cec7d641a782c2168c40e8783016220643d285350db6064c680863f072e5f64415837d0b560b040d3829105ce047c0fa8c98832705842d18ac7103621f40c985a310321fc422c881b10fa20743c18817100a0ccc17f8bbc865f05842d1881b10fa205c440833d089e4c4c680837d0c2a2b1c58f832f16190cf644086db066a3404bec85ab16f90cd60b085a3103621f4592819306671e4c46743299102058458d83291a025f64aba85ab0666341c5e58cfd1cca245ca16433382c2571c40c88391762399463b432f900a220436d811f0db2135c26c871f07920d64a90968e865331bc0b095c7103621f430a939516b50bfe1c594a485ab04447b74199981e2c5c61c83cb238d055640d887d02a904261e59428816b02d46568109016a29ca084c0b5033204240b0853305fe0a9e2d1942d1a0502d60cc80b505aa0a9c6558c71125e0dac5b042d5833202d415382d506520cbc442874b280628aa197c6c72f0a2982194cc8d187e4eea16ac16105aa2094a248bc0854f14cc084427bb02a5d5a137d7b528062e220f6c18b030e033c4b3415386ca302205ac109033214cc05a826f1b42054c1de81ed14cd09be05a816b03322b741ba826e816b04242998199016a054c1de9575022a19c40f68a8915620dfc55741ed94d6298c23f8a6082a7299c0f68a6e816b0424299852f033209ec68083bd001a1c6c0a980b5065250141bd8929279d054eaba86df25620a9ca8a83c307b6054c25e82cd81fe13ba153d5750e12175cb1483db19d203fc0a9429d97665054636427b81725ea4ba088850e960cd20f6c61525762a1ca038a408333336459f8caf021229d40b08c910d6650b440d887d2f6a4f2466983bd1989054e249949508950426297810903da066465681990a8a114c212827b15a62a7c0a988b1115e2aa425a84f50d5a4ef489c91e30ff6218cb9584ab067909ee0cc8545083205841998cd51a02327c00686c72b8e206c44594451656323ca0288dd09ea05ac469837721c906662a2827b060a0f94533830519563404b4185ab1906324c00686c7033109ee1ee83a105aa333c320800d05aa32343c8827b25960b320f6c54519b232bc0f68a75001a0cbc1d9881d10364c2443e941919a6190457d8a2925960a9a0f6c32f0c2a0eac43c88730ffa4b7c1d9829d15562a8489c94bb2d99066627a922d1de644e434281ed03323faa1f2d7b510e647c442d97991ab10f7605c83a182a64eec54893cd15390cbe35486b31a9d02e60b080b88213003429785450212070477486412aea070c3ab410982120e846568cd90c560ccc54f8a39096a1aec4b28a4a821304246578937066a21cc8f897991925042619783731c12211443992df076629340848aaa876705841d943338c5605842558d2b17d21b4cbb7432f8d2a02e4197833287a3058453143b3a85a571c69643abaa6632421d0cd01159d0e1638a923086e73404568436d87025e8a1b1c87d0e4d0cd6bda805b0d662de2199c6150c561d44199816114890cce30a862b0ea21b4c9dd81611521042630a81090c561d44197d3c12e9a058435a8a2e821312dc30a810910e64b7c28e851f0bee05844498a3a82135ed402d81088657026c4be40758232046c014807486531c6c46e80b4863b2eac6674313827a0d5a17fd473178501d603a83be85c718d41e582e3023e07d4341804685ef066485040a1801a49a446880a105eb00ac011842285e7003438c83fa859f09cc1678a4e85e329846388c0321222b9a173cbb5176e233c5de42e58c6e0e4419442e18a66298216ac6c70d5247fc9554007800e096a166ca7719a90ad627a96fd02161d220a2c14514c50a9e4ec82a3965a10d460b429d95aa2a8427a8aaa84f70d946038c09279a304a00ecbfb2b1e007205ac00d073a5cec347813d02020c9405a426f87321e1400e87e317f509a660387d31769099e44284112f91099608f94a520f108c63f18db1175108be0b0939b0b4508ae07c9492845305844c44225977e1f4c608420da4761f4a105cb5303ea2e1a0fdcca1195e4d0c63541d9a4b6072e00680df04c906de5db84811cce324a0d8d3d311ed06be31492a682ab21140aa97b483275ed43598c8082ff32340888b6a82f72a54574417393d22baa0aac365104d054e36386d1154d0366b0680d8828b29c427a8a64827b1a3c486411594e60dac515410d871e2c32073c389180903665d4812f1da204c2059c37d032502864fc8cd081033b145cb40599b463672029c64903f501461ae88ba809b17c417840478daa5ab2022c68d062500de30e8922806b0e244cf400f99be10a4670400d9df2003402f800f00ba06dc00695ad006a)))) (q (q (ReplayFast.packedGroup 6 0x3c641e9839c885748cc14089de879f0dcc2098525079e1ca41b784c50856298c5378a710c562b2a215c359082205842908819102e207440d87e50ffa1df444584ed096a14141d885092d5e008c013969d015604643a484c70aaa51dc21583ac898b104c1b78359098a298c5378a2b09c6177c53281f31b46171418c8a6d0ad61b3c9b782e9147913161b78359082214940b085211032205c40e881b0fca1e6c3fe87b10efa222c27484b50a0a0ec42849749141e13140e985f504c616c2284c4df28ae52da262c3b12e725d245078023004e4edcb4e81d3015604641be8749259e4a7426284c7126a2d9a282c4b50656269456d44e9991618ac9188bb2879f149491982ef0502141453184e90c560f3c3a34281aa4208fca57828111f201bc11396fa8a0b10440b085211036222c27692331a02216c27cccc115ee1d345b544ed97ba322a274cac3146a1d3450b44e394d628443a68a2a89bf2b6c2ea89a486e7104c657837309c6324425a920d102e1ff426f835906de13a451d8cd714322e144d08aab0a662a3a271d5771922138c1ac84e914e913ae1d881d32e9113a60b08b6f02221bb457d44e39922137e919920d102e1ff45b78111099a331226ccd5f11ad135ea21942c89a34ac448244ad94da28f40fa8a1e833306645db44ab92f24b4224dd4152512238a247c5c713ed0ace49e82fe855f0acc157448d81fe4b9c9bd92d8891303849aa44138aaa0052006c00d082509b6006826c88e70034a8e42bd801a0af209bc00d026d10de006843688e3003428240af801a02ba063c00d018d0a6e006829a88d700343ab4089801a0222051c00d0145119600684de88b700347034311801a0c42227c00d12a111160068770887f00343c04429801a14220dec00d0379107e0068cf0881300343914405801a4b4a0f4c00d03d11006006846487ff00346ae43fd801a211a1fdc00d1c65040e0068102855f003415743f9801a1d520e3c00d038d0fae006896e8203003408043e5801a5ba21eec00d0acd0f4e00688d887670034af543af801a5fba1d5c00d1d410e8600692ca86ff0034b91436d801a5012047c00d011d0cf60069768866b0034a964333801a50d2197c00d24c90cb600695fe86530034a7c42ff801a55fa179c00d2a5d0bc6006952285b30034a6042a7801a53f2148c00d1f6903f600680fc84df00342744269801a49a2132c00d1141095600686108387003435241a787162f120a9c53300cf00342a28153083249943208ee9037a55640e1832d00cd054e00685450eae19040e18ee8816b15ac3df88e8803b27146044015802a32b405a8015034e14d4641801d14ce2edc12a81d6803b00545338015176e003405a852f0e3200540d3853502d6054c00e864d2d460df46418265105628a426f83770ffd0996359815304aa355c61b861502be0bb4980425586da302200ec395003a27345db401d86ea0072112ca471569075e5018c36834f0054656801514ce14bc05a80150a6a14dc64181a718e22edc0eb8393258e21bc98986c506b2324c12283930c9a1acc38784b3044a201c401874b0e3e179c2f485eb10ae116c5c34225a90a265c6b841d7801a14dc638853519061c640eb863f1056095426f8c93023e2c84058822509ea32aa112cf9b0fc62fe20ebc6b3192632aca4288030e9609ba0d3cbb70a6e220463885351906069c31f83972fb255d4415837d0b560b040aa8b410f4635520aac155194d069e44085351906340430a8c930966069c65392c5194a15a44498b60834f047c259862d0796011c0ccc1f51641064e18f896a82ab265c94a8870802b00545398155002a02d42978da1001a05ac38c85350a6e298c5308e7313aa205c40d86150ffa21f4537863f1056137c0c98673056a29c20c9c3970b0a0e5416983ae82ab003400a80b50e3214bc29b853503ae298c3598a611ce6206440d883910fa06640aa864d0726522412293b72f6a29bcbec882b1a66064a0ccc00d0a5e005405a853514c639cc40b87fd0e32191498981a714de20acaac84df0d86066453882b514c9075e4408a6314c239cc40c883902aa113c53781a78c2a04544ea415594ca28f450f83f914d900be3898a9114862a6451188b7145d005605a8015005e058429b8535054e205c4028154832739f497b4155993e33546479485178500be29b8161054e20743c188170a6a1b6c01788810c9a5a8c1be8c9f17862b1c60a811f0db2135c3e2402f82c2327c5958bc318fa02c41c5928c802b02d429780150a6a00bc0c9800d02c2168c40e9309102e1ff40b587190b12055431f882b09be069c15a8c130fa62f020d3cc050fa62eca0aac1610b120b640aa95c6805f14d40b081930b46205c3d8802f193a2ed464083d316bd0666a3882f2805f00340b085a3103220e438c81990c7e5f6441585ab09be21c431f81610b4620743c18817100a1ff422981a703ae1b8498992c706fa106c0178bc1161a13d4b7e80b102162fe2017c4b702c25c64a52802f1651075e66494851779069e5d98c89023e1b8498992c706fa504458e41999a02185447086151b7232320c9c53718de0584ae38817100a2ec463d948518d9005605a852f034e05ac29a853702c20054227931306fa064c2d1881d261209a40b085a3103a4c2411284b702c2168c40e8783102e201420a861511ea) (ReplayFast.packedGroup 6 0x1b6c0288b4f16be0e0444a417582c21c5c5ab8ba3180e044417497190db223c46098de10d7a1b6c5e6412196ba2eccbd68c04806b104c003852501b200d40908a67050218fc8828b6115da277c6418c5d176e2c8408885850d8209cc04d838b064e295c14484371e29048620980070a4a0a0401a863f220a14d406c812114c6297c27185850d8209cc19383d7028a1262090c53502c21c4c1408ac7024205d40c68b59175e316c17497190db2319c3db858518c1063656381610822026cb738819102e20743f287fd0efa0cac26083a5079e13e45dd9719192d048656381610e262c746408ae918b22b8c5ae8bb32b8e1b6411a84110c4a47f440b881b08f6247c1b997d9190e170c64440d98a4a52249588537120a0cf201ac03514ce149414080351952277c360855504e6522429b8535164e0b7424080d9189d00d6292803514c60484389828114de28ac52f811106ce026c27186c104e6522456282dd143e22e46d58a811bd504861408a10806b00d40b0852502ea063414084b502ea2d64088812118ce147c40b87fd170a14d462d412198ca186438987170d7a1b6c29b8881179a606462b82dd02422c64291862d1bd608d4949418d896a058404d85371a02268454b8b5a82eb12d41408adb15ca5b9c40c88170fca1ff43d8850509be0ec4919974906b2074c56f803785d25fa201ac1610a4a0a046458ae918b2104401a96a50fc100d695197d2800f104c01a8007006e299c01b816b195e06346048c830712057c5b0811106ba0bacaa187cd26121dec446818b012a067c65586c702ea56841cd868118e1067e2c392cf194d06362928037195e172c6418c0907122bb4908818d26122234a3a92cf19da161c675418d8712057c0b586512422026c312823727861f2c44c819f0fca1e6c01984c712aa09841318433085e084ca6d40378a4a00dc53a8a63149e297c2a381ec806f14940b0818d035650b440e9309006e1dd4600954316b100de0b0942d103a4c2420881b30712090c40a8359006e48cc5b241b382c250b440d888b102e1ff425a8b570222269426683b1181a1b043009808833f3cd4b0691050bba067a0d5c1610a4a1c5c0d581b3284a148433d840b08222dc41998a00836720749848b5d28a630120d5c1610356306457e921106c21f3440d94250a4219ec2f99368835705842088521103a4c240738c0527ae2ba20c6c52518d6324425a81612dce205c3fe87b103562e7c5b781110996305c0c68cd6835732440d581612dce207498484b50d7a0bbc1ac8c1705462dbc34089a318fd06ae2928c6b192205840b596e703560d6453d8037246631320d5c1612dce207498488190fca104438b8afb013618944f194770862131c23d8f350546190c15e418d8dd217e203ac2e92815001e209803500ea1494003818d18ba299c03a81ab16c214941408aed06ce277c2aa9559194e295cbd48bb7259e0eec16541ab8a4a0a045b08aed0e9a329446183bd0a89063601a841300ea001c292818d14be12d414094251032205c46f87fd0f622b940d58b5902221aec1b389a509960ec463381b318c2076cbcd931083672e844eb41ab896a1c442c38b590d76318ca458bae831b01d429282810a8e06ac508809b07ba10ac04d83670222189435d89730e9a104425a920d247a075440c8817103a0fc43f2879b10721ec43be832b031a0ec453586c12e9218044eb81d30b2e06cc12d442b946e276c5168df90c8233942998f7709ea28c21eeca1114561d3490688190fca0cac1d8851514d506ae20884b505020584a128819102e20743f287fd0efa06ac04d84c106560e941e78b6506ce14221e7d2330d8209cc1ac8ac11e6a131ca3b43a587620bbc28a83590a1106ae25a94251036222c40b87fd15b6269426f83b10d82180497c8af2800f104c2928c591906104c292828114c610440b085211032206c46f87e50f36222c5ae800715d2026c3128367065610c41d8847b191a1b1ca228b1d06da10ec28c82c10b56096c98881d32e92321a003c41102c2148440d888b103a1df440c879b0fca237c37382ef0b0e0d640f28ae901361894195843103120ec40d585151296322464386cf2622076ca22800680eb149403a43738ad618d42fe4273a5625a74b5a4075850229d46488caf18d62dbc57d81610e1500d62098075006909261ac82ee806b09242928547006a293c5338a6314be07b60b19713096a205c40e87fd0efa28ac4d2835d02221aec2fc83b509961b1c36881ec806b09cc6048ca919060e2401a8cab0b162214902954316c100d63158c0907122d841ae82eb2a8600d43e48c930f6220ec6d1427384e614941b98c5909ae30021b9c2730822148440e881b2612222c1b983a510b6304c6cd881486e709cc208852106e60e96608940d177d0dce20882730a421af440d888b103a4c2431592310e5a0d6440a8ba2849314946358a75192232bc60b8a7b2ea6207498494d3178901d620980750a4a31ac1248c5c85030dbc14042498a4a297c6328c5902c218aca16881b111648c45d740ab9036222ca248bbf10b62f0203ac37308260f3c292842b06de1ca46548aed013615546418b610222299c38b80750046009cb4e8249015604647868f0f075a064424083dd1e0101d66418b610222277c53396af2d6a01d401283a5256202ac1d697a90902)) (q (ReplayFast.packedGroup 6 0x266a076c0ed1a1a12ac68740ed881a18dc22b87ef261a4a64bf987611acd01a66978d3719fe1b3c08e4063878e616403140658aaa00bc2ec89490a0e175c00f83bd078e0524031d779190500be00f83bd0b56141c032853500c6012c36f804f09de12c429985c7005e25fc4c589870d9e5dc41c78914805f141c00f8535077a16ac031804b0dbe013c27784b10b8e00bc1be8069267a206440d88df11164b3c4dd92d113e101a64ee89e113624ffc967402f805e007c1de85ab00ca012c024806880cb227445188a50b9222aa017c5070096013c0178ce880c726544e389ed0b9227f2017c05d24ad007e0e08171005e007c36f854500ab10643208ee9065a107cac5401f80c6015400f849d2caa019400a804b009e33a402f89c080cb018c02a8171003e175c24e957501c6155c2998065089245a40da925700cf052cb29885480cb173c2cd80ed074e052c42a4063805e12740e08067093a55d443481c100c610a442f4063805e151202ac171003e175c28786f90a0e00bc02a8e4b1dd2151202ac02f0a0e4bbc2a2402f893a007c2ec81710c7e20ac072802f00c6017c2eb81c130a23cf4232826b07ca0192017c6db117e18fc415817101ca0b041be81c1065a14dc29a801f0b561274aba96550352155c2ad9853044e100434786a7248e0ebc46e826b083e0e541f2840b06aa0574017977918d900be15a802f022a32b4387805516762a4c3d18d2e80ab055402a4115aaf6206440e88390f0621c464497f903460452017d7791a4200bc59c87a31a49089e07283e282e3007c2e796550dce2164113826d0aae127400a8117093a01244c1804b06964bbc21286510a8e151479e84cf02e109b624e9575003e09b4bd382270b9e21642eb86e703ca595421281c10ca2151c31f85350a6e002c2ab83df13062fdc00a804b00be045c79e834b13821d241d683f30a220fc4107932e84db089c00f85cf10b21274b2a8a2904da1b6c963855702d60ddc00a81170dd509b6321882b044e007c2e78859093a595421281c10ca2151c37381530aae005402580490036045c1a5898304da1d241d68503099e1512113c01f0b9e154c42c41718e92140c1d64065893a5b7c6c983af1055005600a856480c7595449c891d002901866078c2f186229444678c20803f0194b8d849d0a3210bc52a80e50892199c321801f00c259cc03182d7123a398c3844063acee0f0c012961c80c3039413a401fae36127428c842f14aa1124031801f00c259cc1e1406180be0184031885c80cb5c6c24e8519085e295422485650a1e14340b88061003e575c42e806482e35c6c24e842f0aca143c28681710a32295422480e5123a089cb39843387860094ac5442f8aa61c24217805f02ae001a217c5530e124dd4b8d4121823e0482215c11f1f3d104e28380768807118cb164401880226f40749844880349dc2ae895d0ccd03f607e895e8207405c08143e186de4a9414043dd8aae154c20943cf88021b6c1c2c6df0a7d01360268384874b39cc94388e286e70e741a940c3800e1592005c08b0016030a1b0d3a50a4a127441586c110b25b7c337863d2c52100c01285e100de491a19ec717274a4a94292882b0d820ebc42c402d848200b2195cab70452311a173c8e7057105d6531817514cd0b2e4ec87851b410af61e589a6856b28f41738bb08547154c0034261923612bc13085ed0c364afc60e42679912316413392ce85130d7c5b0426397e235dc2648c4484c31acc48d871f031b0634439425986be2e8a02acaa314662ac451284b300a9090e25a8c6916da29cc90686bb00e908de1c78a62844b50ac60b41ed91ba0ccc230931c83ab31745768b610dde32920dbc91b0c42483440c87e515f633141db8259295906ce6988c41199e13245f641ab964211d45b0419f935230920c6d2df1ce6315a084cc5b18ae2c640848c6282eb29b42568a6114ca47cc48b8e72806b0ba401a405585d21ee402a41218d9a519205ac1650d660bac1af871f007221cc2fd9432811b040438240358db202d2005c08d04a9001e00584130a4a31740058413000e00d40ba81211526089429a8aa30d7a161c36d85370b0a1c045588a89155e16ac43886b70c3a0edc2bc41218016104c00380350242057c38b852502ea02240b589c50a6a1af42c386db0a6e1c043bb95a71926329ca85818d18e1048601a8c090017104c003803502ea002c090418d87962402090c52514be149460081210a4a25a2090c5350d7a161c36d85370e02316c631867718ad002e20987170a4a001c01a8175011214d40b5800b02425c4c40b87fd031a299415a8a710d7a1b6c2c283e114d506362098007006a05d400581212e26205c3fe87170a4a022429a816b031a16240cf82b51781022631f80892209067eb89881d261213246cd94d2831b5c4c40e93090d7a0bbc36d858507c20d64a698bba8243298c29a8ac72f8e207498481208017293c602853502c25b9c40b8805180e2e8c4668c130d7a1b6c2c2800b181905d60ba8a670a4a05d4604815f02d61c5c65489c50a6a1af429b8777020215540db41758a4a05d462c8b590d76297c6008535175e5d7462d417582d614d45638175145628f45278a6314ca1aec1ae82eb0db23a8a0bacac702c25b8c40b881d0ffa4c240908175031a376c2c486bb170a5d745e0418d8d7a) (q (ReplayFast.packedGroup 6 0x463c4d786f480d3155c8cc406783523a7c0338bcf17b20bcc115809e805753c4015966c80cf06a403387e31b4e525404f4067835203dc07f8da6801b56f497e9599001a3622029c0f329f60bf4089403f8b422d7a00bc3830da6005c40d968d0bf617cc3e78338806b058cae3402f806a00bc00f93db16b100d6017803527b600fc36d88bf0a6e003c00f8a5f00a6019c62b847f18c1019e31f86db12b60da41c98ae501420422029c01f0a6e00fc52f86db117e003c250855d0aaa1564029895b06d20e4c5728109047e171c1ec4053aeaa0df40e0826107265a5c02395672b1e04c438497f90fe60d0423940478eba0d0c854403f8c7e1b6c86285590af900d600f8c6b006a0ba45e24035805e104425a86b30e1e003c00f891b06b208941b48ca103f62bec40c8817047e237c3f29701264a333466286dd2d1500be359800f003e32bc36d88bf0a6e0df4017803518b6272c5c18d05186e1884206858505d601ac6a981e71682258c580403586fa1acc38784b312ae31745338c0916c21614310828905d6476403381ab10f221ccb80922306b62fac2478ae0805f1b6c45f83930a6e18fc007801f005e171c4ba92c50102075405084a107b100be64986b30e1e12cc0178175176e329c01a8b20805f2c2c1058b77170e28cc5a9863b0796047c023400f8a0e00bc384800f0aba055cb62866e801f141c01786df0e1a1a34ad2800f0185008e31282e4801f008c299800f0a0e00bc386870906321a9c1de801f08f600fc029841100d2298c636829d16ba2ecc44388850da60e3c17487bb256e06ec18a819b0b4501a625a920d10321f94b3083b7296e29ac03a8bba80a731c45338c83194a126c5db403f805e07cc656802f004607cc00f8c8f04862f0a011c533001e141c36f802f0e1a1a34ad2868f03e60ef429a80070aca11ec0118d791aa2363c1d28d1e8047324465781b7123627dc1ac87a90449003e29a801f18d6141c36f802f0e1a1a34ad286a70d1e1c240f983bd0a6a007c01f8533004619bcc0e84a10946001c00784ef14be014c1ce80c111ed014ec0e866f0c8627dc029927500d225d403c8489298e078a03cd31b17524f4c0548cf280d3100c012802b017e5282029c22300a60ae420180250841003e0a68853030a04a49be96150472008400780bf06ae018e1ce89070571008e01f85070dbe00bc386868d2b4a1c240f9801f045a008c0a6894900d1008e017870d0d1a141c36f84ef007e14cc00f81c1012625d41ea802324c601e421f8ec505fe0ea42338a5e804700bc386868d0dbe141c27785330d1e1c240f9801f038201a411684a300c624f41d4842306ae008c93c4093805e1c3434685070dbe13bc384822d007e14cc35381f3077a007c0e0800f00f245e40314079805e141c0f9801f00d314bc2b2406389460aca01fc507005e1c24731803e801f003c8448cef19f6338c5428b73183e12d43678631270d003e4ad800f00c63172007ca7901ce003a031c18d0e4100fe017855d0cdd00be01f801f18ba00bc283806900f200fc2e3801f0a66018c67d8ce3150a337436784b52f625dc2031c01f0a6601e401f85c700c6316462b8e731036297c631888b2f6e1b3ca9b8ae511ba279a031c093003e14bc03191be812700fc00f835901da256a03cc01f0a6a31ac01fc02f0a0e00fc034ce5700cb155c0034045a4fa5e0a01fc02f0b8e175c2ec83bd0dbe141c00f81c10a5e14cc01f837500c61594032866101d224f4b628255008a052c66d40658a5e175c1e385d90b8e239c03280e31365019e31086710e3d019603c925702960dec67483db004a00ac053984280c7007c1ba85330bb20ef40e084a30cca197c1d9837b047e09a413e82f503d500fe00f852f0a0e14cc03183bd0bae0f1c01786e70b8e079429a86df099e07042a3806502d6019c0348565283a024c33080e92d8a0ecc022814b09de45a4222803f033a0b2c53184af14e5024e473809301c609fc46991b12e8646da049c8e70bae1764373807924ae029c099814b122209fc123955111a6281460d91bb15362042034c06500ce05ac00f852f094615740538d8a80cf05ac00f852f0382019c251865f0aba0ecc6c540678a0e14cc2e385d7004a0f6c017856500d2055c03340698bae17644a982ab2d8a037421d88e70125019600f852f077a175c1e3802f0bb2141c076856500ca04540a582ab1365019601785072a4214cc2eb85c70dbe25040348064822b00bc00f852f0a0e03b42b285330bae171c36f802507b613bc6748325008903b6a90801f0a0e14cc2eb85c70dbe0704251865f076603b401280210496023c1ed83550d4604f49bd84ee81db141c00f852f0a6600bc2eb85c70dbe250403480650aba362a032c5070a6600bc2eb85d90b8e14d436f8565283a01940748913127a529a034d2b102d20f6c166406591ce0d541a991fb073a241c1734063803e0ef42eb83c70b8e14d40e0853300c6155c72b9095195e16ac641806900ca3434bd28d1480d335ccbd28d6680cb329430e86cf0ad618dc20685ab0d6e4b441db88291d2247c43ee8841259e1d842ca823306fa11540f88fe12932072c43a4063805e141c0618533005e175c2e385ab077a14d4283801f038211ec25185551cae4254032806319d20f248b48473046601a40768d751af235b468b86330c42) (ReplayFast.packedGroup 6 0x35fc6c086130169017e6488c6b076e017c04980d3902e1ff403a4093a41a31aa03ac4b51349017e5ba861d17020edc208890b121e15a490685c926c652b440c88170b56085c1fa87e50ffa10b4a3d84cd08f6034c0a087530f16017c30b86530c4e199c5ce405f838a094c0ee402380f2322c02f80230a7e024c0a3802300be320c1f0815518b22d746468a63158e1abc0ea8075176505569d285250d825e542a24023828e00040a3809300be320c1f08327155a008c321836d067a441429987f30232028424996ca80470e74299802318b20cf41b0967702a9008e5748a63163a008c63641478b0e024c6418147003e003c62c8157035f075499e84b71521055e40d888b25f232220a3c05f1cae14a4abb80668127324402fc09300be031e0508e5680bf024c03c8c8b00070bbcabb88810db61af438b863f0b0e395c09483970a524f7c1a0833f030a0b6c06382f11b96070c29e80032672074402f4107a03e5b12049cc830126321c083872f01420002083c56916ba2ecc1748aad191a1c4c1ac836f00022ba429a840f158e1eba049cc8314c6058403c8c8b155a0c9c38b86c1271e51b4000852501122b8c1398f2a80f301e41b7872f00f255dc1408525000101e60498c8700f219440838881028d041e3608107274a0002083c6c100f219441399489028d01e603c800100f2024c6438c83064e2ab436093a504e60f4487040798126321c6418c9100f206e46488c8300f232149198bb314c608dc0b081ad284501e6b2a80791766298c11b816104cd024e0498c91020e32142ba86510226055c1c9931301420c9c55685db1a7646b20abc651028f0b740bd804e82271944b2a8537136e104c00380f701ea54540ab41078126320c2ba865115d2324408388df022658640d741138f36220458e823505860bbc1ac90bd16b9041e5748651020e220416e81131639041e531886b0aea194464696190d564af464097d70906105438e4093828e320c04981e715d216b46448c830c56184c2b48a6303d222243f287a5107e041c62c84850822185ca0f8251086107a696a8bb2820f1b742d5862b0e2e1fc441f81070586195c58e82450c924ecc9338255079226ac63641078c561c5c0838c6d0832499c32383d3046607c458e83910525079e30981e7109e1f5c0d741e78c56551432d943f18b22ba463682c308320f4c58e41cf88320f4a0d7cae926222d72049c62b191a1cd42db8889107e55140498c58828f184c64281af191a1aac2db81470f12213c3eb857b16ba076c5744147991a251c4a58ae9058a0b1c5ae85b70d561b1c31581db262220bc421884d1052051c1f891f12f32160a0d7c6131906595462c8411035e2ba45ae809b14c6075440c88df0fca4c4432b8430835f31645748b5d01360d9c0ed8a6304b61e740ea4093884a184c2b4862b0e221b1c39a86ab0b6e46243648889110a21b427b84ff09fa0ec446f8839107e4adc049857b0cb207e43c4847b090e0a7c0d781e70816105c22587d1077226644d681cf1371079e428851d049e12e446387d083c71ab435786ab16f5077ea5595cf000d07560b082968397173c3354157864a270425481570ac9061616c81850cd906ee2d5894c82e306dcabb8399178a28f40b88ba2836f2cfc0db862b101230fc1c3976f03bd06de31581b7191a30fc538976f195506de38b946d0d1e5d441ce833506fa1b041b7823f0b1651444428c87256e31d47398ca4835709c415341a38c9e18e20cdd42d0a42104462c418d990e19e45d9418581c20ff20bbc16505d60d7c3ac957a82eb2c9c035417186620e240af816b21dd0556292849d274a0cf41b08b550d1e1814b35835681cf0e7445440198032039a050c0190141005600c8014829f00641ee402d803200b2003c019000d053600c82a2829300641e6413380320a0a094c0190b09047600c82aa80bf00644a0405d80322492025c05508d5012626c86b080372184679834303ed006600c805f00ba06d200cc01b003205a4024804b1752226a08bc36f06a904560f4839c80cb04e403241138586013a084c7171cae02ee32180ba820f18b4a6a40f78db650e207ac6db28dd03b6bed8cb881cf0954120823c81872d7c5da831f193902fe37081fd072902ee46e89f706660b4c6e28e8d080e1cf2054c35905de136a053c731268502862ab82a2813f1dd463540938432087432d4017802e28f2040d11f1c5643ba03fc32d017501e636e85c5228101ae16e804e809b1aec25a86d305d20132033c54108320db416d4065841e0c3c4a7404f809e0194885404f80ce436402791952b06020404f4067809e46540ae94ab1bcd0036ade800d00425722027c4f10352013c8cc80671eba22cc035818323160004b29807880cf4664278804f1d3e020486c8de702ee462c000807f00ce464a03fd5bd001a0084203936d0e11019e74f87e3213a0bcc7e68067009e15241f880f5099e134c29f853d231e114c325846f00fe116c2128a8c8103466402794950b02041c81e81812316000403cc14f079d01ae885809f24ba22ca032c1b9009f4664035804f213a012c278806480d303fc9ee404fa332013c2aa9192809f01e402780692332045c00340798aa64662027c0692216027c8cc804f00d7154c8ca404fa07a01a488580d700ce466474f84f107e20bcc0038fcd009e))))) (q (q (q (ReplayFast.packedGroup 6 0x33c0d4875c8317299c5db811f192505560dc96d1078e055a0a9d13d02aa026c212938f2da20f1c0a941578aba26ca0aac425062e44f204fc7331802317462c8a5f013e4da433e80ee82a72bc49ae8ae8829b553cbaa866e818303043208290827305cc64d40538272014a044c719011104d6365813481bf11dc06f41498a6a000203fc08f00fd006634d8018828f0284295414183c60be201cc55f007104d635686f281bf037c1fd413395f20b6a06bc1f701ae0d1450d4125a0d20bec8d740d78616035a091d3c7089d03260648efb05e503ce157969681af45dc18590ad061e4682064c4bf12ee2e3a04cc6df00221c1202bc3250369003600681e701924462006c15500ae151c04c800d009258ec02b40998372480a02bc155237a00340a090ab1d92015c26991b50132074400690492c7e129c0a9409983ce00340a081c90d620534534405782aa46f40a090ab001a4124079805701ae0494104812306020264b1e81c88133003476481dd05e6037404c89848247015c0aa91bd028242ac006904901e646fc099812301425e02099c14103ce07a2092c05702aa46f40a090ab001a412409a80330086049206bc05702aa46f40a090ab001a412409a80330086035c092c5831022062cbc040d7a33e05548de814121560034824813501ae46ccbb58501101620343b5876708720c6ca94405782aa46f40a090ab001a4124079813500ae0fc41f683f507ce051c8dc91b3238246d40248149233e04cc09287730eda1f0c3b381571daa225c27d832082af56342218441130904ce0a090ab1d920c3c099917482ab05540ab41e983ba07220f3d639237d07760068ec903a30bcc12b415782ae46fa0e6c6b102af055c29586bd0001071e229853c801b573c006418b814246fa006d5c10019055e396852a801b52ac76490e90ffe46fc003800d223246fc00381412156063c9018a6882ab154c8df41539d0243a20a0c14100d2054a0a0c1530fc641248748d131d02038c46a40d7a33e08540a09158819f0084b1b40c981ae033c06491b91ed216d47ec41538fc6235c58785268283467c764820f043208748ba918b028247020a3c3e707da46d41d191b2828353c401481c682670e8c2cc962b0b3e07348bc825481db32ec1c78bb8807700ec49840a98a9632e201dca69028e321401d81330a720e5c1be81290152050465140a9815203b20a0d42d103621f440e878318e629a405881a51962186c9ca89be815300ec1cb863f14d21c644db86bd05de06149ef80590202569c6428b4302222d8a01dc13314d214e40a98ca3007602a463985a3181620749848434807704cc0a0853902a6328c389828514d255dc45a82dd007638a46398cb515de10546c885a280771af44db85390dc64d9c0aa943b0076139c1ff4155a7be0bba0a9c14714d1050665c8539196a18546428ca318e6152c4ea413394d204cc591893111020504605413382662c8c0768931110232d4084c2ef02120dc2076c4cf01d904ce59181b9026629a40a98d9f12e251720a9c6e3258d051e0b08ca2826704cc1b2861514d221fc5dc414186ca057c651820d177104ce4988b2314d21b8c65c96b106fa32141778bb919460d6441040e582664daa052c78303520692012ce11014a107401280e504ee4f1c17f813708924a6c1e140938c960e8201cc563000d00de01b816b0452024c4ec837502aa2764295837521cd00de01b805f0aea00e40a3801f093a0504292833d10b20d84b3b84332dbd05062ba805f006e1c6c01c8147028212740a99794828f00e401b805f0aea051c29597950281051e01c803700be019c00041418282324201cc0370e36017c11f832f192200e41f081419c12336423f8c7e807300dc38d805f047e0cbc2a04015a956573c00a403780be32445b7809319a600dc30984b519b204441b59395275e29d443e83b102c227543bd818718fe06a40a69540806f32445b78037012600e41ac89d9047e14aca51811120d1024e59f824900be2cfcb2a8092806f2dbc57d8367006e024e5b78039192100de59f805f2caa00dc50e82dd1b1a0dec8c54039997604444b08a74806f017c01c8037039e2dbc64884b50aea24b43898c7f082a2f14666956b0a3900de02f8039039e2cfc63f805f0072091401b87170c92095464886dd0282024c6694141acaa32ea049c62d0c26102c739848310321fc441f845707921e349d940398126305a01bcb6f0126324425a805f006e314462a861306563b940889395275e00e452e896110fa0ec420a8c490ef630b4248827a806f2dbc64884b50aea24b402f814119b2186c01b81472ade05845474147896a051c088939506d64ebc547896110f221f401c83b11a3a1ff43bd840b0996062c0c3826909e202540d480072d09051e20a836b007100de6488cd90c3605045b78575125a051c38f88790f62055c0ed81d1006e2f520e8cb6f192233642ba892d0c36051cbb141c590e64b7c73941578c36051c4ea8afe828f0da457d4141839e017a049ca75028e0cc40b581651922017c777809316de04442138961160614941b890e68127051c7778c91066205ac0b2814106f2024a0a3c33102d60594648805f028e27640a083750127024c0aac0a121cd051e5b7811106ba25846698cbb2caa06da0a0c33113b250bc4b0881b1a960d8cc0f40939716) (ReplayFast.packedGroup 6 0x24c38986bd2aee22041778a11143e0d6404c8a2b296a0c6435d811100ea29ac27583088127299c2a08a75096a024c53980c72775024e53a8093018f1b4c51e4093839e04cc5378a1f14ea4ef497287971096221495b851f0a3a05742fd85eb01ce284456287e90b56513c6bd967303a609740be825e80a30154000403594c6015400b8035000229bc29f81c714c210645348a6714ca13cc25a864b0126284430c804b14e61accb8193032e1621e43fe972a80971c6c1778dff0682095201aca6300aa29945338017006a14f438d8419039e19041978269026608cc5088a730d664f0453a812914561f6430f8a6a806b01545328a63002e29c401a8a6108321c6c0de9683079216ac1eb8134806b29943658a6914ce13cc73982bd102e206c536888b300e29d437084d4802f298c02a8a4f006a005c028804b14e61acc5328a6f0e3229a453389c31006208c432921908f65f649f5853d0b5606f495e83c914e24894aba86d514d9012e5378db30e32161c0254051806a29bc00b8a4f14c6299c29c8a611ce6207498486e3117e0df4b268a2a806b00d400bc05514ce29d4527801714d100d602a8a63006a01445338a732e0621cc96f84b5264e031629c8a6080a3298c5278db314c6015401a8a670dc6293c35e8051145500d65348a6514ce293c01a88170ffa1e645154055818e298402a8a7314c6031453a8a671ce6205c416853514ca1acc0758a6f003e1274bec8a71028a0f5c2d58b1481d7031c530805514e6298c2a68a66818f031429b8a74818b298c02a8a730d66299c9e08a6505c2605c4ed8a6f003e29c202aca632caa29c4356805514ea299c29b8a2b14c2105429a814514110156b2a8a7114c60154533853313b6298202ac525271e59540a28a6314e21ab42928a6714d646245378859145601548ce8a6080ab1c5c02a40b780861c2204ed6c52da206e4b2181b5023a031c018809d014203acb688b55271e010433a8e2518c9027601880c7036a03acb68964303725b1421d866f11ce0c8c2f0805781424e3a018c11b036a5b44b21811d00ae5b140dc803100fb02848d740318286013c06e812d01d603140dc815502ae028403e8031043226141bd94df049a472414682c9013a1e9c77f80b7043241a48f2813f08fa1eb20abc0a11fdd0556027812d1ee63c2c791813f006608640dc80a10ab626147bb837b29be0fc41268f6d051a1eb20a1c1b9014212fa063c1b52da2590c08e81b900ae031c08d855b037226dc0a185370db603ac3bb87090d7e028400a98330c8a055c29a81550b3e561a0abd69d097d05560dc87770d7e1c2429b86db01d6028400a98330c8a043c95884be82872204050816b02a9031e08d96d12c8604740dc80c701422612063d6c500ae5b440dc9643036a047406e9635018e0dd41bd823f07821c24b1c814307560264382827d0b3a055c1ce884882af0dec0d1854482870dec07580dd2da21a1c35f82a902ae050ca6f84be82af1d3c1ce91c9136627ac635415586ea2b740bc40fbadee0efa068cfd701a206047dd90ff05164422068d03b206a0a2c7c440cba4ba4db407d8350813b0344146875f0139021ea4e80872c39017e02f8cf6802b155c007801f0086395c38485ab0b8e005462c8c8300f6055440d887d2fce2d7200ac01f0086155c0658e57002a1d3cbbc414daef226cc62c40cb801e1b6c2a24043864a495c0e0815300861bec37b865f01960ca413240cb82a6128c021865f003e07041d980072b4e2182021c043045a032c0a984a3003e070424b816b09a20aca065d5a702a6128c00380430cc6070400f83b310c1010e0a98007008659c40644043ab4e05340658042829b1b9c0f240cb801e559a021c00723da001c021821b042e08448a5821f22c9010e00380430696054c00f800f0dce151c32880cb17a605340ab96790b1e16fc1fa83ef23a5010e0218bda82af001c5e9834b0dce151c6d682ad23d25de4998414d8ca2586c0a68dad0aea0fa42e040cb869644dc5eb91091f760fd4065881126621584b0d87b282ab48340d74153800e1592072c63f01c9012e025853c80cf0bbc72b852915f2019c1b8410f8b525a7c2d3407180e2043c5c74025867a4ce4b3b8024821f01c43de81d080e31cbc3de872b0d0e4e3c38b95c106860d240cb82f31d5e5924b64836100e201bc03680c5297219d40f3851709ba54145d292b107865b7c15d85a5040a1f9c32e40538046320c15293ca80834e3c38b842502a61cbc72b836f03c60554179827704f20104087961f01c65b44b789839036a0f1c0a58c83054a3eac86b90d121e2403c86f90f520f6032c1f68052821f077489e404182a61cbc0aa827904ee1c5c17981e303ba395c1268425271e055c8138fbb221230ec87e810f02220104065821303c24494baa974b03cf159400041e1876e0ed40f0415782aa078c212938f2da260e4bbd415582a61cbc1b78e57084a4e3c0aa96f5078a00040ab81e32ecd05560f18425271e055443041e3884a573c0f141dd884a06a40ee81e3ab82046c08c806d115907760a9872f06de05ac0d48dec82a710940a981a903ba054c0d4976702a606a4ae08b8e819f054c0d48425019e0776a9a81d1950237b2067c15303525d9c0a981ad03524e3c06781c915de2d8c658874d19090726a558564819f054c3f195c10232)) (q (ReplayFast.packedGroup 6 0x114602846d1811011600b81ad00a6015c38b82eb02be4f84ae687cd02161dec0c4809500be0e6c321893305a60614022405f802606e40b5889e80af1c5c1be81ed024d00d634a82ef0026014c04986bd0e2e0fe400981b9002e00d40d690290222004c03c82cf28bd00d602986bd00ae1b7c00887010b56004c00b8cb1190a00d46518c5f02c250b4026881902e2237c9888aee80af004c29f8053803a1b6c38b86bd00a603f44db8013059e005c0b58057035a3ffc088805f1bfe5ac429c8b1d180a31b403a877e80bf014c167816b003a1b6c38b86bd01fa26dc00b8057035a3ffc0888c8306fa014c167816b003a1b6c38b86bd01fa26dc00b8057035a3ffc088805f0a723014636807505d60cdc98a93f280bf0df402982cf02d6007436d87170d7a03f44db801700ae06b47ff811100e20d7402f407182d626dc35e87170db6040c8368017180e047c5d1405f85d61f7c640405780a600740098c0b007632546518be705d637fc1be898c80a7004c02980010007004c00140538026005c0128053199e32d4654957715ea0d9c02ac46d0045014e0098017004a1c5c0298cb70076325465186bd0db655dc4408161020637fc57788b505ba2ee41b3811f21324f7c8374053802600044409577002e0094029805500ae348c0b0853902e6571c40b87fd0f32008a02bd577110201aa02ac0130372005c38b8c71195606b429c86bd0db655dc440810305ba604c0c5908080a7004c0dc8017004a120c0288cab035a55dc44082dd1642604c05891072d2e3eba028c41509061c7400b4041823a420c7d881a122190096373801d8002004e012801d0c7e0cf4050804118ba007401280a10c7e11e439793df067a14d40208c5b271e5dfc0298e5701122e3cae7855b1e5a004c27a84c71506058480740299a1633f461184c917950076014801d195100de36d81b2803b01440148037003901460128029006e0f840ba80d914ae0c9c8d74029814200a401b802500a205ac02990f90a6a05840b195d300ee5df45294051a71e00a401b83e100a201c404e96c72e1e157471240518052014c0128041006e14d403b8c5b23d213d4633403782260092014c0a10052595401b40298052028401bc04118c900a629280292796149402993a50d821ef403895cf2c862bd45b480c7197d00a60b08016804b01442928053010e00a425a8051254a0d6402f805500ae005c0a28161284a207440d877d1116216c01b811116ae2da41b78024806f4a941ac8525006e0154807818702d606a4038408780a2149401b805502fe41a203ac02316ba0d74602405180a202843974037806e077cae781c880a30d6402a802900ae021c1b7802300a2483403a8af101362d9203ac8170ffa20643f28411076e130403a8ada80a312d40a08c6716b22b94630811103b60144a128819102e237c3fe87b12f3a4c42043c35900be00a404b80871801025e014805f012e12d402b809f16ae30341db82cf01a65b8a04fc02900be021e1678086812f30140b18087810e014202fc055167d00de0148057006e00a402f803900aa0f8404b801702c2027c57b815506ce124409c8c7a813f00a402f83e10046015402b80ab13b6127424b899c812f00a402f80230072010425a805516d6005ca12881b1116216c5b4849d16b1017e01c802902d65f0400b4055acaa00a402b80551cae154c00782ef000e02dc1ac81a90b56017c3898017158e05840ea8817103a1df40c3809716ba063464040978b9204fa02fc05f18b2005c5ac804d175d015602b96550dce00a404f8055002e05845ac8c59127e250c6308c650d720d9c08881db0336206440b881d0f361df404b8143030d027eb2a802900ae015402f8ae518ca0f84177862b06b2027a043c815262a066a012c717254a14941b0802510b100a604380cf00520574952852502f9021e014819700ae3294b68811918ba149404382a882332bb4641874d16c1033e0508c832caa00a402b8119019e317208cca13146500a664183e102d6065c02b815d254a14940ab885914520cf413b96df0cde58a4014811903450576050815c83470e6c5b082cf024e044480341978072065c1f08157093a05720cbc03902ba157401c8e57254a05f6038837082af16bc654815702bb010462e4157a54a06dc1b841558082319a0a2d3a12849026e04d8111117a005a01bc037198902ae00b84b501565092043d61d11de021a084c1090729050e0ed87d70f624c4418483070b7616e417487c0821f4d9c064407382c24d84ae34027825e04c40398029004e07fc087413f82222d9209cd2a50a4a32340bf83711ce601c440e81a92e2104d69d389968167234c05941338272013a096c2ed070212dc43397d5096e5e7a08ecbe5032a0bda08dc391034d04360868b2c806b109401a407f8c9e01fa070c71b08c203841b680c081d70bcc5d440b386ee0032040c0b30101039e3f18dec818f07bc4c740c585de0002049ccaf1976005c5b7835908da324200bca67002e297c531805114e64e4c00b8a5f27b2298a028c05114d2005c52f805581420102028c547002e297c01ac5290081005e00b805514c600d40288093018a298c02a8017006a01440498a671ce6206c43e80c714e65c0c5378129145629ac30d9394818f298c53380551ce6205c3d887fd1032105400b803500a2) (q (ReplayFast.packedGroup 6 0x20445f8017026604ac9b394991c6902060858081262614d429b811b177d042e29a8537014204e40b0810f160a43e4c14810a8273028404093130a6a14dc5138ac915162a9408791c91fde0a3cbfe95708237046c5594081802e14d403b80a10a6e016404092d7160904ce29a808100be05aa02cc0592932001a093d37d0ed24dea08ed13d26164722009c03111d6322c58e801318d9046e6ab8b451a220b8c6b74055816212dc20a85230142015208cc74100bf046c08c853700be1b8437181270c9a091400b80a1023a0adc15d81f12ce2012c03b82d1198e31e44e88ca8824f046c08c85370dc64b5c9b38017024b0284582411d8232091432685370dc24d5c15f8221276e080a08dc1190a6e1b8c34b947d0116005c040c081293605ba086c10d019d017e08d805f0dc6325202fc05f0db61b8c38c811d072614dc04f8c9d15d6005c6378c930d5207b41178c9a823b1d04371811d0db61b8c19380c3234504765328b1f07162ed2045c08b26ce0d5a085c0250101017e37186db049a047402f863f0dc22ed464c8b1f046a005c1c58c9d176a030c5af82e90326042c2d582c10cd1047634b936b049a019208dc54702331b6c000411783ea2312089c065022303d400640ed8c8608ec46e8471126501ae076806a81170914045410d961a2ec45db862315bd042e31a86d72d51000e001831c8153000c054410980062b72081c0031ac103f6001826280f7000c03d40f78006264207ac0030a3503c6001973a81df000c5f940ed800648d206cc003228503560018cc281a7000c1bb40cf80062f0a066c0031655031e0018c2a818b000c62940bf800614aa059c00317fd02b60018c148157000c63e409f8006327a04ec0031791026e0018b72812f000c5c9409580063532049c00317bd02460018d42811f000c5bf4089800614b2043c00306e90216001814680f3000c65c407580063352038d7030ba64b22033c8e7010a5f32032c00306f5011e02381f6806b3eec032816b006a07dc023818103063e242c08f08806b1f8c01a40659f761d747d587e315ad01669a694990ac9015640c881d0fe21e0c22c81a508f606a42b2404bace2593c2b24035961e0e32019c0030a66053c2a38023002e00942ae855b006a00cc58787e3130900ce01a800d004a593cb4e816b02da133c85c91e9160a3fbc8f2834d019a0fc402580832c961604b0f8e5d02d2049483491af01e200cc032917f24da0154bbc928107c9015609d8501267e225a025c3f7130900d6012806927be593c58240318006323a012c025001a4f7c0188bf52ece08ac47b4031a9d22c3c47b402586b20092016c0031959009637285810d61008e00b80030046053c06487648047000c0a780e70006052c018401d896e13dc2a74013af6a21ec41f87f10c2a120cab782870cfe20da004c0031b2a17bc60740058166000e00980010006001436d86bd00b1001600186bd00261c5c1c280fc8007004c001801d1735000e004816b00060014009800111020b740128359068637fc01d8023009e0354593846d27cd00960028003002600240b5800111020b7436d86bd003a06e438b80fd004a3752004c01300021af438b853f0dbe0ca4a4981690a8205ac00e81b900aa03141a1834701320044137925d0202023c234898311ee0022012c03527cd007600981b900aa001400e85cb06e205ac16790c0803b004c00e802d0a7e14f43258025000a0c9405693eb009500b600e80051502004c0dc8055005a0dc400880231cae14a42238dee805b0bbc00e4025803a1af4012809905dd009600e8013000614fc07b80770059000e012803516d6001400982ef06e2000c033854080bf0b74099400580be0014009853e80bf007400280132aee16bc02f845f1c29017e00e86db2aee00140098b9080bb06b400b401988ca1baa002c0190d1e0014a36816a800b0064347872d00321a3c34b8059002606e44c080190d1e1a5c02c80050e560dbc1678539002600ec0dc805d094a1254008800080bb22fc0848148800b0dbc009805d04ee150402e8bfd002606e41cc93770009017600981b907321eac44f40598e2e0dfa00cc01300320002016c03516d10066009805f00e255dc2d784bd0a52139401686452626006405f805c805b017c00995770dc61c5c35e837f00b20bbc00880710372545425e84bb005a03d42d7852902d6260413c8277088e0a6c2c6937880bf017c25e801d00e31c5c35e86df0385017e02f8071002606e41cc80550f560b3c8614071847e045a02fc71702d605a4048836f27a2020c08a816680af046c0864055802600d44df40539c6a005a026d4e308e100d60098035000101160bd8c8a806b011401a923306b2004c0dc801700a605ac16793ef0026005c6058ca301da0bac0778c84808b00d49c792330026005c35e8053008a013465181610a7e150436f80110e02008c29485c5285a073c659881b16461b3cbc8404d802e014c0d6801303721af438b853f0dbe0dfcbb98022808b48cc0098053012500d6029801305de024c026804505de0d6400b8055008a00d417783590b0e2edcabb8017071e0ba464188c1194e5fa41dd92ce809b004c642801300a632ec00b8ca3009a2ee2022c03505de0d642c38013002e014c0228cbb1966302c36782eb2b42019c6394045806a0bbc1b88359002e) (ReplayFast.packedGroup 6 0x27a010c09301de2eec04e8e73295a205c17e8830803b025c04d808f26c648742e4400b80121ccc641802f005900261eb8a5700160074010800880170f5c0668a57003a14d4005401d955a040c6ed80b5101d002e00e837d019a0e4c0058539037d002e6258aad14ae040c1eb80cd0196270c3d0871908a601ec470863b0162009c00583590bda0a6411f829503e202fc0dc94a30582034200ec01d019b2cfc556810314ae0e7c9dd40cb800e00fa063c7950d29001e3288006802b005434a40c581da1a52033c0670d29018e03186948087010c34a40b7816e1a52061c0e10d29030606086948177072c34a40b392661a52057c0bb0d29007e00f8694801f003c34a402f805e1a52055c2010d29029e0f68694814b237434a409188e61a5203cc1370d2901d6057869480e7239c34a4071880a1a52035c2d10d29018610f869480bf241c34a405d82521a5202dd2910d290166199869480ab0cbc34a40519bf21a52027c3970d29012e0e08694808f49dc34a40458c861a5201fc63f0d2900f616986948077127434a403789461a5201ac66f0d29009e6258103037e04343118adb063e2bda004c0c302060f5c0538d870012332c01a86b5004e4f0459f402787ae009c31f8003005214dc050841b189606fc0588fee806b040c06183d70012332c0538d8716d61b2c0488aad004e5ccc27a81ba80130024401803516d627bc5a74035a80221cc96f943c8043030c0108b6b169e0f5c01a8ccb09ee223a01ac3590206030c084802116d61aa401a8d870122009c0728c4b0c7e04645a783d7023e000cb998537083616ac0df88cf0162016c5b34035a6a2040a010c36b0205001e00380b3004e00dc01080350d29008629b8393004100d601a8016806f000c0238000806b2c8c59087391631009e0598007019a008432583a1000e005c5908021000e2b64a58887325be50f422e4021800e1a540108615004e00d400b8037103621f49ca8b08806f001c9f9943d166600cc5984035800e2c82013c00716421a5400380511635008600380cc803b000c00040198032364a009c12f026201b40104007802614dc0038bb10a6a14dc63786d9002e1a54055861518e212dc0b087f516b5001e0038047002e004c29b82850d2a104c02c853506fa046405880a10e8600dc01380350856007201ac017192605849f98035014a207201bc0b10d2a104c29a804706fa0a1447e8037176a32640fa8fc2806f1a54209801d05c60154653401d8d2a104c02a8bb6802700ec1428695002e004c16e801d00d6013c161817315be01c4022401d802e1a5429c803d050a0b7434a861502ea013c691848300c21fb422c4013800e011c00b803b0e860df41428695003a14e401e861511d65ed443d8873107e4b7c01b942f002500de1428c71287e00dc2d581f103325024653403d805a02ac6a08030803b001c02387430a7a0e8434a8077002e00ec00e803d027a02240dc805f020900f619295672486022439b403b96c601e435a86950c2a29a401d8c95015201cc651401d803a001a012c0850f1d00760238343069a528c02381b906860732003c01d000e017429e401d804a001c34a805d0232192c1d080c506fa0c9c03b82850096005c00e8079020600f404f401d8d525ed400e8879192a2ee45b187bb0241007635497b510f221cc96f801d00ea00fa00ecbb5003a2eda03ac82d0d52045c37882de804b0a14012806a800f005c29b869500ba01dc1428059064e001c0818fd5016202aa012c80100e9001e142869500ba01dc29b8017000e012c354861500b2000c0128343001a0dac5b08b5f06062d6a012d49b0aae1d92003c007004a08c46f6405d8a6a00ec0dc80bf00ba44f202ac16100a9031629b9786802b00540a94095ab4e570404a8356816b059405a835f05d617b42f5833b262a5afa05ec0a12ecd02ce08c92c6808f011c36d80032f0d02660808098808f011c043804702d6000c05f81b91b25011e02384e10db61d143028397262612340938312808f1b6c3a2864b2d62000c05981b9008e000c1cb80b30372004401d86db0e8a18141ab86a3027a13bc1929255017e6042023c35900064d9c05f8047002d02ce9db86db0e8a192c30296b12626000c38c93e529060d3c103936706524ac43518169010602cc05f80bd062206e406b40bd819658d467940b38e025f442774021804202f204ac68f0d2e0fac09e4091967e040c52b8aad2e9a030a040c0df03b1005629b801480f707149f6407580ca0032030d2b70e962e9c993405fa8fa5a5cc08405b804e3e7a025c01716522f041c58075009655e4442874b00b62daa025ccd700ea005c5b5805b10e64b7c000853718f64fcc65540378fd61e7c31780b1251d00a61c9800280134adc3a585d08007020438c800303da5ac402f80048007005c04096b100be1b14050864d2d464c4c29a85370266000c03b804b005203dc01b800900f602442d980948013002403080c5271a031a030c16521de43dc1c084f5016500de07e8c82805303640148c8303ae0c140cf84b3006e01845f78d7105da04d2030cc83271a2cba01bcc0f271a310a014c615006e00a461a88e1185100a660786150b66018475b88e1005100de0b290f8800703643628ccf177e000c6a38037021613240968d268217303c6138c3923f230ca040c5350a6e)))) (q (q (ReplayFast.packedGroup 5 0x560c01d4007800e0fdc01d4007807600ac00680270016001c0128049002e00cc96b8124804b587c01980a1009a10f4013800902da0454012402b807605ac00696d10142156c01d800b000e4ac4015803902990126006855b007605b4050800b01ba0bccafd87db2da24ac422683bf029900ee011800c80731144015c0fb004100962ad834d06860284041803b1cba587c384802b0099002e006855d002e003401c80030015003600080bf002e00340dc800a801b003401280490e6606e49e9808502da005cbb382f30239012602181b91976612c042913c8087001c0b54025801a05ac1a183490e360252006c00d2b4e010a006c04300921f8c00681b9002e0164847911300b636dc186911f073a0ac4012405b802e2f1406780b9176d016600b81ad015101260038026808706e40e6403d81920672005cefb001500ee071924880631c6c009400380064f7c2ac816d00621574001803b01f2124c01e804302d6001c1ce816900fe0082021c091016d00f61a680a280631574024855d0061000e00b96710aba000c3f188f68007000c019803d0d1212442a2403d8aba02f201dd3df009100deac18564806302842618009093d00a60a896c4802b155c0a640138476031401e80a5014e03cc063839900c20022005c0e701d62e3a002c00b0012000c01f87190142004c2ae8395014a0012009c16b002615640188d928027159401b803b07662e3a005c0130016009a009c55b0aba0052005c029014214dc29a80430016004a021c0430dfe056c2ac93750069004e00b911100b23f4c9b3801321be063c8514059802e06440ca90df25ae428a020c009004d00c606980a5072900be1a18347001208fc38d80c305e600bc3018031018259a403780bb1b5209f2018c03d0166016c05d927c8013002401881b880130c9c004871b00020284019805900ba0104888405d802e0a8417996e480830284ae080170e3629f453f82f300822d441a181811f9d01663f192d714fd0136960854480630c9c004807c805f08fc38d807100b2022a016d5050361009e0438109001900862a080330a8900766c9886103560132005c53500060df429b800b000e0074641802d18122edc649828923b10076004831900ee1ddc3538007003a005c0678031013e5d74056401d8012001c18c80770eee1afc353837d0c2a005c00e802116ba2d7cbae8b5680430ba401080b5180e303460186d9091500866368c81180a10540bb401d97662d3c12c89d51761002e00485370e660174005801d005e1c4c6368c81158e2d745d98c87169a55c200ec00b0e2600242a3805d003e0c6429b801d0042606456380d5159a) (ReplayFast.packedGroup 4 0x104000800b001e54149be870901fe124c51f816d000e0d240328091005e004c038981118e6015c5b182d51909003e00b8001000e003c032802f11ed003e000816d002e33cc17981f6801757040004003814200040058003006d002e0008007004e1c6c020801f001e005c96b800b003607dca9a800d80260e72005c001000e1c6c1798cf3005e0192000c0230372001c000801d009600940068027002e0204005853f005a0dca005c00b000e00fc00c802b001609dc05f8860801b001c000804b001a0074012802706e614fc1ce80110dbe00a40468052805b0e74233802901310076003804b0056002c02280af003a0292006c02b004a002c003803f00d6003400e402b80ca0094005802706a600ac46b871b000e038c02f81228057002c37580f5037202840bc4025805a18143068007004a00ac0058980805b183c302802c8057183c302802b005b09a4013402b8c0a001c0138245020e011c0dc40258812019a005c00b01420092010c0070042015404440298d1e03c40134025817e002a006c0750111002e00587e3002e06e439b400b8fc6002c0198007000a005c39b803d0192157401a8073004202ac92c806280171f8c00b80290e6d001e006800b0142005c01d816d0086001c0a980250d625d9c179802c804b0034005800702a6)) (q (ReplayFast.packedGroup 2 0x590cb68961f02b224f405b80792daa0052006c00d000e06e400280510a89003601981b880170544a9581b90142005c00080691609000e013800102da001c001800d0002000c1a181108007002c001800102da044c11f802080170104000800b001e5414973937d00da04f40088cf327a25922008c003002e) (q (ReplayFast.packedGroup 1 0x2c0018005017e0004ae0802701b6013a005c113004e002c00381b9000a00c41ce400b8372009c004800d01d216440058001004e1c6c003801f2d8a) (ReplayFast.packedGroup 0 0x138009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32073 : (runProg 6 (evenMask 217) (s32073,get4 s32073 0) p32073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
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
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h90 h91 h96 h106 h109 h111 h118 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32073 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7055,(R u1 Z4 1)⟩,⟨Z966,Z4702,Z966,Z966⟩,⟨(R u68 Z1859 68),(R (R Z5509 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R Z6154 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3880,Z7190,(R u65 Z202 65)⟩,⟨(R Z1127 u118 118),(R Z4998 u79 79),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2033,(R (R (R Z5608 u32 32) u96 96) u106 106),Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z6418,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4291 u90 90),(R (R Z7422 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1310,(R Z5157 u109 109),Z1310,Z1310⟩,⟨Z2264,(R Z5713 u106 106),Z2264,Z2264⟩,⟨(R Z3099 u128 128),Z6713,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4474 u106 106),(R (R Z7632 u64 64) u128 128),(R u14 Z664 14)⟩,⟨Z1565,(R (R Z5381 u90 90) u106 106),Z1565,Z1565⟩,⟨Z2602,Z5852,Z2602,Z2602⟩,⟨Z3465,Z6886,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,Z7074,(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z4925 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R Z5532 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z264,(R (R Z4082 u79 79) u106 106),Z7239,Z264⟩,⟨Z1160,(R (R Z5020 u79 79) u106 106),Z1160,Z1160⟩,⟨Z2073,(R (R Z5624 u32 32) u96 96),Z2073,Z2073⟩,⟨(R u121 Z2943 121),Z6493,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z514,(R Z4354 u91 91),Z7462,Z514⟩,⟨Z1418,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1418,Z1418⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5753 u106 106) u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6746,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z722,Z4538,(R Z7701 u46 46),Z722⟩,⟨(R u1 Z1663 1),(R Z5417 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z5962,Z2658,Z2658⟩,⟨Z3538,Z6917,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R Z7124 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4955 u79 79) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1961,(R Z5562 u109 109),Z1961,Z1961⟩,⟨(R u117 Z2835 117),Z6298,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4142,Z7297,(R Z332 u79 79)⟩,⟨Z1182,(R Z5042 u79 79),Z1182,Z1182⟩,⟨Z2140,(R (R Z5640 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u121 Z2977 121),(R Z6554 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4422 u32 32) u96 96),Z7490,(R u4 Z561 4)⟩,⟨Z1475,(R Z5277 u109 109),Z1475,Z1475⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),(R Z5780 u106 106),(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨(R u111 Z3256 111),Z6782,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z811,(R Z4579 u106 106),(R (R Z7768 u64 64) u128 128),Z811⟩,⟨Z1761,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1761,Z1761⟩,⟨Z2692,Z6022,Z2692,Z2692⟩,⟨Z3585,Z6964,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R (R Z7162 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1100,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1100,Z1100⟩,⟨Z2007,(R (R Z5592 u32 32) u96 96),Z2007,Z2007⟩,⟨Z2892,Z6362,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z367 68),(R Z4222 u109 109),(R (R Z7352 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R Z1232 u96 96),(R (R Z5094 u91 91) u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2222 111),(R Z5667 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3036 121),Z6654,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4446 u32 32) u96 96),(R Z7562 u46 46),(R u14 Z603 14)⟩,⟨(R u14 Z1508 14),(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2493,Z5814,Z2493,Z2493⟩,⟨Z3382,Z6834,Z3382,Z3382⟩⟩,⟨⟨Z890,(R Z4632 u109 109),Z7835,Z890⟩,⟨Z1817,(R (R Z5472 u91 91) u106 106),Z1817,Z1817⟩,⟨Z2716,Z6105,Z2716,Z2716⟩,⟨Z3671,(R Z7012 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,Z7061,(R u1 Z14 1)⟩,⟨Z970,Z4714,Z970,Z970⟩,⟨(R u68 Z1864 68),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z6170,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,Z7194,(R u65 Z212 65)⟩,⟨Z1134,(R (R Z5004 u79 79) u109 109),Z1134,Z1134⟩,⟨Z2052,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2052,Z2052⟩,⟨(R u121 Z2931 121),Z6442,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z436,(R Z4303 u90 90),(R Z7430 u46 46),Z436⟩,⟨Z1314,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1314,Z1314⟩,⟨Z2276,Z5721,Z2276,Z2276⟩,⟨(R Z3103 u128 128),(R Z6727 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4494,(R Z7648 u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1569,(R (R Z5393 u90 90) u109 109),Z1569,Z1569⟩,⟨(R Z2609 u118 118),Z5859,(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3488,(R Z6897 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R (R Z7081 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z4934 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,Z5539,Z1931,Z1931⟩,⟨(R u53 Z2807 53),Z6245,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,(R Z4096 u79 79),(R Z7253 u46 46),Z277⟩,⟨Z1164,(R Z5027 u79 79),Z1164,Z1164⟩,⟨Z2079,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2079,Z2079⟩,⟨(R u57 Z2947 57),Z6502,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4370 u32 32) u96 96),Z7468,(R (R Z540 u79 79) u91 91)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5244 u32 32) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5758 u106 106),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3203,Z6766,Z3203,Z3203⟩⟩,⟨⟨Z758,Z4552,(R (R Z7722 u64 64) u128 128),Z758⟩,⟨(R u65 Z1698 65),(R Z5427 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z5978,Z2665,Z2665⟩,⟨Z3546,Z6927,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R (R Z7136 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4963 u79 79) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u118 118),Z5571,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2845 117),Z6314,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4158 u109 109),Z7301,(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R Z5047 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2157 u46 46),(R (R Z5644 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3001 57),(R (R Z6568 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4430 u32 32) u96 96) u106 106),Z7501,(R u68 Z574 68)⟩,⟨Z1481,Z5303,Z1481,Z1481⟩,⟨Z2472,(R Z5784 u106 106),Z2472,Z2472⟩,⟨Z3323,Z6787,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),(R Z4590 u109 109),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1765,(R Z5452 u91 91),Z1765,Z1765⟩,⟨Z2698,Z6034,Z2698,Z2698⟩,⟨Z3593,Z6976,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1104,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1104,Z1104⟩,⟨(R u111 Z2011 111),(R (R Z5596 u32 32) u96 96),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R (R Z2907 u118 118) u128 128),Z6378,(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4250,(R (R Z7361 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2232 111),(R Z5680 u109 109),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3062,(R (R Z6672 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4453 u32 32) u96 96),Z7579,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1518,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5825 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R (R Z6847 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z913,(R Z4644 u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),Z913⟩,⟨(R u4 Z1828 4),(R Z5479 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),Z6118,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3679,(R (R Z7026 u64 64) u128 128),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,Z7066,(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),(R (R Z5517 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6186,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3922 u32 32) u96 96),Z7202,(R u65 Z219 65)⟩,⟨Z1150,(R (R Z5012 u79 79) u106 106),Z1150,Z1150⟩,⟨Z2058,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2058,Z2058⟩,⟨(R u121 Z2935 121),Z6462,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z459 14),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7440 u46 46),(R u14 Z459 14)⟩,⟨Z1358,(R Z5218 u91 91),Z1358,Z1358⟩,⟨(R Z2289 u106 106),(R Z5728 u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6735,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z707,Z4506,(R Z7674 u46 46),Z707⟩,⟨Z1573,(R Z5405 u90 90),Z1573,Z1573⟩,⟨Z2623,Z5864,Z2623,Z2623⟩,⟨Z3501,Z6905,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3782,Z7096,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4943 u79 79) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1948 u46 46),(R (R Z5543 u106 106) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),Z6258,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z301,(R Z4115 u79 79),(R Z7274 u46 46),Z301⟩,⟨Z1172,(R (R Z5031 u79 79) u109 109),Z1172,Z1172⟩,⟨Z2083,(R (R Z5632 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z6518 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4378,Z7474,(R (R Z545 u79 79) u91 91)⟩,⟨Z1447,Z5259,Z1447,Z1447⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5764 u106 106) u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3209 u118 118),Z6772,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4560 u106 106) u109 109),(R Z7744 u46 46),(R u14 Z773 14)⟩,⟨Z1712,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1712,Z1712⟩,⟨Z2669,Z5990,Z2669,Z2669⟩,⟨Z3566,Z6935,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3829,(R (R Z7144 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1079,(R (R Z4969 u79 79) u106 106),Z1079,Z1079⟩,⟨(R Z1976 u118 118),Z5583,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2859,Z6330,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),(R Z4190 u90 90),(R Z7316 u46 46),(R u4 Z346 4)⟩,⟨Z1211,(R Z5053 u79 79),Z1211,Z1211⟩,⟨Z2193,(R (R Z5648 u32 32) u96 96),Z2193,Z2193⟩,⟨(R u57 Z3011 57),Z6610,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4437 u32 32) u96 96) u109 109),(R Z7518 u46 46),(R u68 Z583 68)⟩,⟨Z1496,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1496,Z1496⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5788 u106 106),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3341,(R Z6814 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z859,Z4606,Z7806,Z859⟩,⟨Z1796,(R Z5461 u91 91),Z1796,Z1796⟩,⟨Z2704,Z6054,Z2704,Z2704⟩,⟨Z3613,Z6983,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3868,Z7177,(R u68 Z170 68)⟩,⟨Z1110,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1110,Z1110⟩,⟨(R u111 Z2018 111),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2914 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R (R (R Z4262 u32 32) u90 90) u96 96),(R Z7373 u46 46),Z387⟩,⟨(R u57 Z1254 57),(R (R Z5121 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,Z5687,Z2242,Z2242⟩,⟨(R Z3075 u64 64),(R (R Z6686 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4461 u32 32) u96 96),(R (R Z7587 u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5353 u90 90) u106 106),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5829 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R Z6870 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z917,Z4676,Z917,Z917⟩,⟨(R u4 Z1836 4),(R (R Z5486 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2727 53),Z6126,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3684,(R (R Z7036 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,Z7070,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4920 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),(R Z5522 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),Z6214,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z243 14),(R (R (R Z4070 u32 32) u79 79) u96 96),Z7228,(R u14 Z243 14)⟩,⟨Z1155,(R (R Z5016 u79 79) u106 106),Z1155,Z1155⟩,⟨Z2066,(R (R Z5620 u32 32) u96 96),Z2066,Z2066⟩,⟨(R u121 Z2939 121),(R Z6478 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4330 u91 91) u106 106),(R (R Z7452 u64 64) u128 128),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1394,(R (R Z5235 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2293,Z5732,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6739,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z713,(R Z4515 u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),Z713⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5409 u90 90),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2645,Z5869,Z2645,Z2645⟩,⟨Z3530,Z6909,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,Z7108,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4950 u79 79) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z5555,Z1954,Z1954⟩,⟨(R u53 Z2821 53),(R Z6278 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z317,(R Z4126 u90 90),(R (R (R Z7289 u46 46) u64 64) u128 128),Z317⟩,⟨Z1178,(R Z5036 u79 79),Z1178,Z1178⟩,⟨(R u57 Z2100 57),(R (R Z5636 u32 32) u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4406,(R (R Z7482 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1471,(R Z5268 u106 106),Z1471,Z1471⟩,⟨(R u111 Z2444 111),(R Z5770 u106 106),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6777,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4571 u106 106),(R (R Z7758 u64 64) u128 128),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1734,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨Z2678,Z6002,Z2678,Z2678⟩,⟨Z3574,Z6941,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R (R Z7151 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1093,(R Z4975 u79 79),Z1093,Z1093⟩,⟨(R Z2001 u47 47),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2880 u64 64),(R (R Z6346 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4206,(R (R Z7342 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1224,(R (R Z5060 u32 32) u96 96),Z1224,Z1224⟩,⟨(R Z2215 u47 47),(R (R Z5652 u32 32) u96 96),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3015 57),(R Z6638 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4441 u32 32) u96 96),(R (R Z7530 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1500,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1500,Z1500⟩,⟨(R u111 Z2485 111),(R Z5793 u109 109),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3355,Z6823,Z3355,Z3355⟩⟩,⟨⟨Z879,Z4620,(R (R Z7817 u64 64) u128 128),Z879⟩,⟨Z1813,(R (R Z5468 u91 91) u106 106),Z1813,Z1813⟩,⟨Z2710,(R Z6086 u46 46),Z2710,Z2710⟩,⟨Z3642,(R (R Z7000 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3876,Z7182,(R u68 Z174 68)⟩,⟨Z1119,(R (R Z4992 u79 79) u106 106),Z1119,Z1119⟩,⟨Z2026,(R (R Z5604 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u57 Z2920 57),Z6410,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4274 u90 90) u106 106),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1299,(R (R Z5125 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2254,Z5699,Z2254,Z2254⟩,⟨Z3092,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4466 u32 32) u96 96),(R (R Z7604 u64 64) u128 128),(R u14 Z657 14)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R (R Z5374 u90 90) u106 106) u109 109),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2581,(R Z5837 u109 109),Z2581,Z2581⟩,⟨Z3454,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z940,Z4686,Z940,Z940⟩,⟨(R u68 Z1851 68),(R Z5500 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z6140,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,Z7048,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,Z7057,(R u1 Z8 1)⟩,⟨(R Z967 u91 91),Z4704,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z5510 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z6162,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3881,Z7191,(R u65 Z206 65)⟩,⟨(R Z1128 u118 118),(R Z4999 u79 79),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2038,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z2038,Z2038⟩,⟨(R u57 Z2928 57),Z6422,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4294 u90 90),Z7424,(R u65 Z428 65)⟩,⟨Z1311,Z5177,Z1311,Z1311⟩,⟨Z2267,(R Z5715 u106 106),Z2267,Z2267⟩,⟨(R Z3100 u128 128),Z6716,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z666 14),Z4478,(R Z7639 u46 46),(R u14 Z666 14)⟩,⟨Z1566,(R (R Z5382 u90 90) u109 109),Z1566,Z1566⟩,⟨Z2606,Z5855,Z2606,Z2606⟩,⟨Z3467,Z6890,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z7076,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R (R Z4927 u79 79) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u109 109),Z5533,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2762 53),Z6234,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z270,(R (R Z4084 u79 79) u106 106),(R Z7244 u46 46),Z270⟩,⟨Z1161,(R (R Z5021 u79 79) u109 109),Z1161,Z1161⟩,⟨Z2076,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2076,Z2076⟩,⟨(R u121 Z2944 121),Z6494,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z515,(R Z4359 u91 91),Z7463,Z515⟩,⟨(R Z1419 u32 32),(R (R Z5240 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2320 u46 46),(R Z5755 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z728 u47 47),Z4540,(R (R Z7704 u64 64) u128 128),(R Z728 u47 47)⟩,⟨(R u65 Z1689 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z5966,Z2659,Z2659⟩,⟨Z3539,Z6921,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4956 u79 79) u91 91) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R Z5563 u109 109),Z1963,Z1963⟩,⟨(R u117 Z2836 117),Z6302,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4146,Z7298,(R Z333 u79 79)⟩,⟨Z1186,(R Z5043 u79 79),Z1186,Z1186⟩,⟨Z2145,(R (R Z5641 u32 32) u96 96),Z2145,Z2145⟩,⟨(R (R Z2998 u90 90) u106 106),Z6562,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4423 u32 32) u96 96),Z7491,(R u4 Z563 4)⟩,⟨Z1476,Z5282,Z1476,Z1476⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z5781 u106 106),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R u111 Z3257 111),Z6783,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4582 u106 106),(R Z7772 u46 46),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2693,(R (R Z6026 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3586,(R Z6967 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R Z7163 u46 46),(R u68 Z163 68)⟩,⟨Z1101,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z1101,Z1101⟩,⟨(R u111 Z2008 111),(R (R Z5593 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2895,Z6366,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z371 68),Z4238,Z7353,(R u68 Z371 68)⟩,⟨(R Z1233 u96 96),(R (R Z5102 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2224,(R Z5670 u106 106),Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z6658 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4447 u32 32) u96 96),Z7567,(R u14 Z609 14)⟩,⟨Z1509,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1509,Z1509⟩,⟨Z2495,(R Z5817 u109 109),Z2495,Z2495⟩,⟨Z3385,(R Z6835 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z897,(R Z4634 u109 109),(R (R Z7836 u64 64) u128 128),Z897⟩,⟨(R u4 Z1822 4),(R (R Z5473 u91 91) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2717,Z6106,Z2717,Z2717⟩,⟨Z3674,(R (R Z7015 u64 64) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,Z7062,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4718,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R (R Z5514 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z6174,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,Z7197,(R u65 Z213 65)⟩,⟨Z1135,(R Z5008 u79 79),Z1135,Z1135⟩,⟨Z2053,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2053,Z2053⟩,⟨(R u121 Z2932 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z440,(R Z4309 u90 90),(R (R Z7433 u64 64) u128 128),Z440⟩,⟨Z1346,(R (R Z5200 u90 90) u109 109),Z1346,Z1346⟩,⟨Z2278,Z5722,Z2278,Z2278⟩,⟨(R Z3104 u128 128),(R (R Z6730 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4496,(R (R Z7651 u64 64) u128 128),(R (R u14 Z677 14) u46 46)⟩,⟨Z1570,(R Z5402 u90 90),Z1570,Z1570⟩,⟨Z2610,Z5860,Z2610,Z2610⟩,⟨Z3489,(R (R Z6900 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,Z7087,(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z4939 u32 32) u79 79) u90 90) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z5540,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6246,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4100 u79 79),(R (R Z7256 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1165,(R Z5028 u79 79),Z1165,Z1165⟩,⟨Z2080,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2080,Z2080⟩,⟨(R u57 Z2948 57),Z6510,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4372 u32 32) u96 96),Z7469,(R Z541 u79 79)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5245 u32 32) u96 96),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5759 u106 106),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3205 u118 118) u128 128),Z6768,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u14 Z759 14),(R Z4554 u106 106),(R (R Z7726 u64 64) u128 128),(R u14 Z759 14)⟩,⟨(R u65 Z1700 65),(R Z5428 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z5981,Z2666,Z2666⟩,⟨Z3547,(R Z6928 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,Z7138,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4964 u79 79) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1973 u118 118),Z5575,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2846 117),Z6318,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4178,Z7302,(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R Z5048 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2159 u46 46),(R (R Z5645 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3002 57),Z6578,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z7508 u46 46),(R u68 Z577 68)⟩,⟨Z1485,Z5305,Z1485,Z1485⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5785 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3331,Z6788,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),(R Z4592 u109 109),(R (R Z7796 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1782,(R Z5455 u91 91),Z1782,Z1782⟩,⟨Z2699,Z6038,Z2699,Z2699⟩,⟨Z3594,(R Z6978 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3862,(R (R Z7172 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1105,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1105,Z1105⟩,⟨(R u111 Z2012 111),(R (R Z5597 u32 32) u96 96),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2908 u118 118),Z6382,(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R u68 Z378 68),Z4252,Z7365,(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R (R Z5118 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2233 111),(R Z5682 u109 109),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3072,(R Z6674 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4454 u32 32) u96 96),Z7580,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u14 Z1519 14),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5826 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R Z6852 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z914 u90 90),(R Z4646 u109 109),(R (R Z7848 u64 64) u128 128),(R Z914 u90 90)⟩,⟨(R u4 Z1831 4),(R (R Z5483 u91 91) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6121,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3680,(R (R Z7030 u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R (R Z7067 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z4913 u79 79) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1881 53),(R (R Z5518 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2754 53),Z6190,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z225,(R (R Z4060 u79 79) u90 90),Z7208,Z225⟩,⟨Z1151,(R (R (R Z5013 u79 79) u106 106) u109 109),Z1151,Z1151⟩,⟨Z2059,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2059,Z2059⟩,⟨(R u121 Z2936 121),Z6466,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z464,(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z7443 u64 64) u128 128),Z464⟩,⟨Z1363,(R Z5219 u91 91),Z1363,Z1363⟩,⟨(R Z2290 u106 106),(R Z5729 u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6736,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z708,Z4510,(R (R Z7677 u64 64) u128 128),Z708⟩,⟨Z1594,(R Z5406 u90 90),Z1594,Z1594⟩,⟨Z2634,Z5865,Z2634,Z2634⟩,⟨Z3503,Z6906,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,Z7098,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R (R Z4944 u79 79) u90 90) u109 109),Z1023,Z1023⟩,⟨(R Z1949 u46 46),(R Z5547 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),Z6266,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z302,(R Z4116 u79 79),(R (R Z7282 u64 64) u128 128),Z302⟩,⟨Z1175,(R (R Z5032 u79 79) u109 109),Z1175,Z1175⟩,⟨(R u57 Z2086 57),(R (R Z5633 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),(R Z6519 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z546,(R Z4382 u106 106),(R Z7475 u46 46),Z546⟩,⟨Z1450,Z5261,Z1450,Z1450⟩,⟨(R u111 Z2432 111),(R (R Z5765 u106 106) u109 109),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3211,Z6773,Z3211,Z3211⟩⟩,⟨⟨(R Z783 u32 32),(R Z4566 u106 106),(R (R Z7747 u64 64) u128 128),(R Z783 u32 32)⟩,⟨Z1718,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1718,Z1718⟩,⟨Z2671,Z5994,Z2671,Z2671⟩,⟨Z3568,Z6937,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,Z7147,(R u4 Z153 4)⟩,⟨Z1082,(R Z4970 u79 79),Z1082,Z1082⟩,⟨Z1977,Z5584,Z1977,Z1977⟩,⟨Z2865,(R Z6334 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z347 4),(R Z4196 u91 91),(R (R Z7331 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1212,(R Z5054 u79 79),Z1212,Z1212⟩,⟨Z2198,(R (R Z5649 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R (R Z6626 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4438 u32 32) u96 96) u109 109),Z7520,(R u68 Z586 68)⟩,⟨Z1497,(R (R (R Z5319 u90 90) u91 91) u109 109),Z1497,Z1497⟩,⟨(R u111 Z2481 111),(R Z5790 u109 109),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3351,(R (R Z6817 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z864,Z4608,(R Z7808 u46 46),Z864⟩,⟨Z1802,(R Z5462 u91 91),Z1802,Z1802⟩,⟨Z2706,Z6074,Z2706,Z2706⟩,⟨Z3620,(R Z6988 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3873,Z7178,(R u68 Z171 68)⟩,⟨Z1113,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1113,Z1113⟩,⟨(R u111 Z2020 111),(R (R Z5601 u32 32) u96 96),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2916 57),(R (R Z6400 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4264 u32 32) u90 90) u96 96),(R (R Z7387 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5122 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,Z5693,Z2243,Z2243⟩,⟨Z3076,(R (R Z6688 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4462 u32 32) u96 96),(R Z7593 u46 46),(R u14 Z653 14)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5361 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5830 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R (R Z6873 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z924,Z4679,Z924,Z924⟩,⟨(R u4 Z1837 4),(R Z5492 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6130,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3686,Z7037,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z7071,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z4922 u79 79) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),(R Z5524 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z6218 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z248 14),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7229,(R u14 Z248 14)⟩,⟨Z1156,(R (R Z5017 u79 79) u106 106),Z1156,Z1156⟩,⟨Z2068,(R (R Z5621 u32 32) u96 96),Z2068,Z2068⟩,⟨(R u121 Z2940 121),Z6486,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4338 u91 91) u109 109),Z7456,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1396,(R (R Z5236 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2294 u106 106),Z5734,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6742,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z716,(R Z4516 u106 106),(R (R Z7687 u64 64) u128 128),Z716⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5412 u90 90),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2646,Z5915,Z2646,Z2646⟩,⟨Z3531,Z6912,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3791,(R Z7114 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4951 u79 79) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,Z5557,Z1955,Z1955⟩,⟨(R u53 Z2822 53),Z6286,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z323,(R (R Z4137 u32 32) u96 96),(R (R Z7292 u64 64) u128 128),Z323⟩,⟨Z1179,(R Z5038 u79 79),Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R (R Z5637 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4414,(R Z7484 u46 46),(R u4 Z555 4)⟩,⟨Z1472,(R (R Z5269 u106 106) u109 109),Z1472,Z1472⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z5774 u106 106),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6778 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4572 u106 106),(R Z7759 u46 46),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1735,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2679,Z6006,Z2679,Z2679⟩,⟨Z3575,(R Z6942 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3839,(R (R Z7157 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1097,(R Z4977 u79 79),Z1097,Z1097⟩,⟨(R Z2003 u47 47),(R (R Z5589 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2881 u64 64),(R (R Z6348 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4214 u106 106),Z7344,(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2216 111),Z5657,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3026 121),Z6646,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4442 u32 32) u96 96),(R (R Z7538 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1505,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1505,Z1505⟩,⟨(R u111 Z2487 111),Z5798,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3357,(R Z6825 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z882,(R Z4624 u109 109),Z7821,Z882⟩,⟨Z1814,(R (R Z5469 u91 91) u106 106),Z1814,Z1814⟩,⟨Z2713,(R (R Z6098 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3644,Z7004,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z175,Z3877,(R Z7184 u46 46),Z175⟩,⟨(R Z1124 u118 118),(R (R Z4994 u79 79) u109 109),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,(R (R Z5605 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u57 Z2921 57),Z6412,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4278 u90 90),(R (R Z7397 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1300,(R (R Z5126 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2256,Z5700,Z2256,Z2256⟩,⟨Z3093,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4468 u32 32) u96 96),(R (R Z7622 u64 64) u128 128),(R u14 Z658 14)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5376 u90 90) u106 106),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2582,Z5838,Z2582,Z2582⟩,⟨Z3456,(R (R Z6883 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z950,Z4690,Z950,Z950⟩,⟨(R u68 Z1853 68),(R Z5501 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z6142,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3707,(R Z7049 u46 46),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7058,(R u1 Z12 1)⟩,⟨(R Z968 u91 91),Z4706,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3882,Z7192,(R u65 Z207 65)⟩,⟨Z1129,(R Z5000 u79 79),Z1129,Z1129⟩,⟨Z2044,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2044,Z2044⟩,⟨(R u57 Z2929 57),Z6426,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4298 u90 90),Z7425,(R u65 Z430 65)⟩,⟨Z1312,Z5183,Z1312,Z1312⟩,⟨Z2268,(R Z5717 u109 109),Z2268,Z2268⟩,⟨(R Z3101 u128 128),Z6725,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4482 u109 109),Z7641,(R u14 Z669 14)⟩,⟨Z1567,(R Z5387 u90 90),Z1567,Z1567⟩,⟨(R Z2607 u118 118),Z5856,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3469,Z6892,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7077,(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z4929 u79 79) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z5534 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6238,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4092 u79 79) u109 109),(R (R Z7247 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1162,(R Z5025 u79 79),Z1162,Z1162⟩,⟨Z2077,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2077,Z2077⟩,⟨(R u121 Z2945 121),Z6498,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z517,(R Z4366 u91 91),(R Z7464 u46 46),Z517⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5242 u32 32) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2388,(R Z5756 u106 106),Z2388,Z2388⟩,⟨(R Z3183 u46 46),(R Z6760 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z729 u47 47),Z4546,(R (R Z7711 u64 64) u128 128),(R Z729 u47 47)⟩,⟨(R u65 Z1692 65),(R Z5420 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z5970,Z2660,Z2660⟩,⟨Z3540,Z6923,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,Z7128,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4957 u79 79) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R Z5564 u109 109),Z1965,Z1965⟩,⟨(R u117 Z2843 117),Z6306,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,(R Z4150 u106 106),Z7299,Z334⟩,⟨Z1195,(R Z5044 u79 79),Z1195,Z1195⟩,⟨Z2150,(R (R Z5642 u32 32) u96 96),Z2150,Z2150⟩,⟨Z2999,Z6564,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4426 u32 32) u96 96),Z7492,(R u4 Z564 4)⟩,⟨Z1478,(R Z5288 u109 109),Z1478,Z1478⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),(R Z5782 u106 106),(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨(R Z3259 u128 128),Z6784,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4586 u106 106),(R Z7783 u46 46),(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2694,(R (R Z6028 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3589,(R (R Z6970 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,Z7165,(R u68 Z164 68)⟩,⟨Z1102,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1102,Z1102⟩,⟨Z2009,(R (R Z5594 u32 32) u96 96),Z2009,Z2009⟩,⟨Z2904,Z6372,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z372 68),Z4242,Z7357,(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),(R (R Z5115 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2226 111),(R Z5671 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3039 121),Z6666,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z615,(R (R Z4450 u32 32) u96 96),(R Z7574 u46 46),Z615⟩,⟨(R u14 Z1510 14),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2506 u128 128),(R Z5821 u109 109),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3386,(R (R Z6838 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z903,(R Z4638 u109 109),(R (R (R Z7839 u46 46) u64 64) u128 128),Z903⟩,⟨(R u4 Z1825 4),(R Z5476 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2718,Z6110,Z2718,Z2718⟩,⟨Z3675,(R Z7018 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,Z7063,(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z4726,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R (R Z5515 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z6178,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R Z7198 u46 46),(R u65 Z214 65)⟩,⟨Z1137,(R Z5010 u79 79),Z1137,Z1137⟩,⟨Z2055,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2055,Z2055⟩,⟨(R u121 Z2933 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4310 u90 90),Z7435,(R u14 Z446 14)⟩,⟨Z1347,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1347,Z1347⟩,⟨Z2285,(R Z5726 u109 109),Z2285,Z2285⟩,⟨Z3105,Z6732,Z3105,Z3105⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4498,(R Z7663 u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1571,(R Z5403 u90 90),Z1571,Z1571⟩,⟨(R Z2611 u118 118),Z5861,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3495,Z6901,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R Z7091 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z4941 u79 79) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1945 u46 46),Z5541,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),Z6250,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4103 u79 79),(R Z7261 u46 46),(R Z280 u78 78)⟩,⟨Z1166,(R (R Z5029 u79 79) u109 109),Z1166,Z1166⟩,⟨Z2081,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2081,Z2081⟩,⟨(R u57 Z2949 57),Z6514,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4373,(R Z7470 u46 46),(R Z543 u91 91)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5760 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3206 u118 118) u128 128),Z6769,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4555 u106 106),(R Z7728 u46 46),(R u14 Z762 14)⟩,⟨(R u65 Z1703 65),(R Z5429 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z5982,Z2667,Z2667⟩,⟨Z3550,(R (R Z6931 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,Z7139,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R (R Z4965 u79 79) u91 91),Z1076,Z1076⟩,⟨(R Z1974 u118 118),Z5576,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2847 117),Z6322,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4182,(R Z7303 u46 46),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R Z5050 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2161 u46 46),(R (R Z5646 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3003 57),(R (R Z6600 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4432 u32 32) u96 96) u106 106),Z7510,(R u68 Z580 68)⟩,⟨Z1487,Z5309,Z1487,Z1487⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z5786 u106 106),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3333,(R Z6789 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z849 65),Z4599,(R Z7799 u46 46),(R u65 Z849 65)⟩,⟨Z1787,(R (R Z5456 u91 91) u109 109),Z1787,Z1787⟩,⟨Z2701,Z6042,Z2701,Z2701⟩,⟨Z3595,(R (R Z6981 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3863,Z7173,(R u68 Z168 68)⟩,⟨Z1107,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1107,Z1107⟩,⟨Z2013,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2013,Z2013⟩,⟨(R (R Z2909 u118 118) u128 128),(R Z6386 u46 46),(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4257 u90 90),(R Z7366 u46 46),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2234 111),(R Z5684 u109 109),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3073 u64 64),Z6682,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4457 u32 32) u96 96),(R Z7584 u46 46),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u14 Z1520 14),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5827 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R (R Z6855 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z915 u90 90),(R Z4648 u109 109),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z915 u90 90)⟩,⟨(R u4 Z1833 4),(R (R Z5484 u91 91) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6122,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3682,(R Z7032 u46 46),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7068,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z4914 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),(R (R Z5519 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),Z6206,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z228,(R Z4066 u79 79),Z7220,Z228⟩,⟨Z1153,(R (R Z5014 u79 79) u106 106),Z1153,Z1153⟩,⟨Z2060,(R (R Z5618 u32 32) u96 96),Z2060,Z2060⟩,⟨(R u121 Z2937 121),Z6470,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4324 u91 91),Z7444,(R (R Z487 u78 78) u90 90)⟩,⟨Z1364,(R (R Z5222 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2291 u106 106),(R Z5730 u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6737,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z710,Z4512,(R (R Z7681 u64 64) u128 128),Z710⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5407 u90 90),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2635,Z5866,Z2635,Z2635⟩,⟨Z3505,Z6907,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R Z7103 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4948 u79 79) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1950 u46 46),(R Z5548 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2819 53),Z6270,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z303,(R Z4119 u79 79),(R (R Z7286 u64 64) u128 128),Z303⟩,⟨Z1176,(R (R Z5033 u79 79) u109 109),Z1176,Z1176⟩,⟨(R u57 Z2089 57),(R (R Z5634 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),Z6526,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4397,(R (R Z7478 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1469,Z5264,Z1469,Z1469⟩,⟨(R u111 Z2433 111),(R (R Z5766 u106 106) u109 109),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6774,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4567 u106 106),(R (R Z7753 u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1723,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1723,Z1723⟩,⟨Z2672,Z5998,Z2672,Z2672⟩,⟨Z3569,Z6938,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3833,(R Z7148 u46 46),(R u4 Z154 4)⟩,⟨Z1087,(R (R Z4971 u79 79) u109 109),Z1087,Z1087⟩,⟨Z1984,Z5586,Z1984,Z1984⟩,⟨Z2871,Z6342,Z2871,Z2871⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4202 u32 32) u96 96),Z7337,(R u4 Z351 4)⟩,⟨Z1218,(R Z5055 u79 79),Z1218,Z1218⟩,⟨(R Z2210 u47 47),(R (R Z5650 u32 32) u96 96),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),(R (R Z6628 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4439 u32 32) u96 96) u109 109),(R (R Z7521 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1498,(R (R Z5322 u90 90) u91 91),Z1498,Z1498⟩,⟨(R u111 Z2482 111),(R Z5791 u109 109),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3352,Z6819,Z3352,Z3352⟩⟩,⟨⟨Z873,Z4609,Z7810,Z873⟩,⟨Z1805,(R Z5463 u91 91),Z1805,Z1805⟩,⟨Z2707,Z6078,Z2707,Z2707⟩,⟨Z3633,(R (R Z6991 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3874,Z7179,(R u68 Z172 68)⟩,⟨Z1114,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1114,Z1114⟩,⟨(R u111 Z2021 111),(R (R Z5602 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2917 57),Z6402,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4266 u90 90),(R Z7388 u46 46),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5123 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z5695,Z2245,Z2245⟩,⟨Z3086,(R Z6694 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4464 u32 32) u96 96),(R (R Z7596 u64 64) u128 128),(R u14 Z654 14)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5362 u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2560,(R Z5831 u109 109),Z2560,Z2560⟩,⟨Z3430,(R Z6874 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z935,Z4680,Z935,Z935⟩,⟨(R u4 Z1838 4),(R Z5494 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6134,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3689,Z7038,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,Z7072,(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z4923 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z5526,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z6226,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z251,(R Z4076 u79 79),(R (R Z7237 u64 64) u128 128),Z251⟩,⟨Z1157,(R (R Z5018 u79 79) u106 106),Z1157,Z1157⟩,⟨Z2070,(R (R Z5622 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u121 Z2941 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z493,(R (R Z4340 u91 91) u109 109),(R Z7457 u46 46),Z493⟩,⟨Z1397,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1397,Z1397⟩,⟨(R (R Z2316 u46 46) u47 47),Z5737,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6743,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z717,Z4520,(R Z7693 u46 46),Z717⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5414 u90 90),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2648,Z5954,Z2648,Z2648⟩,⟨Z3534,(R Z6913 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z5559 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2833 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4138 u32 32) u96 96),Z7294,(R Z328 u79 79)⟩,⟨Z1180,(R Z5040 u79 79),Z1180,Z1180⟩,⟨(R u121 Z2125 121),(R (R Z5638 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2973 121),Z6544,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4418,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1473,(R Z5273 u106 106),Z1473,Z1473⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),(R Z5776 u106 106),(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨(R Z3237 u47 47),Z6780,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4574 u106 106),(R (R Z7762 u64 64) u128 128),(R (R Z809 u79 79) u96 96)⟩,⟨Z1750,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1750,Z1750⟩,⟨Z2690,Z6010,Z2690,Z2690⟩,⟨Z3577,(R (R Z6945 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R Z7159 u46 46),(R u68 Z160 68)⟩,⟨Z1098,(R Z4978 u79 79),Z1098,Z1098⟩,⟨Z2004,(R (R (R Z5590 u32 32) u96 96) u109 109),Z2004,Z2004⟩,⟨(R Z2883 u64 64),Z6350,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4216 u106 106),Z7348,(R u68 Z365 68)⟩,⟨(R Z1230 u96 96),(R Z5087 u90 90),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2220 111),Z5661,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3027 121),(R (R Z6650 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z599,(R (R Z4444 u32 32) u96 96),(R (R Z7556 u64 64) u128 128),Z599⟩,⟨(R u14 Z1506 14),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 Z2489 111),Z5802,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3359,(R (R Z6828 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z885,(R Z4628 u109 109),(R Z7823 u46 46),Z885⟩,⟨Z1815,(R (R Z5470 u91 91) u106 106),Z1815,Z1815⟩,⟨Z2714,(R (R Z6100 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3647,(R Z7005 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3878,(R (R Z7187 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1125 u118 118),(R Z4995 u79 79),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2031,(R (R Z5606 u32 32) u96 96),Z2031,Z2031⟩,⟨(R u57 Z2922 57),Z6414,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4282 u90 90) u109 109),(R Z7407 u46 46),(R u65 Z422 65)⟩,⟨Z1302,(R Z5128 u106 106),Z1302,Z1302⟩,⟨Z2259,(R Z5708 u106 106),Z2259,Z2259⟩,⟨Z3094,(R (R Z6710 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u14 Z660 14),Z4470,(R Z7628 u46 46),(R u14 Z660 14)⟩,⟨Z1553,(R (R Z5379 u90 90) u106 106),Z1553,Z1553⟩,⟨Z2585,Z5843,Z2585,Z2585⟩,⟨Z3458,Z6884,Z3458,Z3458⟩⟩,⟨⟨Z956,Z4692,Z956,Z956⟩,⟨(R u68 Z1854 68),(R Z5504 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z6146,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3710,(R (R Z7052 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3721,Z7059,(R u1 Z13 1)⟩,⟨(R Z969 u91 91),Z4708,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3883,Z7193,(R u65 Z208 65)⟩,⟨Z1132,(R (R Z5002 u79 79) u106 106),Z1132,Z1132⟩,⟨Z2050,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2050,Z2050⟩,⟨(R u121 Z2930 121),Z6430,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4302 u90 90),Z7428,(R u65 Z431 65)⟩,⟨Z1313,Z5192,Z1313,Z1313⟩,⟨Z2274,Z5720,Z2274,Z2274⟩,⟨Z3102,Z6726,Z3102,Z3102⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4484 u109 109),(R (R Z7642 u64 64) u128 128),(R (R u14 Z675 14) u46 46)⟩,⟨Z1568,(R (R Z5392 u90 90) u109 109),Z1568,Z1568⟩,⟨(R Z2608 u118 118),Z5858,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3471,Z6896,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7078 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z4933 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1925,Z5538,Z1925,Z1925⟩,⟨Z2806,Z6242,Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),(R Z4095 u79 79),Z7248,(R Z276 u78 78)⟩,⟨Z1163,(R Z5026 u79 79),Z1163,Z1163⟩,⟨Z2078,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2078,Z2078⟩,⟨Z2946,Z6501,Z2946,Z2946⟩⟩,⟨⟨Z518,(R Z4368 u91 91),(R (R Z7467 u64 64) u128 128),Z518⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R Z5243 u32 32) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5757 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6764,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R Z731 u47 47),Z4550,(R (R Z7717 u64 64) u128 128),(R Z731 u47 47)⟩,⟨(R u65 Z1694 65),(R Z5422 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,Z5974,Z2661,Z2661⟩,⟨Z3545,Z6924,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3808,(R Z7133 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4958 u79 79) u91 91) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R Z5565 u109 109),Z1968,Z1968⟩,⟨(R u117 Z2844 117),Z6310,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4151 u106 106),Z7300,(R u4 Z335 4)⟩,⟨Z1198,(R Z5045 u79 79),Z1198,Z1198⟩,⟨Z2151,(R (R Z5643 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u57 Z3000 57),(R (R Z6566 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R Z7500 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1479,Z5294,Z1479,Z1479⟩,⟨Z2454,(R Z5783 u106 106),Z2454,Z2454⟩,⟨Z3317,Z6785,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),(R Z4588 u106 106),(R Z7787 u46 46),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),(R Z5451 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2697,Z6030,Z2697,Z2697⟩,⟨Z3591,Z6973,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,(R Z7168 u46 46),(R u68 Z165 68)⟩,⟨Z1103,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1103,Z1103⟩,⟨Z2010,(R (R Z5595 u32 32) u96 96),Z2010,Z2010⟩,⟨(R (R Z2906 u118 118) u128 128),Z6374,(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4246,(R Z7358 u46 46),(R u68 Z373 68)⟩,⟨Z1235,(R (R Z5116 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u111 Z2228 111),Z5675,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3052,(R (R Z6670 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4452 u32 32) u96 96),Z7576,(R (R Z646 u78 78) u79 79)⟩,⟨(R u14 Z1517 14),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2507,(R Z5823 u109 109),Z2507,Z2507⟩,⟨Z3413,(R Z6844 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R Z911 u90 90),(R Z4642 u109 109),(R Z7844 u46 46),(R Z911 u90 90)⟩,⟨(R u4 Z1827 4),(R Z5478 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6114,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3677,(R (R Z7021 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R Z7064 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z4730,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1877 53),(R (R Z5516 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2751 117),Z6182,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3911 u90 90),(R (R Z7201 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1146,(R Z5011 u79 79),Z1146,Z1146⟩,⟨Z2056,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2056,Z2056⟩,⟨(R u121 Z2934 121),Z6450,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4311 u90 90),Z7439,(R u14 Z453 14)⟩,⟨Z1349,(R Z5210 u91 91),Z1349,Z1349⟩,⟨Z2287,(R Z5727 u109 109),Z2287,Z2287⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6733,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z706,Z4502,(R (R Z7672 u64 64) u128 128),Z706⟩,⟨Z1572,(R Z5404 u90 90),Z1572,Z1572⟩,⟨Z2613,Z5862,Z2613,Z2613⟩,⟨Z3498,Z6902,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3780,(R (R Z7094 u64 64) u128 128),Z35⟩,⟨(R u68 Z1015 68),(R (R (R Z4942 u79 79) u90 90) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1946 u46 46),(R Z5542 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2810 53),Z6254,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,(R Z4113 u79 79),(R (R Z7264 u64 64) u128 128),Z281⟩,⟨Z1169,(R (R Z5030 u79 79) u109 109),Z1169,Z1169⟩,⟨Z2082,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2082,Z2082⟩,⟨(R u57 Z2950 57),(R Z6517 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4374,(R (R Z7473 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5248 u106 106),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z5763 u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6770,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4558 u106 106) u109 109),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u14 Z771 14)⟩,⟨Z1706,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1706,Z1706⟩,⟨Z2668,Z5986,Z2668,Z2668⟩,⟨Z3563,Z6934,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3828,(R Z7141 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1077,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1077,Z1077⟩,⟨(R Z1975 u118 118),Z5582,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2848 117),Z6326,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4186,(R (R Z7306 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1209,(R Z5052 u79 79),Z1209,Z1209⟩,⟨Z2189,(R (R Z5647 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u57 Z3010 57),Z6602,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4434 u32 32) u96 96),(R (R Z7511 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1495,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1495,Z1495⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5787 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3337,(R (R Z6792 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),Z4604,Z7803,(R u65 Z851 65)⟩,⟨Z1789,(R Z5459 u91 91),Z1789,Z1789⟩,⟨Z2703,Z6050,Z2703,Z2703⟩,⟨Z3596,Z6982,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,Z7176,(R u68 Z169 68)⟩,⟨Z1108,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1108,Z1108⟩,⟨(R u111 Z2014 111),(R (R Z5599 u32 32) u96 96),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R Z2911 u118 118) u128 128),Z6394,(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨Z384,(R (R (R Z4261 u32 32) u90 90) u96 96),(R (R Z7369 u64 64) u128 128),Z384⟩,⟨(R u57 Z1253 57),(R (R Z5120 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2239,(R Z5685 u109 109),Z2239,Z2239⟩,⟨(R Z3074 u64 64),(R (R Z6685 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4458 u32 32) u96 96),Z7586,(R (R Z650 u78 78) u109 109)⟩,⟨Z1535,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5828 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R Z6859 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R Z916 u90 90),Z4674,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1834 4),(R (R Z5485 u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6125,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3683,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7069,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z4917 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1888 53),(R (R Z5520 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),Z6210,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z242 14),(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z7223 u46 46),(R u14 Z242 14)⟩,⟨Z1154,(R (R Z5015 u79 79) u106 106),Z1154,Z1154⟩,⟨Z2064,(R (R Z5619 u32 32) u96 96),Z2064,Z2064⟩,⟨(R u121 Z2938 121),Z6474,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4328 u91 91),(R Z7449 u46 46),(R (R Z490 u90 90) u106 106)⟩,⟨Z1367,Z5231,Z1367,Z1367⟩,⟨(R Z2292 u106 106),(R Z5731 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6738,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z711,(R Z4514 u106 106),(R Z7683 u46 46),Z711⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5408 u90 90),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2639,Z5867,Z2639,Z2639⟩,⟨Z3527,Z6908,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R (R Z7106 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4949 u79 79) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,(R Z5551 u109 109),Z1952,Z1952⟩,⟨(R u53 Z2820 53),Z6274,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z304,Z4122,(R Z7288 u46 46),Z304⟩,⟨Z1177,(R (R Z5035 u79 79) u109 109),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R (R Z5635 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),(R (R Z6529 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4405,(R Z7479 u46 46),(R u4 Z551 4)⟩,⟨Z1470,Z5265,Z1470,Z1470⟩,⟨(R u111 Z2435 111),(R (R Z5767 u106 106) u109 109),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3233 u64 64),(R Z6775 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4570 u106 106),(R Z7755 u46 46),(R (R Z806 u78 78) u79 79)⟩,⟨Z1729,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1729,Z1729⟩,⟨Z2677,Z6000,Z2677,Z2677⟩,⟨Z3570,Z6940,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3835,Z7150,(R u4 Z157 4)⟩,⟨Z1088,(R Z4972 u79 79),Z1088,Z1088⟩,⟨(R Z1998 u47 47),(R (R Z5587 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2878,(R (R Z6345 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4204 u32 32) u96 96),(R Z7339 u46 46),(R u4 Z352 4)⟩,⟨Z1221,(R Z5056 u79 79),Z1221,Z1221⟩,⟨(R Z2212 u47 47),(R (R Z5651 u32 32) u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3014 57),Z6634,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z7527 u46 46),(R u68 Z589 68)⟩,⟨Z1499,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1499,Z1499⟩,⟨(R u111 Z2484 111),(R Z5792 u109 109),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3353,Z6821,Z3353,Z3353⟩⟩,⟨⟨Z877,Z4618,(R (R (R Z7814 u46 46) u64 64) u128 128),Z877⟩,⟨Z1808,(R (R Z5467 u91 91) u106 106),Z1808,Z1808⟩,⟨Z2709,Z6082,Z2709,Z2709⟩,⟨Z3641,(R Z6997 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3875,Z7180,(R u68 Z173 68)⟩,⟨Z1116,(R Z4991 u79 79),Z1116,Z1116⟩,⟨(R u111 Z2023 111),(R (R Z5603 u32 32) u96 96),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2918 57),Z6406,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4270 u90 90),(R (R Z7391 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5124 u32 32) u96 96),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2248,Z5697,Z2248,Z2248⟩,⟨Z3087,(R (R (R Z6697 u46 46) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4465 u32 32) u96 96),(R Z7601 u46 46),(R u14 Z655 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5365 u90 90) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2576,(R Z5835 u109 109),Z2576,Z2576⟩,⟨Z3451,(R (R Z6877 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z938,Z4683,Z938,Z938⟩,⟨(R u68 Z1848 68),(R Z5496 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6138,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3691,Z7042,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,Z7073,(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z5530,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z258,(R Z4080 u79 79),Z7238,Z258⟩,⟨Z1158,(R (R Z5019 u79 79) u106 106),Z1158,Z1158⟩,⟨Z2072,(R (R Z5623 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u121 Z2942 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z512,(R Z4346 u91 91),(R (R Z7460 u64 64) u128 128),Z512⟩,⟨Z1398,(R (R Z5238 u32 32) u96 96),Z1398,Z1398⟩,⟨(R (R Z2318 u46 46) u47 47),Z5752,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3180 u64 64),(R Z6744 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z719,(R Z4522 u109 109),(R (R Z7696 u64 64) u128 128),Z719⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5416 u90 90),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2649,Z5958,Z2649,Z2649⟩,⟨Z3536,(R (R Z6916 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3800,Z7123,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4954 u79 79) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1959,(R Z5560 u109 109),Z1959,Z1959⟩,⟨(R u117 Z2834 117),Z6294,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4140 u32 32) u96 96),Z7296,(R Z329 u79 79)⟩,⟨Z1181,(R Z5041 u79 79),Z1181,Z1181⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5639 u32 32) u96 96),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2974 121),Z6546,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4421 u32 32) u96 96),(R (R Z7488 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1474,(R Z5276 u106 106),Z1474,Z1474⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),(R Z5778 u106 106),(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨(R u111 Z3254 111),Z6781,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4578 u106 106),(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1760 u106 106),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2691,(R Z6014 u46 46),Z2691,Z2691⟩,⟨Z3579,(R (R Z6958 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,Z7161,(R u68 Z161 68)⟩,⟨Z1099,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1099,Z1099⟩,⟨(R u111 Z2005 111),(R (R Z5591 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2891,Z6358,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z366 68),Z4220,(R Z7349 u46 46),(R u68 Z366 68)⟩,⟨Z1231,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1231,Z1231⟩,⟨(R u111 Z2221 111),(R Z5666 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3028 121),(R (R Z6652 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4445 u32 32) u96 96),(R (R Z7560 u64 64) u128 128),(R u14 Z602 14)⟩,⟨Z1507,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1507,Z1507⟩,⟨Z2491,Z5804,Z2491,Z2491⟩,⟨Z3373,Z6830,Z3373,Z3373⟩⟩,⟨⟨Z887,(R Z4630 u109 109),(R (R (R Z7829 u46 46) u64 64) u128 128),Z887⟩,⟨Z1816,(R (R Z5471 u91 91) u106 106),Z1816,Z1816⟩,⟨Z2715,Z6102,Z2715,Z2715⟩,⟨Z3651,(R (R Z7008 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3879,Z7189,(R u1 Z186 1)⟩,⟨(R Z1126 u118 118),(R Z4996 u79 79),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2032,(R (R Z5607 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u57 Z2926 57),Z6416,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4290 u90 90),(R Z7419 u46 46),(R u65 Z424 65)⟩,⟨Z1305,Z5147,Z1305,Z1305⟩,⟨Z2261,(R (R Z5709 u106 106) u109 109),Z2261,Z2261⟩,⟨Z3098,(R (R Z6712 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z663 14),Z4472,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u14 Z663 14)⟩,⟨Z1564,(R (R Z5380 u90 90) u106 106),Z1564,Z1564⟩,⟨Z2601,Z5849,Z2601,Z2601⟩,⟨Z3462,Z6885,Z3462,Z3462⟩⟩,⟨⟨(R Z964 u91 91),Z4696,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),(R Z5506 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),Z6150,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3712,Z7053,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32073 ok32073)
