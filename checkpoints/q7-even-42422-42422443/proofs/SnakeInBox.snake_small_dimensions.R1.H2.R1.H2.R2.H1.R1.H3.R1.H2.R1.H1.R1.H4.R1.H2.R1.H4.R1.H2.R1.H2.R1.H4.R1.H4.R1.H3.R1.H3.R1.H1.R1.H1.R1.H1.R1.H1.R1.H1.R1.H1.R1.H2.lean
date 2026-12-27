import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25396 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1116994971095728186) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 7896134304032744914996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386380) (lf 96766553096206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16443547829)) (node (node (lf 42334217805837) (lf 125351036895260) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 126456320278586) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 7010609507207108591638) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3514795)) (node (node (lf 99516071190675) (lf 86867458834462) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716906541208) (lf 139653010145376) (lf 101716906541208) (lf 101716906541208)) (node (lf 57731139018789) (lf 8560118003799113007142) (lf 57731139018789) (lf 57731139018789)) (lf 3375445)) (node (node (lf 10478020867438799962124) (lf 1117004865827602476) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4765294659) (lf 5903597691702104670220) (lf 4765294659) (lf 4765294659)) (lf 1941709) (lf 3383707))) (node (node (node (lf 1597603) (lf 1106010) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 1135009369000722486) (lf 12416524453) (lf 12416524453)) (node (lf 43435743043599) (lf 7674521155976508391444) (lf 43435743043599) (lf 43435743043599)) (lf 17114783959)) (node (node (lf 113811198828687) (lf 737308) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170899) (lf 1116994970223067194) (lf 12148170899) (lf 12148170899)) (node (lf 972895731106496662) (lf 101165404979226) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277079)) (node (node (lf 963853893275631750) (lf 139648580960286) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399583387) (lf 9371972922318135263308) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108608413863) (lf 103366441533496) (lf 128108608413863) (lf 128108608413863)) (lf 3490139)) (node (node (lf 88521357615247) (lf 1035923578652377134) (lf 88521357615247) (lf 88521357615247)) (node (lf 1026932878649892996) (lf 84671790792716) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040911055) (lf 9060433948))) (node (node (node (lf 1368199) (lf 963883579015348302) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 963883575726948406) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 101165002326036) (lf 53331750412365) (lf 53331750412365)) (lf 1121531563521933528)) (node (node (lf 5436219409) (lf 117653516222492) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447603) (lf 117661569302606) (lf 103916265447603) (lf 103916265447603)) (node (lf 136903762043081) (lf 91270202834976) (lf 136903762043081) (lf 136903762043081)) (lf 3408175)) (node (node (lf 12416393367) (lf 1035914782559649822) (lf 12416393367) (lf 12416393367)) (node (lf 33538661785629) (lf 8486529207877977800782) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257865) (lf 1540156) (lf 15638257865) (lf 15638257865)) (lf 3506535)) (node (node (lf 10625473221738958618640) (lf 126455514972206) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7047028807) (lf 103363488743436) (lf 7047028807) (lf 7047028807)) (lf 130857454665904) (lf 360453))) (node (node (node (lf 1646745) (lf 95660598984732) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 139646433181750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 7010456384819777716246) (lf 14027432081) (lf 14027432081)) (lf 210015244697710)) (node (node (lf 10134659219) (lf 10603560990) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 14362034262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1835212) (lf 6789149506826970382372) (lf 1835212) (lf 1835212)) (lf 3309887)) (node (node (lf 837756402512576650) (lf 6040240172) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 1144052852273938516) (lf 69823216705567) (lf 69823216705567)) (node (lf 1958125) (lf 118761215164496) (lf 1958125) (lf 1958125)) (lf 3375481)) (node (node (lf 1351717) (lf 1008905279020384308) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 7305586271203111387150) (lf 15638143177) (lf 15638143177)) (lf 2007157) (lf 1144013269854748679)))) (node (node (node (node (lf 1138821) (lf 13825515598) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 1116991671688134708) (lf 3825541159) (lf 3825541159)) (node (lf 14027432139) (lf 103363622961166) (lf 14027432139) (lf 14027432139)) (lf 8121147479)) (node (node (lf 918813498284261508) (lf 139646432886812) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369121227842846736) (lf 7600977394952135344186) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1761367) (lf 108861718052886) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 98966046916740) (lf 9150422816960100646942) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116994424494424216) (lf 139653278580836) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 128108474179749) (lf 104464745218086) (lf 128108474179749) (lf 128108474179749)) (lf 3490133)) (node (node (lf 18144022454295) (lf 6040485932) (lf 18144022454295) (lf 18144022454295)) (node (lf 13624729795) (lf 78074720927756) (lf 13624729795) (lf 13624729795)) (lf 1957999) (lf 3506559))) (node (node (node (lf 303109) (lf 15436128358) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 14362001462) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300559) (lf 7969687075554907602964) (lf 114912858300559) (lf 114912858300559)) (lf 66527500640313)) (node (node (lf 7600842271574581174406) (lf 16643981340) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482805) (lf 9372062984415078187066) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 7231979445490303877146) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490077)) (node (node (lf 1677910037) (lf 8265069173412979130398) (lf 1677910037) (lf 1677910037)) (node (lf 855787295844221098) (lf 963883575726997582) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108013067185733798) (lf 107764488110136) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3408225)) (node (node (lf 105014166282383) (lf 7600896323561772761134) (lf 105014166282383) (lf 105014166282383)) (node (lf 127007486189767) (lf 7969714092754625363980) (lf 127007486189767) (lf 127007486189767)) (lf 16040714415) (lf 138547525812252))) (node (node (node (lf 1187975) (lf 136348368306260) (lf 1187975) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 1135020364117164086) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12396644407632502259728) (lf 103364025614356) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1121531562716496056)) (node (node (lf 14026940559) (lf 139646433132572) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 126457662455886) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867454570696) (lf 101165807632416) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3375413)) (node (node (lf 14563877013) (lf 9371972897029367824414) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 9372081009808703979598) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241449) (lf 118760007204926) (lf 15638241449) (lf 15638241449)) (lf 3457387)) (node (node (lf 123705863954577) (lf 7896134300734210031662) (lf 123705863954577) (lf 123705863954577)) (node (lf 5973352521) (lf 107761535320076) (lf 5973352521) (lf 5973352521)) (lf 958515) (lf 11678048302))) (node (node (node (lf 1812045835) (lf 139646432804892) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 1117019159478976566) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 7010483406417541988374) (lf 1728595) (lf 1728595)) (lf 1720444884563640382)) (node (node (lf 10403111059) (lf 95668115193886) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (node (lf 16913268940) (lf 96768029491236) (lf 16913268940) (lf 16913268940)) (lf 3375437)) (node (node (lf 102264984453258) (lf 13690830892) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216607263) (lf 9298194958719975735382) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958059) (lf 1900648) (lf 1958059) (lf 1958059)) (lf 3473785)) (node (node (lf 125906229436579) (lf 112162266251316) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107537483) (lf 7010456380421731205134) (lf 6107537483) (lf 6107537483)) (lf 8121131061) (lf 8926167094)))) (node (node (node (node (lf 1138823) (lf 688135) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 1144013269855060020) (lf 3825606697) (lf 3825606697)) (node (lf 14027432133) (lf 107761669537806) (lf 14027432133) (lf 14027432133)) (lf 8523800631)) (node (node (lf 43433863553039) (lf 963872580610506780) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318457376912) (lf 9150512904345811009594) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511405016791359471638) (lf 127553416003606) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260685)) (node (node (lf 84022336846697872777953286) (lf 10603888670) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584834534455803985946) (lf 138555109113976) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1099008066820014244) (lf 118758396592166) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490135)) (node (node (lf 34636831121431) (lf 1144050653250650156) (lf 34636831121431) (lf 34636831121431)) (node (lf 1613893) (lf 81373255860236) (lf 1613893) (lf 1613893)) (lf 8523735119) (lf 98965106622492))) (node (node (node (lf 1351813) (lf 16912449541) (lf 1351813) (lf 1351813)) (node (lf 3020251147) (lf 15435874358) (lf 3020251147) (lf 3020251147)) (node (lf 131405532684431) (lf 7674566191972782178324) (lf 131405532684431) (lf 131405532684431)) (lf 113643491687329514818043960)) (node (node (lf 2214731791) (lf 1117004865827602460) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 13690945612) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106603545) (lf 104463939911706) (lf 48934106603545) (lf 48934106603545)) (lf 3244321)) (node (node (lf 2214797333) (lf 963857187447930910) (lf 2214797333) (lf 2214797333)) (node (lf 855786745484361882) (lf 1117005965339295822) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66527500738633) (lf 7231979464182001549372) (lf 66527500738633) (lf 66527500738633)) (lf 3375461)) (node (node (lf 720663361889681550) (lf 9371783754641110941742) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 127008023109831) (lf 90169349013516) (lf 127008023109831) (lf 127008023109831)) (lf 15906709713) (lf 10604290078))) (node (node (node (lf 1187973) (lf 783713199668314140) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 139646433132598) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858316945) (lf 107762072190996) (lf 114912858316945) (lf 114912858316945)) (lf 1711436585663037500)) (node (node (lf 11879587985) (lf 136347495645212) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025301) (lf 14362001492) (lf 134702591025301) (lf 134702591025301)) (node (lf 9150593986187843141784) (lf 7969849211738563002400) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3473719)) (node (node (lf 1269787) (lf 95661135872044) (lf 1269787) (lf 1269787)) (node (lf 16912982202) (lf 138546787336276) (lf 16912982202) (lf 16912982202)) (node (lf 9150634525732254580904) (lf 114362363281476) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3482023)) (node (node (lf 123156108083344) (lf 1008901980485795886) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399367) (lf 118756651761676) (lf 14027399367) (lf 14027399367)) (lf 1666396741098422322) (lf 12080701492))) (node (node (node (lf 11476770955) (lf 1144013269854748700) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 1144052852273938486) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 87970996813846) (lf 14430134467) (lf 14430134467)) (lf 17114775742)) (node (node (lf 14161240211) (lf 98966650126366) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 15301640282) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556769312) (lf 103365099356196) (lf 193520556769312) (lf 193520556769312)) (lf 3440975)) (node (node (lf 15944730714125) (lf 737324) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866527) (lf 1135030259721961562) (lf 140200551866527) (lf 140200551866527)) (lf 8389501029) (lf 3375485)) (node (node (lf 1026919682362613892) (lf 12080332852) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13758980235) (lf 7010483402019495477262) (lf 13758980235) (lf 13758980235)) (lf 7852564565) (lf 136347495350279)))) (node (node (node (node (lf 1335435) (lf 14362402902) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 927843783054671926) (lf 11879653543) (lf 11879653543)) (node (lf 15906480269) (lf 1163278) (lf 15906480269) (lf 15906480269)) (lf 17114800375)) (node (node (lf 81605370723237347941498886) (lf 13690830876) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3557187603) (lf 1008908577555513402) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415303) (lf 87971265249306) (lf 135804250415303) (lf 135804250415303)) (lf 3277077)) (node (node (lf 118208171548823) (lf 125354929586206) (lf 118208171548823) (lf 118208171548823)) (node (lf 105016045559979) (lf 1144026463994544204) (lf 105016045559979) (lf 105016045559979)) (node (lf 13208400242012188368934) (lf 108863462883376) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3359067)) (node (node (lf 34636696870927) (lf 11677384750) (lf 34636696870927) (lf 34636696870927)) (node (lf 918844288368394372) (lf 82472767504396) (lf 918844288368394372) (lf 918844288368394372)) (lf 2089199) (lf 1105948))) (node (node (node (lf 319495) (lf 17046741118) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 112156226453558) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656526) (lf 6493992585651732906004) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 136905641238745)) (node (node (lf 3288473613) (lf 1035941170838618140) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 136353133035596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297449857048) (lf 114359544709146) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3260711)) (node (node (lf 5972959257) (lf 1144001175227105310) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 8486466157483194499150) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257893) (lf 108864268189756) (lf 15638257893) (lf 15638257893)) (lf 3506533)) (node (node (lf 855771350710796430) (lf 117659421818926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466157489772093574) (lf 101164465455116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 130857723298000) (lf 86870478979102))) (node (node (node (lf 1253521) (lf 86867055984668) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1117010363385823286) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573265) (lf 118757188632596) (lf 123709085573265) (lf 123709085573265)) (lf 16980549821)) (node (node (lf 1204243) (lf 1135033558256893980) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 15435874388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 190221619118106) (lf 114359947362336) (lf 190221619118106) (lf 190221619118106)) (lf 3440955)) (node (node (lf 50031738740763) (lf 12080021548) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 1117018059967332436) (lf 34638576148511) (lf 34638576148511)) (node (lf 909387) (lf 114362497499206) (lf 909387) (lf 909387)) (lf 3473779)) (node (node (lf 12013838499) (lf 9371981913024715604014) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 81373390077966) (lf 14564270277) (lf 14564270277)) (lf 2023635) (lf 98964972716084))) (node (node (node (lf 13624270987) (lf 5637586972) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 117660227125306) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369429) (lf 7305658333195195957270) (lf 48933972369429) (lf 48933972369429)) (lf 3260675)) (node (node (lf 46732801187861) (lf 9150395795362336374814) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 17046683738) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101206689) (lf 1343524) (lf 15101206689) (lf 15101206689)) (lf 3211601)) (node (node (lf 33537319477269) (lf 16643981356) (lf 33537319477269) (lf 33537319477269)) (node (lf 139650796044446) (lf 9372081019704308629600) (lf 139650796044446) (lf 139650796044446)) (lf 8389500973) (lf 3473789)) (node (node (lf 96218610196643) (lf 136351522422836) (lf 96218610196643) (lf 96218610196643)) (node (lf 1679437) (lf 87970459942926) (lf 1679437) (lf 1679437)) (lf 16712114405) (lf 12483354682))))) (node (node (node (node (node (lf 286731) (lf 13690830853) (lf 286731) (lf 286731)) (node (lf 1035923583082487942) (lf 9371873829932193398836) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124496039062568972) (lf 101164599672846) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023543)) (node (node (lf 80999653353768227677749252) (lf 126450682740764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715618958) (lf 136351925076026) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974708232082422267924) (lf 103364159832086) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3383707)) (node (node (lf 810731505810817156) (lf 1134993975837900830) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136351858458792) (lf 126459138850916) (lf 136351858458792) (lf 136351858458792)) (node (lf 13134604257418583777348) (lf 7010609516003201613862) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3391829)) (node (node (lf 10478020865789331144716) (lf 113255738097708) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13356277955) (lf 6124958620587021942796) (lf 13356277955) (lf 13356277955)) (lf 16980484325) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 15033491552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 13690830902) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551622) (lf 82473304375316) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16577781975)) (node (node (lf 6420178585566483398790) (lf 15033171996) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550824099) (lf 1144016568389943354) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068054) (lf 101165404979226) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293463)) (node (node (lf 963857191877664902) (lf 918821191442595870) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911276715) (lf 9298194953222417596492) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407143297191) (lf 103366441533496) (lf 131407143297191) (lf 131407143297191)) (lf 3539291)) (node (node (lf 105014166282395) (lf 1116988373153005614) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630279) (lf 84671790792716) (lf 1630279) (lf 1630279)) (lf 16040911023) (lf 125353386082332))) (node (node (node (lf 1630343) (lf 113258758094926) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 113255738097718) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523155985) (lf 101165002326036) (lf 44535523155985) (lf 44535523155985)) (lf 1121531563521933496)) (node (node (lf 9731956877) (lf 6040485916) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 13825163342) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043033) (lf 96767761055776) (lf 136903762043033) (lf 136903762043033)) (lf 3457327)) (node (node (lf 14563877015) (lf 1116979577060278302) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 9298185947122674466894) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257833) (lf 107764890763326) (lf 15638257833) (lf 15638257833)) (lf 3309929)) (node (node (lf 87046200935750735069642768) (lf 136351119769646) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416069) (lf 7674701295563557027852) (lf 5436416069) (lf 5436416069)) (lf 129757943038128) (lf 1089580))) (node (node (node (lf 1646761) (lf 3624239132) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 1135030259721961526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206729) (lf 84672461881366) (lf 15101206729) (lf 15101206729)) (lf 1720444884563640382)) (node (node (lf 10403094675) (lf 86867458752542) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930803) (lf 123159664394326) (lf 34638441930803) (lf 34638441930803)) (node (lf 2064608) (lf 7010510435711887654948) (lf 2064608) (lf 2064608)) (lf 3350935)) (node (node (lf 86871821664394) (lf 139646432886828) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638307647519) (lf 1135024762163773526) (lf 34638307647519) (lf 34638307647519)) (node (lf 1941707) (lf 1704016) (lf 1941707) (lf 1941707)) (lf 3408249)) (node (node (lf 55528894341157) (lf 1116991671687888948) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769540) (lf 82472901722126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8389599349) (lf 1089590)))) (node (node (node (node (lf 1204357) (lf 13825531982) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1144013269855010868) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 7969849201842958352398) (lf 114912724082829) (lf 114912724082829)) (lf 8121147447)) (node (node (lf 112159649513604) (lf 12482723868) (lf 112159649513604) (lf 112159649513604)) (node (lf 1369121227708629008) (lf 918836584202731578) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 48934106488855) (lf 114359276273686) (lf 48934106488855) (lf 48934106488855)) (lf 3260681)) (node (node (lf 98966248267908) (lf 9371783745845017919518) (lf 98966248267908) (lf 98966248267908)) (node (lf 1531963) (lf 136354877866086) (lf 1531963) (lf 1531963)) (node (lf 1099008067021611204) (lf 107763280150566) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3408215)) (node (node (lf 18144022454287) (lf 123151745450028) (lf 18144022454287) (lf 18144022454287)) (node (lf 14161600707) (lf 6051198665889813790732) (lf 14161600707) (lf 14161600707)) (lf 8523735143) (lf 3539327))) (node (node (node (lf 565253) (lf 16643981317) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 737334) (lf 3154485291) (lf 3154485291)) (node (lf 131405666967751) (lf 84672327663636) (lf 131405666967751) (lf 131405666967751)) (lf 13872496543863466164312)) (node (node (lf 7600842271574514024582) (lf 16912449564) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538930286643) (lf 113263388508236) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777753) (lf 7305766421785276301338) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 2214797335) (lf 8486430102297896402974) (lf 2214797335) (lf 2214797335)) (node (lf 855787295844221082) (lf 113255738146894) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108016365720617126) (lf 108863999754296) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440993)) (node (node (lf 105014032031895) (lf 837765193840148526) (lf 105014032031895) (lf 105014032031895)) (node (lf 118211393151171) (lf 87970325725196) (lf 118211393151171) (lf 118211393151171)) (lf 16040927441) (lf 139647037456412))) (node (node (node (lf 1253511) (lf 126452763508826) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 1144027563506122806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396644407632368042000) (lf 7674701299961603538964) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1121530463204868280)) (node (node (lf 10805715085) (lf 1117010363385823260) (lf 10805715085) (lf 10805715085)) (node (lf 134702859493557) (lf 136353267253326) (lf 134702859493557) (lf 134702859493557)) (node (lf 1008925627905540248) (lf 103364830920736) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424565)) (node (node (lf 12416458905) (lf 9298194927933650157598) (lf 12416458905) (lf 12416458905)) (node (lf 12685099188) (lf 1117010363385823316) (lf 12685099188) (lf 12685099188)) (node (lf 136904835899593) (lf 118760007204926) (lf 136904835899593) (lf 136904835899593)) (lf 3506539)) (node (node (lf 88521290481808) (lf 9150512897748741242926) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047094345) (lf 108861046964236) (lf 7047094345) (lf 7047094345)) (lf 974931) (lf 12080021509))) (node (node (node (lf 2885902347) (lf 11677319196) (lf 2885902347) (lf 2885902347)) (node (lf 105015240155307) (lf 1135033558256894006) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 7674566193072293806102) (lf 5839167571) (lf 5839167571)) (lf 140204310388927)) (node (node (lf 12013723795) (lf 7527055295275178770462) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 138552827412566) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 101166076067876) (lf 1843297) (lf 1843297)) (lf 3440973)) (node (node (lf 18143888236565) (lf 13825065004) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732412989545260630046) (lf 9371981935014948159574) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1663147) (lf 3506553)) (node (node (lf 810740302977712260) (lf 113261777895476) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6107553867) (lf 7969687072256372719630) (lf 6107553867) (lf 6107553867)) (lf 8389566565) (lf 8926216246)))) (node (node (node (node (lf 1204359) (lf 1106004) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 9150611980239078457396) (lf 7046832169) (lf 7046832169)) (node (lf 15906513101) (lf 108861181181966) (lf 15906513101) (lf 15906513101)) (lf 7986798679)) (node (node (lf 43433863667727) (lf 102260621656092) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 9371873833230728282170) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 7010483408616565243930) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162383)) (node (node (lf 84023517438318590189256710) (lf 117658348077086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584825526706189451290) (lf 139654620758136) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1892455) (lf 1359910) (lf 1892455) (lf 1892455)) (lf 3211609)) (node (node (lf 34636831121423) (lf 1144052852273938476) (lf 34636831121423) (lf 34636831121423)) (node (lf 55531042086981) (lf 81373255860236) (lf 55531042086981) (lf 55531042086981)) (lf 8523735087) (lf 102263507337244))) (node (node (node (lf 1613957) (lf 16912523388) (lf 1613957) (lf 1613957)) (node (lf 3154468899) (lf 16643981366) (lf 3154468899) (lf 3154468899)) (node (lf 1071971074416656582) (lf 7969714097152671875092) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 136905775456473)) (node (node (lf 3288473615) (lf 1135019264605519900) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 123158993305676) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 104463939911706) (lf 66526963769431) (lf 66526963769431)) (lf 3277089)) (node (node (lf 3825410069) (lf 86867459080222) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 1135020364117213262) (lf 1548349) (lf 1548349)) (node (lf 66527500738601) (lf 7674701321951836094524) (lf 66527500738601) (lf 66527500738601)) (lf 3391845)) (node (node (lf 855771900802187414) (lf 112161863598126) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 7896134315035445444742) (lf 91268860657676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906709681) (lf 10603446279))) (node (node (node (lf 1253509) (lf 86865042718748) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 117653784674358) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085573321) (lf 108861583835156) (lf 123709085573321) (lf 123709085573321)) (lf 208915598835772)) (node (node (lf 14027071633) (lf 139646433181724) (lf 14027071633) (lf 14027071633)) (node (lf 103915996881045) (lf 737364) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454455960) (lf 104464342564896) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3277113)) (node (node (lf 32437673631771) (lf 837765192095219756) (lf 32437673631771) (lf 32437673631771)) (node (lf 16912982196) (lf 139646433181780) (lf 16912982196) (lf 16912982196)) (node (lf 909421) (lf 127556503011396) (lf 909421) (lf 909421)) (lf 3359091)) (node (node (lf 2885984291) (lf 1116988373153300526) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 118756651761676) (lf 14564270279) (lf 14564270279)) (lf 2023669) (lf 918833288956182580))) (node (node (node (lf 13624254603) (lf 442396) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 112162668904506) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 6125057705276382412822) (lf 14430134419) (lf 14430134419)) (lf 17114710206)) (node (node (lf 7748434236364146507923) (lf 7600869293167915466782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 15435874394) (lf 1515577) (lf 1515577)) (node (lf 1585320401054597152) (lf 104464611000356) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457359)) (node (node (lf 33537051025429) (lf 15033172012) (lf 33537051025429) (lf 33537051025429)) (node (lf 140200551768223) (lf 1144039658134208602) (lf 140200551768223) (lf 140200551768223)) (lf 7315693645) (lf 3391869)) (node (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 7674566188674247294990) (lf 13893198019) (lf 13893198019)) (lf 7852564533) (lf 139646903238710)))) (node (node (node (node (lf 1597579) (lf 737285) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 102260219002934) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 127552879132686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712130791)) (node (node (lf 96217938927759) (lf 13825064988) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959873587) (lf 1144016568389894202) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 87971265249306) (lf 119311441649815) (lf 119311441649815)) (lf 3326229)) (node (node (lf 118208171532435) (lf 126454441230366) (lf 118208171532435) (lf 118208171532435)) (node (lf 105016045559963) (lf 1035940071327088716) (lf 105016045559963) (lf 105016045559963)) (node (lf 13208400242012120989734) (lf 114361021104176) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391835)) (node (node (lf 34636696838159) (lf 918829986595913774) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412634141899923931268) (lf 7010456379322219577356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958095) (lf 113258757996572))) (node (node (node (lf 581639) (lf 17046683655) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 1117004865827602486) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416623758) (lf 90169885884436) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 136905641238713)) (node (node (lf 5435957261) (lf 1117005965339246620) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 138552156323916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509769) (lf 118757591285786) (lf 123709622509769) (lf 123709622509769)) (lf 3375405)) (node (node (lf 5973155865) (lf 963857187716382750) (lf 5973155865) (lf 5973155865)) (node (lf 33539064438813) (lf 9150548944137946316878) (lf 33539064438813) (lf 33539064438813)) (node (lf 136904835916005) (lf 114361826410556) (lf 136904835916005) (lf 136904835916005)) (lf 3408231)) (node (node (lf 1318945) (lf 11677679662) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 101164465455116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857723297968) (lf 86870479028254))) (node (node (node (lf 1384593) (lf 1008893184392282140) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 1135024762163740726) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448465) (lf 118757188632596) (lf 14027448465) (lf 14027448465)) (lf 16980484285)) (node (node (lf 1543675923) (lf 1144040757645852700) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 16643981396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558295504352788506) (lf 118757993938976) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473723)) (node (node (lf 85231410240267290920763402) (lf 102258474139692) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1135033558256894036) (lf 69823216705591) (lf 69823216705591)) (node (lf 909355) (lf 118760544075846) (lf 909355) (lf 909355)) (lf 3506547)) (node (node (lf 11476983971) (lf 9372062977818008420398) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 5682272792713718054926) (lf 15638012101) (lf 15638012101)) (lf 2023603) (lf 1026919680013271092))) (node (node (node (lf 11476885643) (lf 117653515976732) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 12482986042) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 6936804516513626652694) (lf 46734814781461) (lf 46734814781461)) (lf 3416479)) (node (node (lf 83417800140907063963435012) (lf 9371756724247253647390) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511025036863824265240) (lf 126458870415456) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622460577) (lf 96768163708966) (lf 123709622460577) (lf 123709622460577)) (lf 3244369)) (node (node (lf 33537319477261) (lf 16912449580) (lf 33537319477261) (lf 33537319477261)) (node (lf 1144019321196232862) (lf 9298194966416557129828) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 7315497005) (lf 3506557)) (node (node (lf 127005338427555) (lf 138550545711156) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 91268994875406) (lf 44535388872717) (lf 44535388872717)) (lf 16712114357) (lf 102263507550266))))) (node (node (node (node (node (lf 286739) (lf 13691297868) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1008905279020630068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531337228) (lf 101164599672846) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8523817079)) (node (node (lf 81000833945388945089052676) (lf 136347495350300) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 138550948364346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308434414017740820) (lf 104463671476246) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178761)) (node (node (lf 83572884127876) (lf 102265185058846) (lf 83572884127876) (lf 83572884127876)) (node (lf 136351858458776) (lf 136354743648356) (lf 136351858458776) (lf 136351858458776)) (node (lf 13134604257418583777316) (lf 7231979452087373643814) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3424597)) (node (node (lf 10478020867438799912972) (lf 1135020364117164076) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13624713411) (lf 7674485122781442850828) (lf 13624713411) (lf 13624713411)) (lf 15906676941) (lf 3441023))) (node (node (node (lf 106501) (lf 15301910628) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 13825065014) (lf 12416589993) (lf 12416589993)) (node (lf 12322920480632667160590) (lf 7010456383720266088468) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2039929)) (node (node (lf 7600770206283894702214) (lf 15301640220) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824083) (lf 9298167921729048674362) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 103364428267546) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277083)) (node (node (lf 963857191810515078) (lf 9371864810638310735902) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911276699) (lf 9372062994310682837068) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108016365787996358) (lf 104465953177656) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3318163)) (node (node (lf 88521357582479) (lf 1135002771930923054) (lf 88521357582479) (lf 88521357582479)) (node (lf 56630687948871) (lf 6125039685380314759180) (lf 56630687948871) (lf 56630687948871)) (lf 17114718415) (lf 126450682527751))) (node (node (node (lf 79791760605869320014184452) (lf 1144027564110495822) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1035941170838618166) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 7010609506107596963860) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1121531563521802424)) (node (node (lf 10805715087) (lf 126450682986524) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995749) (lf 123159127523406) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930377) (lf 7969822190140798730272) (lf 136904298930377) (lf 136904298930377)) (lf 3244337)) (node (node (lf 10805780629) (lf 1134993975838195742) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810909) (lf 9371972923417646891086) (lf 68723570810909) (lf 68723570810909)) (node (lf 16712016101) (lf 108864402407486) (lf 16712016101) (lf 16712016101)) (lf 3359083)) (node (node (lf 10625756950164884619280) (lf 138550143057966) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973286981) (lf 104463000387596) (lf 5973286981) (lf 5973286981)) (lf 974965) (lf 360455))) (node (node (node (lf 7379454317793767374980) (lf 360476) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 1117018059967332406) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206673) (lf 84672461881366) (lf 15101206673) (lf 15101206673)) (lf 210015244697662)) (node (node (lf 12013707411) (lf 1144001175226777630) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 125358687682646) (lf 34638441930791) (lf 34638441930791)) (node (lf 16913268940) (lf 91270471270436) (lf 16913268940) (lf 16913268940)) (lf 3547567)) (node (node (lf 102265185853586) (lf 12482723884) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216672815) (lf 9298167937122211463254) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941675) (lf 127557308317776) (lf 1941675) (lf 1941675)) (lf 3424633)) (node (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 82472901722126) (lf 1663051) (lf 1663051)) (lf 8121131109) (lf 1105974)))) (node (node (node (node (lf 1335429) (lf 688133) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 9150548929844295155764) (lf 3288670245) (lf 3288670245)) (node (lf 13758980293) (lf 104463134605326) (lf 13758980293) (lf 13758980293)) (lf 8523800679)) (node (node (lf 112159850864772) (lf 927843783054671900) (lf 112159850864772) (lf 112159850864772)) (node (lf 11879702697) (lf 9371864826031473524794) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788998) (lf 118757322850326) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3293449)) (node (node (lf 1237015) (lf 112160789856286) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051498) (lf 138553901154406) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1099008067021611172) (lf 108862791794726) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3424599)) (node (node (lf 34636831121435) (lf 126450683035692) (lf 34636831121435) (lf 34636831121435)) (node (lf 14161633475) (lf 7305577262904345001996) (lf 14161633475) (lf 14161633475)) (lf 7449927759) (lf 86870478536732))) (node (node (node (lf 1155205) (lf 16644087928) (lf 1155205) (lf 1155205)) (node (lf 3020251171) (lf 15033172022) (lf 3020251171) (lf 3020251171)) (node (lf 114912858267791) (lf 84672327663636) (lf 114912858267791) (lf 114912858267791)) (lf 13872496543863466164280)) (node (node (lf 1187857) (lf 17046683676) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 13690896460) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 7674701303260138422298) (lf 53332287348821) (lf 53332287348821)) (lf 3490079)) (node (node (lf 3825410071) (lf 9298086841542593069086) (lf 3825410071) (lf 3825410071)) (node (lf 855787295844155546) (lf 1026933971449708622) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1908841) (lf 114361557975096) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 105014032031887) (lf 837765194242801710) (lf 105014032031887) (lf 105014032031887)) (node (lf 127007486173379) (lf 87970325725196) (lf 127007486173379) (lf 127007486173379)) (lf 16040927409) (lf 810734803405406238))) (node (node (node (lf 1384583) (lf 136348368306266) (lf 1384583) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 117653516222518) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085573325) (lf 104463537258516) (lf 123709085573325) (lf 123709085573325)) (lf 2072701)) (node (node (lf 11879456909) (lf 1135024762163740700) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 138552290541646) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570648) (lf 103364830920736) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3522869)) (node (node (lf 14563942553) (lf 9371981904228622581790) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198964) (lf 1144031961552699476) (lf 138551150198964) (lf 138551150198964)) (node (lf 16712016073) (lf 1556542) (lf 16712016073) (lf 16712016073)) (lf 3539307)) (node (node (lf 123156108132504) (lf 9371873826633658515502) (lf 123156108132504) (lf 123156108132504)) (node (lf 7047159881) (lf 114358605185036) (lf 7047159881) (lf 7047159881)) (lf 974899) (lf 12080685108))) (node (node (node (lf 9597722763) (lf 12080021532) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 1135043453861691446) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 7969714098252183502870) (lf 6107603027) (lf 6107603027)) (lf 17114775790)) (node (node (lf 14161207443) (lf 9297942726354516951070) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 139652339056726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287299617) (lf 101166076067876) (lf 53332287299617) (lf 53332287299617)) (lf 3457357)) (node (node (lf 18143888236557) (lf 688172) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911243935) (lf 9372062999808240975958) (lf 105015911243935) (lf 105015911243935)) (lf 130857723052202) (lf 3187075)) (node (node (lf 1026913085091496068) (lf 12080283700) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893214411) (lf 84671925010446) (lf 13893214411) (lf 13893214411)) (lf 8389566549) (lf 125353251864630)))) (node (node (node (node (lf 1597575) (lf 14362386518) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 9372080995515052818484) (lf 7046897705) (lf 7046897705)) (node (lf 14027432077) (lf 118756785979406) (lf 14027432077) (lf 14027432077)) (lf 7986798647)) (node (node (lf 81604190059559036492267526) (lf 1116994970222805020) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 963872580610719802) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 7305631313796454940698) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 84023517546404981246148614) (lf 10603937822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11584834533905444192282) (lf 139654889193596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 57731273252903) (lf 7010609521500759752752) (lf 57731273252903) (lf 57731273252903)) (lf 3227993)) (node (node (lf 17044242358287) (lf 810743594062610478) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926090784102505085681668) (lf 6124994649384040972300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449731119) (lf 229381))) (node (node (node (lf 122887) (lf 16912539772) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 16912449590) (lf 3959808043) (lf 3959808043)) (node (lf 936862535504150670) (lf 87970862596116) (lf 936862535504150670) (lf 936862535504150670)) (lf 136905775456441)) (node (node (lf 5435957263) (lf 1144026463994478620) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 125358016593996) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 107762474844186) (lf 66526963769429) (lf 66526963769429)) (lf 3195173)) (node (node (lf 5972893717) (lf 1008893184392724510) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 1144027563506171982) (lf 33539064504365) (lf 33539064504365)) (node (lf 13282196222757367775272) (lf 104466221613116) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424613)) (node (node (lf 855771900802187406) (lf 113261375242286) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8486430125394151096454) (lf 91268860657676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906513073) (lf 10604306462))) (node (node (node (lf 1384581) (lf 837756396002066460) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 1008923970718318646) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 114359142055956) (lf 14027448521) (lf 14027448521)) (lf 208915598770236)) (node (node (lf 14027202705) (lf 1035953265466703900) (lf 14027202705) (lf 14027202705)) (node (lf 134702322458773) (lf 15033172052) (lf 134702322458773) (lf 134702322458773)) (node (lf 190221619183690) (lf 104464342564896) (lf 190221619183690) (lf 190221619183690)) (lf 3359035)) (node (node (lf 50029859676187) (lf 11677319212) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 1035951066443415636) (lf 1564735) (lf 1564735)) (node (lf 893003) (lf 1605700) (lf 893003) (lf 893003)) (lf 3391859)) (node (node (lf 11208532131) (lf 1135002771931217966) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1146892) (lf 15638012103) (lf 15638012103)) (lf 2007251) (lf 927840488210939956))) (node (node (node (lf 10403045515) (lf 112155286749212) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 113262180548666) (lf 131404458762415) (lf 131404458762415)) (node (lf 117661905731730) (lf 7305649325995941199894) (lf 117661905731730) (lf 117661905731730)) (lf 140204243271870)) (node (node (lf 1220629) (lf 810734800385507358) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 16643981402) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272273) (lf 118758262374436) (lf 15101272273) (lf 15101272273)) (lf 3490127)) (node (node (lf 33537051025421) (lf 15301640236) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015844126878) (lf 1144050653250650202) (lf 105015844126878) (lf 105015844126878)) (lf 7315693613) (lf 3416479)) (node (node (lf 56628540203047) (lf 125356405981236) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 7969714093854136991758) (lf 13893197963) (lf 13893197963)) (lf 7852433461) (lf 12482723845)))) (node (node (node (node (lf 1335443) (lf 1089626) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 963872580610506806) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 5903633724897170210836) (lf 1695823) (lf 1695823)) (lf 16712130775)) (node (node (lf 113810124972175) (lf 688156) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550840499) (lf 9150548933142830039098) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 90170288537626) (lf 135804250415255) (lf 135804250415255)) (lf 3162391)) (node (node (lf 711652314142883974) (lf 136350046027806) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399648939) (lf 1117004865827717196) (lf 103916399648939) (lf 103916399648939)) (node (lf 131407277777095) (lf 1441840) (lf 131407277777095) (lf 131407277777095)) (lf 3440987)) (node (node (lf 10551816850933027127310) (lf 95663149203502) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1026930679425286276) (lf 7305604284502109274124) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958063) (lf 9060384796))) (node (node (node (lf 1171591) (lf 17046757502) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 1144026463994478646) (lf 12550758563) (lf 12550758563)) (node (lf 1071970524325265550) (lf 6789149498030877360148) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 136905641107641)) (node (node (lf 3288604689) (lf 1135020364117164060) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 139651667968076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930391) (lf 118757591285786) (lf 136904298930391) (lf 136904298930391)) (lf 3440941)) (node (node (lf 10268893333) (lf 9298122870339612098590) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 1117005965339344974) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108608659625) (lf 118759872987196) (lf 128108608659625) (lf 128108608659625)) (lf 3424615)) (node (node (lf 18144022470681) (lf 123156980039726) (lf 18144022470681) (lf 18144022470681)) (node (lf 5436416071) (lf 7010609501709550452748) (lf 5436416071) (lf 5436416071)) (lf 1071986469257216176) (lf 1035914782559158279))) (node (node (node (lf 1646737) (lf 1116979577059786780) (lf 1646737) (lf 1646737)) (node (lf 25841409253391) (lf 1144031961552699446) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 1212436) (lf 14027432137) (lf 14027432137)) (lf 139104597409980)) (node (node (lf 1812111379) (lf 1144050653250650140) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 16912449620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558295504352788506) (lf 1310752) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506491)) (node (node (lf 102815008776339) (lf 442412) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576082975) (lf 1144040757645852756) (lf 34638576082975) (lf 34638576082975)) (node (lf 614443) (lf 1622086) (lf 614443) (lf 614443)) (lf 3539315)) (node (node (lf 12013854883) (lf 9372080992216517935150) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 5903633721598635327502) (lf 14564335817) (lf 14564335817)) (lf 1728691) (lf 1116991672560844852))) (node (node (node (lf 13624369291) (lf 6040240156) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 7969822184643240591382) (lf 48933972254741) (lf 48933972254741)) (lf 3449251)) (node (node (lf 83418980732527781374738436) (lf 10603642910) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136901614280873) (lf 136354475212896) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709555343520) (lf 6936804525309719674918) (lf 123709555343520) (lf 123709555343520)) (lf 3260753)) (node (node (lf 33537050976269) (lf 17046683692) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650795946142) (lf 9372081021903331885156) (lf 139650795946142) (lf 139650795946142)) (lf 1941733) (lf 3539325)) (node (node (lf 783718705347707014) (lf 139650057355316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386436) (lf 91268994875406) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16980549861) (lf 102263507599418))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13691314252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1026919677798547508) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 7010609502809062080526) (lf 114912724082885) (lf 114912724082885)) (lf 8121147495)) (node (node (lf 79174300680324) (lf 138546787041308) (lf 79174300680324) (lf 79174300680324)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 104463671476246) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3211529)) (node (node (lf 810731505810817156) (lf 837756398149779486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136351858360472) (lf 138553766936676) (lf 136351858360472) (lf 136351858360472)) (node (lf 13134604257418382180388) (lf 104464745218086) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3473749)) (node (node (lf 1302559) (lf 1144027563506122796) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 78074720927756) (lf 14161584323) (lf 14161584323)) (lf 16980484301) (lf 3473791))) (node (node (node (lf 172037) (lf 15301640199) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 688182) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300615) (lf 7305604288900155785236) (lf 114912858300615) (lf 114912858300615)) (lf 66528440164409)) (node (node (lf 7600842263877932630150) (lf 15435874332) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 9371972912422530613306) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270018969750) (lf 103364428267546) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3375389)) (node (node (lf 1253401) (lf 927828390697353246) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 9372081008709192351820) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108016365787996326) (lf 107764488110136) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3375457)) (node (node (lf 105014166282391) (lf 102266258800686) (lf 105014166282391) (lf 105014166282391)) (node (lf 118211393167559) (lf 7674566187574735667212) (lf 118211393167559) (lf 118211393167559)) (lf 17114718383) (lf 126452897726492))) (node (node (node (lf 1106053) (lf 125353251864660) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 1117005965339246646) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396576851988690042896) (lf 103364025614356) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9187586568371679461560)) (node (node (lf 11879456911) (lf 136347495596060) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 125358150811726) (lf 103916265447589) (lf 103916265447589)) (node (lf 136904298930329) (lf 101165807632416) (lf 136904298930329) (lf 136904298930329)) (lf 3260721)) (node (node (lf 12416393365) (lf 1144001175227154462) (lf 12416393365) (lf 12416393365)) (node (lf 68723570745373) (lf 9298194954321929224270) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241481) (lf 114361960628286) (lf 15638241481) (lf 15638241481)) (lf 3391851)) (node (node (lf 123705863954585) (lf 139649654702126) (lf 123705863954585) (lf 123705863954585)) (node (lf 7047028805) (lf 104463000387596) (lf 7047028805) (lf 7047028805)) (lf 958547) (lf 11678031918))) (node (node (node (lf 1006739467) (lf 136347495268380) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 1144039658134208566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8265082710607389065360) (lf 6789122477532624715798) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 210015244632126)) (node (node (lf 14161191059) (lf 6641611579735509680158) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930775) (lf 126458199326806) (lf 34638441930775) (lf 34638441930775)) (node (lf 2064588) (lf 6789194542823244169252) (lf 2064588) (lf 2064588)) (lf 3342661)) (node (node (lf 102265185853578) (lf 1144016568389681196) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216672799) (lf 9371972927815693402198) (lf 69823216672799) (lf 69823216672799)) (node (lf 1958091) (lf 1769560) (lf 1958091) (lf 1958091)) (lf 3449251)) (node (node (lf 125905424130211) (lf 9371783757939645825076) (lf 125905424130211) (lf 125905424130211)) (node (lf 5302231115) (lf 5903651735997144842254) (lf 5302231115) (lf 5302231115)) (lf 8121131093) (lf 113258757996598)))) (node (node (node (node (lf 1597573) (lf 1089620) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 1008905279020679220) (lf 7046766629) (lf 7046766629)) (node (lf 13758980237) (lf 104463134605326) (lf 13758980237) (lf 13758980237)) (lf 8523800663)) (node (node (lf 1171471) (lf 102260219002908) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 927843783457488954) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788950) (lf 1228822) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195149)) (node (node (lf 47832447049751) (lf 113260301500446) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455804051482) (lf 139653412798566) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1062977070777794724) (lf 114360350015526) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3473751)) (node (node (lf 18144022421519) (lf 139646433181740) (lf 18144022421519) (lf 18144022421519)) (node (lf 945866985711370435) (lf 7969660049559096819724) (lf 945866985711370435) (lf 945866985711370435)) (lf 7449927727) (lf 98964972404764))) (node (node (node (lf 1220741) (lf 16644104312) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 15301640246) (lf 3959791659) (lf 3959791659)) (node (lf 113813078204559) (lf 6789122476433113088020) (lf 113813078204559) (lf 113813078204559)) (lf 13872496543863466033208)) (node (node (lf 1140973581) (lf 1035940071326973980) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834773) (lf 117661435084876) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882133) (lf 7969849208440028119066) (lf 66526426882133) (lf 66526426882133)) (lf 3178785)) (node (node (lf 5972893719) (lf 9371873817837565493278) (lf 5972893719) (lf 5972893719)) (node (lf 846779546229620890) (lf 1035941170838667342) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66527500755045) (lf 1507384) (lf 66527500755045) (lf 66527500755045)) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 9150422825756193669166) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127008023044291) (lf 6789140486433576091660) (lf 127008023044291) (lf 127008023044291)) (lf 16040730801) (lf 10603446277))) (node (node (node (lf 1646727) (lf 1144050653720461432) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 123151745450038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448525) (lf 104463537258516) (lf 14027448525) (lf 14027448525)) (lf 208915598835820)) (node (node (lf 14026940557) (lf 1144031961552699420) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025317) (lf 139651802185806) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117012018962432152) (lf 7674701306558673305632) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3424567)) (node (node (lf 14564139161) (lf 9372080983420424912926) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198964) (lf 123151745499220) (lf 138551150198964) (lf 138551150198964)) (node (lf 16712016041) (lf 108864805060676) (lf 16712016041) (lf 16712016041)) (lf 3285391)) (node (node (lf 123156108132496) (lf 963865983809404974) (lf 123156108132496) (lf 123156108132496)) (node (lf 13490512069) (lf 114358605185036) (lf 13490512069) (lf 13490512069)) (lf 679987) (lf 12080021511))) (node (node (node (lf 10403029131) (lf 1026919677798285340) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 1144050653250650166) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 87970996813846) (lf 6107619411) (lf 6107619411)) (lf 140204243271870)) (node (node (lf 12013756563) (lf 810734797969588254) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 15033172058) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193520556769360) (lf 7010609514903689986084) (lf 193520556769360) (lf 193520556769360)) (lf 3490125)) (node (node (lf 33537319477275) (lf 14362001452) (lf 33537319477275) (lf 33537319477275)) (node (lf 140200551866543) (lf 9372081014206750490710) (lf 140200551866543) (lf 140200551866543)) (lf 1941613) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 117659824472116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 84671925010446) (lf 13758980291) (lf 13758980291)) (lf 8389566517) (lf 136348368306230)))) (node (node (node (node (lf 1204363) (lf 14362001415) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 12482723894) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 118756785979406) (lf 130306155323533) (lf 130306155323533)) (lf 7986667575)) (node (node (lf 81605370651179753903570950) (lf 1144016568389681180) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959857203) (lf 102260621869114) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 7969714100451206758426) (lf 119311441748119) (lf 119311441748119)) (lf 3195157)) (node (node (lf 118207768879251) (lf 123155906297886) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559987) (lf 9371873843126332932172) (lf 105016045559987) (lf 105016045559987)) (node (lf 13208400242012188368966) (lf 104465416306736) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 3277145)) (node (node (lf 34636696870935) (lf 98967723868206) (lf 34636696870935) (lf 34636696870935)) (node (lf 125907840311491) (lf 82472767504396) (lf 125907840311491) (lf 125907840311491)) (lf 1958119) (lf 1089564))) (node (node (node (lf 188423) (lf 17046683653) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 17046683702) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 87970862596116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136905775325369)) (node (node (lf 2214731789) (lf 113255335444508) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 126457528238156) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297584074776) (lf 108861986488346) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3227943)) (node (node (lf 3825475609) (lf 1134993975838146590) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 963883575995449422) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282196222757233557544) (lf 104466221613116) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3457381)) (node (node (lf 855771900802154638) (lf 11677630510) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486466154191170060422) (lf 7969822179145682452492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638077617) (lf 927828393717252126))) (node (node (node (lf 1646725) (lf 10603446300) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 1035945568885194806) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206735) (lf 114359142055956) (lf 15101206735) (lf 15101206735)) (lf 1711436585663037500)) (node (node (lf 7674638256168252850316) (lf 1117018059967332380) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6936804533563976614036) (lf 15301640276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 190221619183642) (lf 107762877497376) (lf 190221619183642) (lf 190221619183642)) (lf 3391803)) (node (node (lf 50031738724379) (lf 1144009971319816236) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 1144037459110920276) (lf 34638576148527) (lf 34638576148527)) (node (lf 892971) (lf 114362497499206) (lf 892971) (lf 892971)) (lf 3424627)) (node (node (lf 11476967587) (lf 1144009971320176686) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 7674512145478718750734) (lf 14027399365) (lf 14027399365)) (lf 2007219) (lf 98964972666932))) (node (node (node (lf 11476787339) (lf 113254932594716) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 12482936890) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 6936723451720333836310) (lf 48933972369477) (lf 48933972369477)) (lf 3227907)) (node (node (lf 29139004465171) (lf 8264952079822667284510) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136297) (lf 16912449626) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272225) (lf 118758262374436) (lf 15101272225) (lf 15101272225)) (lf 3178833)) (node (node (lf 18143888187405) (lf 15435874348) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044462) (lf 1144052852273938522) (lf 139650796044462) (lf 139650796044462)) (lf 8389501005) (lf 3441021)) (node (node (lf 88858040197222780681601030) (lf 126455917625396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 87970459942926) (lf 927853687049044106) (lf 927853687049044106)) (lf 16980582645) (lf 12483338298)))) (node (node (node (node (lf 1597587) (lf 737287) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 1116994970222805046) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 6789077440436839301140) (lf 44535523106831) (lf 44535523106831)) (lf 17114783975)) (node (node (lf 113811198713999) (lf 14362001436) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170915) (lf 9371909862027747311674) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068102) (lf 7969822186842263846938) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227927)) (node (node (lf 7895918115861830975622) (lf 138549069316126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399648923) (lf 1144026463994593356) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805324288199) (lf 7010609525898806263864) (lf 135805324288199) (lf 135805324288199)) (lf 3473755)) (node (node (lf 88521357615255) (lf 95663551856686) (lf 88521357615255) (lf 88521357615255)) (node (lf 1026932878448541828) (lf 7969687071156861091852) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114718439) (lf 117656804573212))) (node (node (node (lf 1237127) (lf 113258758045774) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 113255335444534) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 7231952420594004721684) (lf 1712209) (lf 1712209)) (lf 136904835801273)) (node (node (lf 5436088337) (lf 1144027563506122780) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593222676) (lf 13825114190) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622509721) (lf 1261594) (lf 123709622509721) (lf 123709622509721)) (lf 3457325)) (node (node (lf 10805780631) (lf 1026907583170691102) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 1144027563506221134) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712016103) (lf 118759872987196) (lf 16712016103) (lf 16712016103)) (lf 3457383)) (node (node (lf 53328528793629) (lf 125356003328046) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973286983) (lf 103363488743436) (lf 5973286983) (lf 5973286983)) (lf 130857723101360) (lf 1144001175226662919))) (node (node (node (lf 1384601) (lf 1144001175226662940) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 123151745499190) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206733) (lf 5903651740395191353366) (lf 15101206733) (lf 15101206733)) (lf 2089087)) (node (node (lf 1812127763) (lf 1144052852273938460) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 17046683732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980385997) (lf 127554087092256) (lf 16980385997) (lf 16980385997)) (lf 3522875)) (node (node (lf 102815008776331) (lf 5637586988) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705583) (lf 1144050653250650196) (lf 69823216705583) (lf 69823216705583)) (node (lf 1630363545496010794) (lf 127556637229126) (lf 1630363545496010794) (lf 1630363545496010794)) (lf 3252619)) (node (node (lf 801734203301724323) (lf 12080037940) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 15638077641) (lf 7010438366023221690382) (lf 15638077641) (lf 15638077641)) (lf 135256306499762) (lf 1144013269854748677))) (node (node (node (lf 7453250302387237781643) (lf 123151745204252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 125356808634426) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 101165136543766) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3482023)) (node (node (lf 83418980840614172431630340) (lf 918821190502891550) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136901614280857) (lf 138553498501216) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876069) (lf 7231952430489609371686) (lf 1876069) (lf 1876069)) (lf 3293521)) (node (node (lf 10478020867438799962132) (lf 112155823800364) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1597507) (lf 9372081023002843512934) (lf 1597507) (lf 1597507)) (lf 2072813) (lf 3359103)) (node (node (lf 8486285992611741450374) (lf 9371864822732938641460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12248998395249496195084) (lf 96766553096206) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16980549813) (lf 1026922978548154426))))))
set_option maxRecDepth 524288 in
private def p25396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a2760c59b08ae10ea75fc8391d7b18647204ebb8a7e186c7514eb9986e2eb40b88c9a9d6f166c22b85be9d6b14fc759c5970b753ac623784d68de71d443794eaf861a3ab66e186d49c4b38943284495892a177a755c23506ae0c32678c61906f10d361a68cf09d530d4c1944ea78ad216fa752c6c30db536c66d885d09a03166c22b85b88cdf16643374ce1806200cc6708d010a0233fa751c5970a4d3a8630e84bd0c811cf639e87670de13a7e2fc85450a151cde3a887369d3b241474dc367142d3a662c585168d131d7c34480449d2f112473fce7f00893a5639a87670eed1db624d81b68d3b1db434e4e93898e0192743ce650e3d1dbe0a58e868eab1dd43aa85d08d8b1b144b2833912b11b1619e834313c90a2602286890ebe1b1414447138e261a5e3b78696878b0f1425c411381b6044a748c14302393a2e2328064934b2a144d28e8b13b91b3e3b386ce9d1f17cc3abc7670eae174238ac75f0e291a4e3b686929d0b3a145424e8d9cca1b6a745c35714e11be6309848d0e1e145a347c6f90ede1a3a744c14d1d0f03440324e8586b628d24d2c35b06be2692741c701090139fe73f86889d03112c38a8e7f8ebe1bea73ec0c900c939ee0a780648e43183c23784d70e421cbc36e87890622059e2ad866882cb059c00b81649cf316741404e779ade17b42aa864e9ceb0c4436f84dc9ce70a941518e0c9c3f169c70f4e71853605646c584d70dbf1b7c37287229cdf187c2cf866e9cdb0d6c7184d339a661c62386c7670e191bd639786f49cd7053c1128e6981aa01926dfc1571b7d399e37286de9ccb1d4439f4df58abe37d436d4e6386b637c2730c3b10a49397e3318e5d8b9a0c3272dcda90ee1396623784d49caf18342c586609cab0e9428b4e038e5a380a729c0810726100a728c44f086d393e1ed80649c9b1acc345c68b0089392e237848e9c930dbc3394e478a421542341c6830d7539162c085b89c7b38f43304e438b3a16fa3a4c7490abd39062cc866c9c7f0e9460947738c4219b233dc67b0ee538f63bf87830d0619ec3b8871b1be737cc2aa86549bff0fa42bb8dfe9c7708e42b64e39814210e2714ce290e1938de3c087189c07136426b85591c0538d62c886669c6716643394e318c221992396c77f0f061a0c33d87710e3638c2340c6810e5938c626c84d70aaa171c3274d0786ca07d468344cd895a123a264c4c900c21332717c2271c5b027414844a7844e0a420fcc1f90509128625385d9094138ae2c9861106ca198a714c7670f090fd61fa83f30045389e3278e258842388e306858b0cc538862d083b10c4614aa70fc36f0cdd1d1e10e82170a191d1634187450abd1b062af82610e8e1dd43604e1d8cae157c3b887810e89386e34087209c3315dc70bce130c9e38563b886830e321dfc6c94e1387d616442e285c70cc2384669884d49c1f1dd438d4e0d87e20fbc0114e0b8cc234c6698871a9c13007c0b14e0780fa0e3407880229c0b37ec3c24e038b961982700c60f0cc11bb63a886ec9bff1e0c33d871b0efe1a0c3b8864f0b8e13526fec5fd0b0614326f3ccd5189e05dc5e3467f814208e41b682808843379c3bf42678dae1b6c33d867f0d821cec3a482670a3610842af4dfb8ece1cf26fcc3a50a351c3e39f87510e1d37de2af871f1beb1d443a44da19b4219a26f9c4d50b8e194a6f8c29b061937be11a8ded85360c526f5c46b09191ba626a84010e321e043744de98e32379e3c087708d871d44361468b8e9e1a2a6f2c38307690b86018821703aa07ba16bc2d70bae0b82073c0d103a1039607380e50bbd08ee14e8328810f167404680870b0201cc11d856c9bc700bc2fd810a9bc300bc0a380649baf14841ea8dd68a47148c2b64ddf83aa07b26eec5a11bb70fb42b64dd78082375a081c0e3020537661ba85a706f1375e1008021076d37560a581ca9ba7010c1ea80649ba3187c2ef4dcf8196072a6e6c02d010d1ad63b786b49b9301046e44dcb842e01040ea82009b93080400680649b8f010410c82029b8b370426c830f0e3217246e1c6830ee2195a6e0c6d50dba1a0c34087710e42135c26c85c70aaa195a6dfc3130b9e136a6dec1e3068219f26ddc5830bfa19726dcc61106ce19a26dbc3df00c936ce6d986571b6b1dc43a9c6830ea617426d9c5570ba20c346d8c7570ece1b62375c0e1021119f61c985f10102141c39a867d0d7a1bac6d7cd7f0aba100a6d6c059099536ae23584ad091910f62d4843c9b531e0436a4da7862a36966c286629a671e043934d318cf61e0a5decd31177a0fec6994da386a234da6bfc57b1afd36866c283109afb17cc2ba8d7c9b3f161c2704d9d853a0b7a6cdc71908da0e4c341870108fd36660d982730361365e34f875f0d2936560f082870495364e2c883eb0cc2172c26a4d9186c2054c6c7c33b045e0c426c6c3d90c81362e0ac83149b13073c3934d878bde15e41a186509b03054c6c086830ee2194c2e285c90cca0c3c6c2c7831b071dd436b4d818daa1dfc18785cd0cc935fe04082509afb078c2834d7b8e321c6c341867b0ee21e0c6bcc64f0aa619826bac3e90af635d26bbc4b50c5d35d62c9822b0cc60c162af87830eea1d1a181c30500be0c0a6b9c29b062535c615182009adf11b426a41cf8f021dfa0e6c1cd00b2073a6b6c389077535ae1f383a50845) (q (ReplayFast.packedGroup 6 0x15cc7384f219dd21d7278fc7831c1e1d723b3c7671ad13c766f486509e3715e43284e779c1e19ec73b4f198b06142a33cc69d0cf13c5e2fe850a9e2b01d40524f1389ee1922788c5a71e1f18643364f0d8b4e1dca785c5a70ce534ce69984f09e13140c23f87090e713c1e2bb864e9e0b37a4329474988821d22781c5e31e0315dc77a8de90c9d3bfe72d83109dfb03240544efb8de61c7a77cc5870cb93bde2d287729deb11bc779c3e909a9387611a833f1c393bc65fc819117c93bbe10f81f09ddb17dc3214eeb87d61352774c47f1dcf1c1438e4ee581d2047276ec5e7096a18aa738c3930a053956259862a9bdf08d418a4dbf8c3236062d2866c8de31bc46b5c70d09191dd606380a88edf08ac3a144358ace10d23b3cd2f0c52359a3b2c383076d1d7e257862a8ebb0fa46b746578be6195a133c59504cd1d6e01e8edc8c97012c325475987d236fa3a8c3591ce1021e01680868e9f184c72a467d8af619f23a6c33f1b011d262c68d6a8da317643684113806e044a399c2250edd1cbe0a0830083f308dc0fc41e586ae37ba07dc02701f500a601481e4872b00ac1ca4083804a020a042c0250109045601b8114822300dc08840ff804e03fa04ac0350129026601a8098812f00d404b41f7807207da07ec02701f91c0e3ba87028dfb1dd439940078e9e001a35cc74f0d711a463a786908d8f1d3c36346e58e9e1bf233bc75f0ced1ade3af86b68d3f1d7c34f46cd8dca1b32355c6e50d551c4639787108e131cbc38446ef8e5e1bba356c72f0d591aa639786a88e871d443a447358ece1d92365c7670d951c163b387048dcf1d9c39a46e38dc61b9a392c7250e851b8639286e08ba31d742e8474b8eb61742346c7590ba1157e3a6855e8d0f1d2c2af40458d1a0112342c687008919e63428044800f19e400346778cee001a6d0c35f0b26055c11a8da08e370d840ac830f0b9e0c442ae85cd0ab619a43c187750e3613726dec57b1b79109e02184269da300f47684e91807e3a42672c44f19c91e062c087809c93169c7244ee3819a37326f2c0431bc919fe2d4867e9dc316447004ddf842e377a6ebc21d1bad040e01781029dbf01bc6e641fd808207f20ffc04103fd08060208200840b010410243b780860eda1ddc04307750ed602183b48767010c1d943b980860ee26b6c0431ad9080e020820283db00c40f64d71808235c2045c02d011502260168088821300bc0844105805e0412053c03d014d02ae01e80aa8dd700bc375411f807e047a090c03f0241049601f8124824700fc09140a9807a02a2051c03d0145029601e80a4811b00b40464107805e041a08ec03f0239042e017810a83d700c40f541f1806207c20f7c03103dd0e6e019839a873300cc1cc439f80660e7a1cec03307390e8601983a0885300f42144e9f8afa3a7a76ec0a300ee3b6e03c856c8d2f011407d86970d0d3b6611f823d0bbe3b5e238847300453b5600f801707ed3b4e1c683f7002e11d228cc58b0a3110a606484291da1109e213838907693b4603c80a49d9f143432182211a8d3b362fc85450c813b2e30e859b0a7e39821c5c38b1d8b010c2504ead8b1e18343344ea9835213f2749cc0f04b234226c6c5f91b1a142a325c1190986192a1c5c61d09420e2c251464b8c3a128425183d107170e2c1da46498c92174c3254e1f829a07426e4c4c51d25370e0a181410c89351e3208643029e0c02679c4c709f933962cd83ed0871315626184a098a731545ec841f18a5338e6068d47083e35125c3cbed17b205c45c34c758022004c0b14c73923e2bfc0df88aa8f03166c22785be8eff166c22d85be88ab166c2a684550b711cfe2c7861503ea146236ac2870b851a0e34186d48da3175424b86448caf1cc43648505057214b41798642869b17ac2b88650801f20cc0198e9f0da2003c41287cd0f8615c42f587e3069a1fdc117833d0cae1c6441c8ead1cc51c6630c866e8caf0a6c3e1833d045e00cc74f88250bd615c41aa8eae869b1f8c2fd80331d3e20942f585710b3a08e414e8ec70666195c3b887810e321dfc39f833102a2207475888150c3a05441a6881c8e7f011c41c836d0f6236e42c588290c361cfa1a6c56d0bbe0f9423484da801f20cc0198e9f00620aa441287c30686078c1a686d1001e20e4023c6191c3d003e36882390552003c671800f00a60aa402a86d100663a7c41287c303c60c043f1823900a200c402b8cf319da0b946728ea91b92175c29f8642801f20cc36880331d3e20943e181e30ae217bc1b68dc30f62002c0298047023a1f8c028800f0062015402b861b0c3a20a46e483b7102a162c0878c7318ea36e428a87870e6e14126e1c6d106da1ec441980331d3e20943e187e3068615c42f7873f1052162c6dc8d059b861dfa35fc7510d7d338e2ed8ea88e7f167429f852704de3ad236bc3eb1add1b4641980331d3e00bc023800d006201547628ebf0cbe3b2c41287c70fee1f342c9823506be07f43f183771d76184414d882903ea341467185010a321cec39f87750ea21b5c3688e6305da0ccc17982d69d973afc0198e9f104a1f1c3e685710bd6164c76387e3066618441b28ec29d93166c2dd4ec7805e00c42fd8d9c9d8b20cc0198e9f1d7e209476387e30f8e0d943088ec49d8f0d0c3e14ec58ae21f1c2f785931d87195c3b887810efe) (ReplayFast.packedGroup 6 0x43060628f3e8b6b16d42d7856ca17f034470f4fa79f4e1e1285ec6231fb5429675d8eb52176086485250bb8b2e14fc2dc4ecf8bf2151476750b98afe42de1a48fe8a16b1d843174f678c1e11bc7b350b39c3634163c48ee08b87341433045c18b8615842e050b18b02117c2dc50af9e7618aa856c2950c2e1d4a855c141024542a66aa8f4f1acd429e10f8290a14b035414850a38cc6156c18650a18d961cd43ab82bb08f218ba36ac6230a49092e2bd86ed0d7e0ff4125843f0da9427e29c85970b7142760e384bf09f91dce2cc8772a13718a423f44598392116284ccf6b07320e0c24f47398e6e1c7a377c6ef0e71425e11181f0a12b0f6c1d05093852a1d4a166c57d0a8a14341668648a123386c3bd865485df17242e285c70bc21b3c38682ef091e423e17984ab0c894236117830c90c308bc430508b853a367416c8147020936266c48660a11317b432750878a9e003c03250858c7218cc2ef4117803a005c08b903ea1070484840c0ed01d6177a83fc06d0186373283ec0c50342072a07fc47d01b603fa20cc5610ace106a207c419081e15b283dc2a3047a0cba83cc145020941de28e8431076941d600e801902d141ce2d885ab0ad941c62be8550a0df13d42df4ddb8c02144221dc3d50a4216046ed83b4872b11f41c08394886b10d421d506d89da359a002c111000a07da835c14b03a141a61ea83b8a0cf01740e846e38b4e0dcc339469b8dc61a6a748c0e91d21105e816810509a617ec072440b8816105c2b6468d9cca1a32832c0ef0bbd418e10b81fca0c3038c082505f897a048282ec5090739416e2088398a0b301bc044505787660ed431184a28a770e0c3b2853b0739397e3a186db0f0e397a82ac6631b0a0c32829c22103d9393e0198e4ea0a30f2427680bf1d2d413e1bb80a106f14136388876a941317c42f985e51411412e30484b3091941262cd84388dff1c9437f5047828e0b7a822c0c704e61d6a821c0450e4a14da820c06100c60c1a81ec05b207940fe76b84a2a07b01641834765879e1d9281dc33b10d940e681c8335066e219281cc9650682222a81bc273018e0a4281ac34510c940ce1978f7f065540c61a3902f8af21952816c149021506160408184a05712b407c902988d61202813c0cb0119409609f8122a047030c04650218b2619a25f8c19517e1407e2ff8349053a19742b2832ea03b03e415d501b852a3eca80cc5e30ca5405e2b98fdc8d231a4434c501587d2100a809c0f909091a9e71b86a6a0231814332500f81e211d400d8162a01b17dc320500b9db20ca2804c60f0cc9401e2bb8654a00b172c801c55909a9400614a82ee9fff1e243bd86670cca154c7fec5c50c9d3fee2b483309ff30ccc0f082be9ec312ac7b04ff7810203e40c14e618b42188c730450583c617cc2824ff586ce38c27f9c2950ead3fc62ae83149fdf055426b4fed86d219922e6c6650ab6173418a4feb8bda194a7f4c5ff0cb93f9e2fb86449fcb05641894fe383c60ae27f0c1551fbf11b426b4fdd8726141a7edc29d1db208ea7ecc3eb0b2a10927ebc31f0bbd3f5669884d89fa70fd42b64fd18c9e108433247038e061e0a756c3651d593f3e76c832e9f2719c433985db1f253f362c286010a153f2e381870a9f9315e4327472182ae1c827a6c5ef1e993f1e2c88db89f8b043c7e1c4af091d3f06257847e9f7f043c1d284929af717bc6bd8e029f7b04f408e4fbb853a0cba7dcc6111e813ede702873e9f6b18447144fb38c2a1d5a7d8c29d06553ebe39686648edf16543b74fad847e0cb27d5c3451f5317bc3294fa78e6a18ba726ce4d03811336087861708d613327d2c10f1c953e8e08786171c953e8614d830e9f3f06fc64d4dc19b820c3a7cec14302453e6e065841a9f3316140f646cd8d9a17427cbc21b04053e56296850c9f2715a41944f919bd213627c7c14b060d3e360a9830e9f170a7416d4f899996334c64c8f8786360592646cc8d031e30527c2c13f02393d262358f489f0716a42b6474d86c21d327c0c29d0bbd3dfe11c837c9efb1c1439a875709020ab43174f7b8796085473fce7f088d3de630285e31ecd3dde2b885eb0c9d3dd603b80aa9ee701c46e64e2988da38a27b8c14b00c93dbe35481809edb1ca42784f6b870e0e627b4c61f0b3e19b27b3cd7b09aa15542ac864f084219827b1c5f50ead38a62f68e771af613543c18f629af338a424747298e521c9c33d81cf1af13d960e784d51ec715643304f618a5a1902153c019054d3d7e29683a30a493d7670d84d69eb7024c60741d983b207aa7acc6510e121dea7a3c38307653cbe37687069adf178c3048f2f095e35bc1d1871d1e8e14927abc5e508de12bc7904f558ae2385a7a9c11d002e02aa7a8c77b0c9d3d3e23e8c5c9e9b0d143284f4b837e33727a4c4af09193d1e39a852d0c55363633d870a8a97152c6c64f458eaa1e0a7a1c23905093d0670d874a9e2f160c78b4f2187263c8279fc07501453cf62fb8eed07c2191279dc67b0ec53ce611083069c3b0f9c70e4f3781d2050408e445988b213f279ac01f07691d0611283008deb0fac237873b0e82383c37a871109ba10940ca84929e67383c6b74f3185020a0c11b82009e5f11bc2578d6f1e5b1234795c70d0e393ca611c83289e4f0d846d2871a8caf078c32b4f2580ea02aa791c52f1ce3))) (q (q (ReplayFast.packedGroup 6 0x1d7a370c0f102d11a9e8e086a703051a8e37086a2a3b345c48e051d782ae251a8ead0e721ea06ca8e9c59f0c3e149a8e8c4af090142862f390a08deb0e9437a874ea39f0e1c8e74fc38c123f0a8e7c3db07313fce3058ff2849f02042bd824ea39b017c02c8290a3970f9c20151c98af61d0a8e3c22505210e161c283f6a2f7320c0c78c0898ff331c8bd8c7ea38b11b48e1c3eb09b9470623691bf87d2136a8dec7530e6146ee1f68e38a373033404651b7870a0e7a8d1d0c523460e62704c01b1c1146d61b69198a367017403081caa3631824257862ea35f14b40f0850c875f010c1d78022a35b03440e550978b4607ec0ef90970a4d46ae0788162a35311b426d51a7807e00f40db453d8a7a087c28651a5871a11d2151c2a323120cc28d1d0c500c60f6c0f5850ca34311b43aa519f860e0b72889c617074a444c3a582eb0e22124a862c511218a07aa5a5c6050c1e2d2a8cec5810b360fb4672843320fe432c20d4e398b5238e28cdc23906da0cc22afc3e90abe1d0c733871f0eb13846700846f1c2143e6037808aa0a70a7487c80e31b3a414c16d50f9853a422c0f6805f044243e28ccc2390475465e04e8434a15742ac091813d05b5465614385c09f230fa47c88f76a327411c16c519182aa380a8c7d18920f54636297873ea2f31dc42ad9178a317056433386650ab615642e58e7487670f541d9419d8b26024c0ce8668a313006400e81629d17118c745508d852e0cd4846517f85ea182c31650878a9a421a828c13920a13f1630b8fc48dd30fa437451738c2245fa2c2c58522e5170e30285c2859b17ec166411780a6045a7dec0e11f793c862f88f20a2fb0a6c8be4115825e04521cac3bf072903fe09780fe8a770f6c29d503b866a40ea81ac3432069461e1ec84cea2cf050c8b35133844644ca215c3d5085541de1ea90768e9f16343a7509f8afa427a8c2c21f03d914663068518822704a40894e998c1a3a628c1c14520c144060639100a1970f3c865406d818601b27a3c3cf1e8d109e1e884269bcb0f3c6f24ddf8062377a8c0c5a901420a128bfc35b1b4a398a8bec22f06b60c328bdc18f180545e66d4830ca2ef055c26c517588de39d28b9c539213e104428551718dbe0c4a8b7cd310cd145b62a9855720a945ae20a85be9cf7089473d5169843e07aa8b3c49d02410b460a3810b05a2039289fc399227e0e728b2c0cf011944ce1ed9132822b122c06f8114a2c7018c02e859d052145862fc850ca2bf031c05391011db545762cd85bd22b7158c21c51598b5210da8abc0cd1dbd455606981d0a2a7033c20a9058a277052489d81048d8f0e141cc46b38d8e1aca8a8c0d31c3d36de06480a68a3b089c6db407b80fa01ec2b6442b8a3a10ac1da47478e8e08028a7c02103d9418e0ea9062a29b166c1f685810ad9452e2bb83e907f943ce2d390f2a29316041f68ce5228f094c063875aa28b0f9c1fe4c158baa176432246d189421874368849e850705140e5427b850615a413d46ad81262f8c60a848b18250676356819ca287031478a46ad8d5a1e228a0c337061d35860658ede8b87178c2e14d5b982a358420f8d5a8e2f073c770468b8d161c5c25b5129873244a41c28432a0cb15f428640f181e24192042c0670109434e02f90d2810b02bc042513f8b0a143289ec05f00b6072a89dc013001605241ee806483871a2c35981c2a2733cec31851378c4a0c0a89ac14d220d44ce2848550a263005c6e6512f829e0c1a896c3db07391a761ea83b683831a740e0512b81963732894c383079e0e62893c22900c9025e03380af012d44962a2857d0b75047e840811ea2470f4c1d9512181d2048288fc2231ba544762d28672a237038c88151198016004c032510f8012004403242cfa21e0412072c0e502090b0e16782c30bbd445e02c911580ba134a889c7550e76146a888c107221f378c072510d84521542885c07100e615b282ec3db20b9432610b90c881fb009c09a83c901f944260d68f3ea20f00b406580648ceb169433a44318bc61942217c57d1a0109b621784310ad9094e13682770ad90926124855704a507be01081eea20b006c0535103829204126d6c05d1b59209e05e8826a20301dc13680a69b6f03546db505b87ae416a428c85f10aa0d7c42846fd8dfa1cea74ece9d150e28dc1ac89209d3b3a741ad836111f943fe53e869986b628b207dc2b3026603ea07ec68b0d3203f287ec017020943ee0a484d2a1f3041416d506780c2419a87bc3d9073943d609e80e1020943ce1b98674a08f0c0c8238306a1e3051c83050ef844a0c1a036c06d014d43b60308063061143ae09f81a7039543a60a2810a8d531aa436e50e781c60422357c9ed13ea0e4c4f4469d8d5e1a7408850e585ea21ca871c2f51459022600b8088a1c30f842a850df813a10e2784c55d09b51e4677384808e4b15cc1c98f08808b1c94022478f8f1e1e4403250dd845216ea86dc147021543660df8910904f1a2441350d78a9a16e286ac2290601434e02d81d0a1a31c8c733830ea19f0fac26c4e4787aa391a140c5610aca0a02866c3d3099d391e10e8e46a1970e0c1ce48278d6207123e7c0e1027a04823e2c7cf0f8a078c41350c983aa07aa825c46f2095431e151823d0651431628882230a15430e06680d508353e6e0698f9a9b1312d43028d8909e1) (ReplayFast.packedGroup 6 0x180425a85e70eaa4ac2900c5fd0b06480295ec03b006e12427e1c5fd0b063f0a904c58324114aee02a8031005e014c18382d688830e4c22052b98a72143a8a2c05908cd11062209144a56f1dcc7f84f8d85360d647c64ff19cda2be42368e6d0c160a6c4568ff102ae0d641ab8921138e4adc38e91c523c22b3c91b8abca56f179c3ab52b58286420408e51bb8b0617f425a85e70e0a1cd48dd52b385ea265a755c29b1d554ac63a987630e0246ee8dd8edc9cdb4ac473650a38d9e428a958c7831b064acc2f392b0a5670a6c305835b0f06360c95992b524fa468445052b590ca3fc44b852b38f06360c958c89d24fa25b21cdc01f02090e0e1c1839a9e13360c7078f08a433165c90c4fd38b363f4a8a0c157228147d62bb91f4a2ff15cc2c982350e8539362f4917e85ef0be417b8e4c9b1316446c44ff18bce3fc2957c37703693c7e78f8668a46b48d495052ad807e0464745518ba55a22aa6c2c71b1b0a462a956c15715ed4aae733878b0dba386c23786690ab21372954c59d04fd4a9e2bf8eb6a5474a8c8be52a582ae46fa951ce670f1639b2945c89f251627ba950c5910cd14a2e2f3829b25154a4614d835b22da19449489292a0b3312461b816f02f630b482c8b92a53f158c2b385ba9edf3dbc36e529d8c46168c293529b82ea2eb294bc45f0b814a56346873ea3d30e4c8f4527f8c023f0a901cd9f14593f0e2f392029b3f2bbc7e192951b3e0dc448b927f15c64a64451527f8ee6367e577846d1602138c94a860b1f86179c94b891706da26f493f87851fe627cc6cf90b6a0030bd4800529988da182c2578f2aa52f11b43058fc306aa19943c18e0f1fde228a94aca7d0536182c7e183550bce228c5778ff188da3fc2949d16d1d854a463b8855b1b52398a947c2351d5d1b562d186d4a51b10847bb528b85ea0aee07c833705753a0e11a829b0c16179c23587570db2079418681731d0545262cd91489f4b182c2578fa4a51303ac09252518b2e4942943c6cb05714a1630092008ebf165c3af523382aa48cc33051d18bce4742941cdb51eed4a061d5838ea4ff0d948105201895e179c900527d867645f293dc22f22e549e60fa86d90d9e0bb204dc05b01363cc2889c58d222549de0f28e8d0e7d49d619f8db2a4a315f49284ff182ae3fc2784cf0906293f0e7e184e3145a179c577846d24de27cc17a8295114603e484986c905760d044b9526f869208ec2b290b69e57043c0aa8e4b1e56135a8e4c22f07ce47227e1caef14fa3f0c2368a2d16020d6c14d860b0bce49bc7f852738b2219a43c18e0f0dad3c8e2f38f229f8729f49128fc2a4e30874101526f82ae228a7e1c62509923f0c571526d86b20a6c236815924da13742ae8db11b153f0e516829b095e11ac30585e71a921d2c3a987110ec23f0c173862ea4db0a6c7a0526b9d6249a66988e00a4cf1204932c629057d498e2ff83491fb549862ba8686a4bf01ec0b44f459e8a198265dc4af19754676227919ca40711ac90152018ea61c043b09200a32b02041c985750e6e1bb435f8e71080a093c296843f23291aa60a98d910d52060a92ec6091d0541561af8593046a4152741c5e708d612bc3a98e82a4b734c426b46e58b26382a369c6e50da549663ab871d09a9495e2408ee709a949563c28e569fe33d043ab84dd0db23fc2929cdf72389494629c85baa3e70fac8f946278ca215548d444db88da03e42f3829702ae0cdc31384db0aba36c41894d6b9ad61e12927c57d0a1549361cb838ea4971644330451b8b16146a924c5791fa1491e3bd8faa9dff3bfc3294627852e179c38e8e1b0e0a1b2c24082bb0c4e1d2a7afc33f0ca51d7e30484af08d61c3439a848d1ebe1d7a6f4cde91fbd49166d48fe4a4870b142ef524187ae10ca91fc031005e0b7a360c58f03ea1b02705ce0b0eb948f629c8e609fbb15cc8de8fdca47742541d083d70b7148e670d875ca46f028467252359a623baa851c6d9214517462e887571cce428e3c290a2a46734c47ef5231836e06cc03a80a6a45f167471d522d87aa1282915c4a3094211c41da522984320a428f1c3eb23c5489e8b185c0a29345243c049e1852e2782912c6210ce1488e23e8d28a44342843bb521f86e219ca90ec1571ce9486e190856ca43314e42de52178dbe3f7a90ac44f07da106a7cac1e10bfa3e52370c07b0dc1484e81e906aa22b387c0a691149a6734cc7ef521186de3ca2849c60b2125483e2cf8524a41b0f641d0520b8bfa160c2885209806600c42884f2188da3c828e8c46b23a1481e2358fc29b2b18046ca52058b1a0fac3a1509b9ce20e4c84d4d958afa16f46ca850ca40712bc900c75f237746ec23f51ff8b3a0df28fed10b011536ce14d85ed08d636ca8fdc15902a6234a196c331065a0a741a9505f898e417a8ddc52d0722142a226c44d237547e614e919aa3ef186c2924265807200d413251f587ce1d0a70ec5770b2a38728f9c5950e8536ce30b8db28d73055c8e246a182d61202347c041008614aa0fbc1f70d721a82222c68f088947c618d8ca0a3df009c01584848113016404451ed81ea12028f5c5750a0541461f39050a3d311fc8f3c7090e95479636f8310a3c716343a2475f8bce1d7a8d8c5e723613f062358fc080df01bc0b451e182ae47028efc6ab02fd47760d181caa3b716a4219475f8c12)) (q (ReplayFast.packedGroup 6 0x478e3088a32a363183c714516f86be199a893c611246943362fd85ff16211bd630986f49bd337a484450819ce23a5432850178ef23dda7ffd19d09cd26362fd8601131a2c12730c611252126364c6860115ad2c1e2d9856c931b263435e86011611146e01d80390a35121e013802b090d26363008af10c0a38a430085ff160d260e8b78eb08ce30fac41d45a186e219c2292c983131a39842d090cd0a493fc6170887c9fa729fc53b8f2114e514d62fc85349f0715142e042418482100a29ac5990c3239aa022c0450a693db63ae87391e313d462f684b50c0a3db274bcdff1ffe199470d85cb1de539ae2be8545224a3b342a585b91cd6190a6cac72d1c063ebc3338e1b0b8a154c7a84d7782aa326250ec3df224d286660c818f191d20ee2c88e1088a715ec04086e8887b028471c843d08a60eda3b5c6050cc11d5636b80f908da1e4235bc2950bea1d5234fc4a1034a10d2134c69f1431076e10c81db04d207f234fce611439001634f86b700091da6091811d0c3a4202081c14502051a86152833081b320ec56f88ad01b22c547ca8a870c161a8407a80f913fa0a742ff82df05b607841798dbb16121da478c8f828ed31cc439b87691aed1a8656f8af908da179c06c8b151f2a2a1c3058e970e021c243b586a11aee424c4fe4d779c6e2be456f8d77157a47040a8901e9aef179c26f8d7716011a8641d80d9162a3e5454382f30d420a742ff82d903c236547c1cabd0b0e42da6cac7070e6e2b7c78c8d949d2f2b7c236883b0bce036458a8481090a12d458084df157a0e4c6cacdbb161120ee56f85e7115a036458a8f95150e182c19983490d4227f414a901d0d922be423687528d4b022c87c823f065d056e1be823a800f001c352815a906f16048cd8e73245d036606c88ac8a1b4a1c3bb450b889e166c722444984723e0a1e1c64d09cd03662f18ff1202e478c55e857701b22c3c4be83470ca21de43bb87370dda1afc39a83c308922c247388ade889302042be86010a7211221e1c0810a5a0f0c584857d0c021126285850d072207846d743c38a5a0204275883b106e14c429983c30a02100c202855d07ce093c56780c11cc23a5c5768adf05f246c21e1c67d15bd03664be91e3157a15dc80b84eb1f2a2a1c7f885e3107a20e441d88370c160d1c32887790e6e1bb435f8e65241e2b3c22b859b1b2a271c06c92151611036611c80810afa180491783e5080610041c883c31bb6142c0f081e90a5a09246bf8fd30182156c118822d01b2112428b86fb070219da90acf2315bd483e8f18abd068e2b7c2f185770ca21dc471b920ea3d711bc77551e38bc63e5454391e3202d3656115918d0e7e2c242968d94a3c725f41a3857923d6166c2ce8597159e271c587822b0ca22be48f18770a3d725f41a385790b02117c85885bf23d648041f68af9159e19443b88e370dae2b7a900c581245d47ae113852d12fa0d1c2bc8581138e0a4432887790e6e3994900873f0ad62c3c8618539072247ac58452018a5a1604732873f161e37742b68acf07ca1dba80bc97d202e2af42f18fc924022b3c2f18fc90ee238dc56f920f8dae2be2900c7770e6a1604580860b089e166c2dc852d1dba2b7a039c08b20fe45940398438a02f0fe432684e49fe327f435085e30c162be414a8adf068a407423686cc9f8b055c8674f959cda0b8456f44918b0212427c6c3e90e8536161b08d84854708f415141178096045a7bec57d24313d7e30792a09e3317c480b451b8c1a146a783c5ed1e0d3a0e2c092149ce317c473845058aea14126facdd300ca00f421a4db58bd23df26cfc5810b75344691880c7036d33de365873505723e543184c17845e2552491c29b24f23aaa471c33b12f92186491893f1b7a238a395c2351bea3aaa36cc017014d1af62e98e408d430bd44fe452f846a2182279c61f241d124622f85be84cf07d413343c7889e10ca187c66d1bb219c217bc1db04090b8695b82e108d611b457042e185ee0b842f3860b053636d47af8653067221b217bc2e1256e182c14d85e725061d5c3bb8f5f0c9e15bc44f928511490b867f885e70c160a6c3ab87550db21c743b18f8d0c5e0bd494582e1061e0bdc6cf92b1114a4b04578430f93f648044fa42f785c24a2c14d85e70c161d4c3808ff10eae1b647c6847f07221d543b1862b0a5a1af42cc90b1258617fc2bf8f1912ea16ec4528ab5045e0cec143824e85c3182c14d85e70eaa1d8c7f887570db21d4c7c6862b0a5a18bc17a870108fe4adc31284ff0a5e140474184c919ee0bdc4fb82e123a50bde7f8829b0bce182c3ab86d90ea63e343aa87630c561c0423f85010c4a4adc3178e83099233dc296928b0a5e367c248870b1f8a13fc95e83c723de1cac2ff85990afe377c2dd865d0b72344406a821f066610fc1728291061e13cc6a582730d420bdc0588c16a3d316648584e838a5e179c8f4852d0b3242c47b48ab68923182c14d85e70eaa1c2c7e288ab161a247c30f920f0746124473782e706e63a0c4e2528b8536179c30587530e023fc43ab86d90d923e3423f83910eaa1d8c315852d256e2bac94585ff1e322b948f4852f155e2b9c2cc857f0c3e39bc75185b90b76118413792289f1b4adc257889f12de0cec7c68eab12261b8c4dc52b18afa4ac2961cb070afa4a12960c1571fbd4afe7078e58a563) (ReplayFast.packedGroup 6 0x12c0278ebd09a539462cd8043007a0fb47284cb9979e32e40b88c56a17b16443b550a187d63842716ce391c59422629f91f69edf00c488f4f63852a0bd4850419d86d206727a8c48b191d203e407881300c93d2619d80811ede363a78cc0f917213c2614b91409e0f0fac72c8e879d0e26b276ec5f520353a9619b8d849cff0fa426c42618b1e098272ac55b049d391e2bc83470ca110961f591eb1df61092606c18b1819059e23792ab1e120c543c181669c8b11bc8e14df99c46381428c4def8c1e19a22e4c5c90ca126b630989ac924711ac30785d08c2b18544914d5588da3d8a202d1f30ef10c4611a831087ff10142aa83fe9aa70cf42bc822f0dba1dec0ab86510b920c4a685c22f24c109861ab8eab03ea3a941304cf5844607b2675d10b1dc5316612682df05b608847c74a419c6e073c26c84d70ab2172c33449ad8b1a37e215ec5f501f20af24cdc5cf0b960d7c6d28dee931b0d843344907a2da4a4c8bc865092030934018802f05b9114622890de9167093414e923f2179205e1268055006200bc029919e8e630b8447e472985c229d21e3c3ed078d1b5653c82e114511b4e17089ac8d13241c17089008c5306fc4504601950a0b8451a45ff8b3239122fdca8f23d62a522f0c1bf1139170e72d834c849b1af412645338c123952220c573088239c2298c4090b7114a62b4858100e23b8c8b54525867e22b2233c5b90b760354233450187d6494a279c6091e9109c60638271245112fe0d09142849b093478c848781b228da241c2e11445111e29683a309e50bee1b3899a85f339b452042f186be0d9450b42d58af20d941a38ec285972a647368a4e849b3c642ff898d0c0a09342c8928d0cc109361268f190bfe26342b88f070c0a17841658e6d1fa20d9455f8a77136e0fb490042cb944e093678c85ff131a15c478383f90c0a0aa42f0824d059619842c882d5240645fc8448f510eee1ca42778735017e18bc31581370a6214cc17d86d3088d0b5678c86050bfe0b2c33085930b2209347148f071166290c226899e8597263494685fe849b09342ff8f190c0a38a44c692910ba60b2c330878515e61d7c57042cb91663c1c1658f190bfe181471485910b260b52165c24d1e3217fc302898d0ae23c1c1fc85e1240645fc8448f510eee1dc47e8872909de1c143868735039e02fc2438edd0c5e1984298853305f20b9c2c89207102e39fa126cf190bfe181471485e1131a15c478383f9049a480c8bf90891ea21ddc3b8872909de1c1439a81cf017e121c76e862f0cc214c429982f90b22207c73f424d849a0b2c4598f191cda17fc3028e290bc226342b88fd106ca29ec8da89ba849b22cc7838f190bfe1814714824d0ec2073c3308e2b0b220b56561844d1375093678c85ff0c0a38a42f0898d252215c430085d30c5218ac317852d049a0e448659219021a0b542c983651c56170c3c3878506661cdc38286cf0a0e078416b80f50906173c17881f30a522bca16acaf30daa26ea126cf19131a14cc298852d0bfe15c430285e11aaa14041268cf505aa316423d924a849b00ac7838f190bfe181471488b3103e0be41fc8187097e1a242928731018202ec126452580563c642ff86051c5222cc40f82f909d6061c41380b7049b3c642ff86051c52263494885710bf6174c7bb87790ee21afc0e786610ab6164412685248d1313ac34486b10df6071422587319ac613ec66e46299e3217fc4c685710c0a18042fd85e10baa174c255849f219633ac31492830a06354c3988e47039e342c1728664a50715c423b924ba5060b8c7e84ceb9e3226342f0862d1a4e11f42808c4105aa33aa7b2ce371ec938be2648d668bff17fc78c8a351cda2a1457b8add1e0e22cc3029029159a453467287810a1608e471750298dae3e46698924a9e0f17fc7838a351e323c1c3028f911c5228aa7c8ca271e0f3c647368f0714ee40a478388b3131a175c5568ad31f2237fc0a88e2b233626da814d0291e0f3c64302898d0bfe17542e98f0715762bdc7908f571c1612ac575858b0b22127c58683b115993c1e78c898d0c0a38a42b88ab11e0e1de43b886ed039e19842ac89711ca6228251fce6d147d45fe25a9202a02f15d43b748b3a2fe17fc48f92b1202e4adc3c18e0f1fbe1b5c3ae917f0c0217fc0aa88bd233a22ca95bd17f0bfe247c7fa8a34a56345fc2ff8af6a5234a3472b517f931a4a348bf528b86d20d94429520f86ce28aa8bfd0171e3218147148a2b1fea24524d0c367134126a62c8859313510f9e1f3917ea19b0a1c24850178bfe2b7480b8910a05317fc56e50179e3218144c685e10ae23f441b38a269c07055c70146ef8ae24222220c6ef08813d56256902886230d741884f198bf61af45898f191eaa18042fd919d15953d56907898d1eaa433278cc5fb15b6263486690170bf63c6455c528793460d6c4d74f198bf61cdc4c68f1907261bb486685710bc225e41209287115109062ae8240a50f0d1c8ca4e5d8cce19942ad8e5ca3e708d48f952859e3a1b5a6e2c33f1b8949b630b926ca4f315442e05215872211ac90a448588da0e4c24252198baa174c2545215895a11fa72fc59107ce397a022c3e908da15cc1c98f6d0eba3c8438f871d0e6e1bb43a187051ce2100c1fe858b090a083c1e580bb026a01126d8c29b1b62398a907c5fb15e9)))) (q (q (ReplayFast.packedGroup 6 0xb8c051829d102e015400681fd005a1f1c3e187970fc61ec475d800f105202040fa8b83174a063c5ca42b184560cec12786831d5507fe2b5841a80af1f34121883900aa014c316830905c601440068057088a17bc3e3882d0a1e14b415888250fba203c0ff88290fc6181c0178033052a0bd494a81f519fe11ec61e42b1905a143c29682b10fc60d3479d8e4c8a1f143c412881505c6003402a8513100a20a2289c2e30f8e003402a851303fe200240ac2e30f8e003402a861f03fe20a4400c7e305ea2002287c0310066143a222c445106520160fe8ea28c5b111441980331d3e2094007805300a2015402b862d101d003e222800f100920060fa8ce085630ac440a444590023da440e8801088a015402b8ebd0aa1207617190430fb62002130c23504c120262f98fe29003090c41c47ff83ea26b23f9cd4f18211f6e2bf85990b751e3e1f58df70dad17461af823524390ace1268d9c8487174441987f30f86014c017802d006201543c783330486091c3f787fd17161f3418482b3175d1e3e3e187db0b261e3c3ff87cc8f1f11143c788248fe71f0c40083330fe611143f787fd10120b8c029802f0062015482188250612078c67382b318710ac6017803105620acc61d4815805e00c467682b71885202640083330fe61fbc3e648018ba220cc40087c3088a0b8c01890430f9a20940f18ce890031f6c3e185930fe61ffe3f783490fee49ec3f147fd8afe1fee2fb865c8fe7174441945318a62119a3f7c57f1fd11fb607c91d08fd7165c84445d18ba2213a3f4c5ed25091f762be87dc8ba317443f1462d8c5a1f0a3eec03100664ae23edc2e30f8d1f6614a8e8e8faf17b42bb8f1d0eb918b61c9862c8f273fac3b88da9039e0d8472e400f8b02003a171c7f30fc6213c17188330ba31844714881c85c71f0c3c982e31d8e1fdc2e8833b0f2d174617187930fc63b1c3fb829b0fe60d6c42787d90c221f0c2e8927b124611b42c888150fae3b2c40447d98be217b4412844510651f5e3f9858b10951f562ed824d0afe14fc9628eec8fa7073c364479385c600cc3e6878f1d3e20923c7c7ef0f8518b66c38e951af914362bd8e5288ef0a1c33f43438c3614fc32042e38fe61f7441685e30f8618b417187e91cda1fec61987d71b0e0d0c0f182f5052a1432171c2e30fe61f7441686051c521faa171c7c30fba014c028805500ae0b8c3c782e318661f743e18347105a1fcc736879285c71fcc3ee882d0c0a18b473685e3069a1ddc23b82e30eae11b43e98c330ff91f4e3ee882d0fe618143e187db0f990b8e41682f30c5a1f743f9834d0eee1c143bc87370c0a1f0c3ed85790bc600b401985cf05260b8c4808ec30b221f54741909b0fa511de416862d0fba1fcc1a687770e6a18143e187db0bc618bc23b8757052611e44808e290fb111e60298055060d11de029802f0066015423c8477060e30fa3edcd8706860bd414a92208c5b1f0c3f987dd105a181442487770ffe18b442387ed10021f6a316c0310066143c42487770e6a1f7441685e30fe61814296862d1e221f343ffc82d006200cc61987ff0afa376a3ffc8470fda0b843ff48498fba1f0c2bc882d0bc6194419992bb0fba20b42f187c30af21944029805100aa015c3c7480186863d8a287c57d0a1d1f763e1883325921f743f7c1e300a60144017803100aa015c407879701f230ea3eec7f3259621243ee85f125760d241998801045e213423687ef1b6318446d852cba5964aec3e652cba5961f341a487f6a5971fcc73687e2a59311144124f1185ea1f8a15cc2f5052a0ae2619c29d102d14462be8510975330cc5d48171192d31a60ca8c6e97e3324c5f88c688fe71fcc7888838a1a3434426b52c78c3243ca962c2c10cb93b1e1a48ec68fe71fcc4165283874a37aa3f9c7f3109e1fdc17087e2909f014c028805500ae203a3f9ce490fe6036442752098af24a0a392c5f10e4944161c98d7c888b17f490443cf808200f42b5856705090216042841f08890e0e1e7838287a30574152919a876b03241e8842d220a0ed2144c3cb05114b0e4e392c186c2269a6a8d02d049a03920e0c189025607026a7cd51083e353a0b3c6110536059a0fbc1f7022144260639108a57b230446283a5116d37861148de09c4b15c42f58e24a56f012c0e852b18bd63d9a8a8c4fb22a1129601f804309494aae1ee90faa1fb43f46e65155882a4592041c14522a901a603480b9010544261399108a3bb052c8ee5293818a375234bc0db0d2d4a461ad89a6a51b2bc40f18970a3f7031414151d7a3f6475c42f5283845e3aba930c14d09ee039a929c21d0401492e0308063060148fe0a5830100b641aa8f9d1f3160148a6245868aa4330b2486d5207890e2c4a292ca870a4a2c52840c5f121012c965438357146d2c6651e8b19164a0b8454651f7819a443c6e651f3837e2482840c5712101410e02a805105210a2e10880bd0515085610a9042a38704fc0e5519f89ee07325abcb5715f9403625e900ca2f315942b485ba9fb7093491f8fda96af480c5ab516d87d20fac55545018b1a14028b5c0d1238d39f61ee8e7c848b33e468e824517a9456e1a9832aa25315848ad478f86860d1c3c743db87b644a285ac6050bce45fc7b290b49ef311bc7bc51438a9a153c032514192ca0204445511f9ac6357420f8c1889a7) (q (ReplayFast.packedGroup 6 0x8dc3fe804484d3055c6c742378f1240447188a32808b1e2480880450ef619943338e310b8a154c3278a6c808b1e243bd823704d2148c71a86650cce17142a9864f0089148e3c4900884d31e2471842378f1238c43c486670f121dec2a982371ffa199211bc7891c4629aa006c4eb001a138a022ca5b1d962922006c46d0f1219942e286670ab2135438e870523de183c7188e35001a08dc80887fd008a40445344045808a1fc40ab888483b7186c29f8eb51b0e351a006c00d083a0ccc3c490111c461b7472e86651c62183c0ed82691501076e27584e107da48042c284e0801b1dec1998feb0f12404471186dd1cba38d433286671c62183c2c9852303b62914808800d1bb6272a0edca8103b62a42291c4eb09c508de27584e30f12268c3bd83331fd61734291823709d6138432d85a31442377418c8321196528864d185cd0a4613ac27087890ef60ccc7f582370b4640446ed8e351595168e3c48e231c6a2b242c2c50b0f02089c14880c719c908de27584e1047245340068e231c6a2b22006c4eb09c208dc2c0800c846f404427585a3047238d43328e310c06183c3478a6d0cb20d246d784e107e230cc1f7914d0b0a177c11b802308e62cea291c7892022388c5408e350cca38c43078269943e076e29f8268801b168c3f5853f1d76003475a850b0a62076c29149a38b9a1e248088df714821c0423690111c6a19943338e310b8a183c2a991ef1bd2011451087f18ffa287a022c5930ab613ac27189a304721ff42bf8a4714b21fc46ee923d1476011453249a38ffa268a6fbc4eb1bee1ff42714df78f1229a67118e3114d117363c486dd0b9a1e2433342bb8e021b242fa80f90576423c2404507856e0abc8de85069beb47948e2479782ae1e5a6edc57f214936be2cb857f0ad9365e22d90de812f365c04b4d87844e086475148319dea055c8b8482b8af61afc37680811b5d0e3e1f7838e901b1d242fa880c903715142dc480d88d6479a3cac3e91c210096012879510351f0630e84bd1d991e563ca87c1101a17b47ac8d868f8315e43e047958f2a0d1c3e048038c3219123fac3711c651f2e29686f4804b20c441587c109be009401387fd066620344018795103615ec353802b02ae17d43fa83490f95374e2bd90148057009401590151e5e361a6e4c1c7039201926e2c74f1c0a3b8237cc58b074a1be26bcc10f1af236e26cec545085d08761b2821c9b0f11b48f74d7d804a00ac8e546f18c260e942c683eb08de1bc42114009801239f26a8c009228514d60048534906f002441b4d4f801237d267fc009255933ce0049262875f00241d74cf180123a2a674c0091cf51476004851c99cf00247e74ce1801240fa645c009201531ae0048ed6987f002476c4c3d8012381a61dc0091b9130e60048e888e6700243994c33801239ca1fac00907e930560048e0c982300246e940238012008a032c00900c92ebe2c9884e8567460c0d18baf018a034460886190c362e541bc837d064e0c6c1598dcb04fd30460d18c11063639041bc4c11975e034406980c503462e54608837d06f20c9c159827f1bbe3df46e54c1183462e543364baf9d7a068c5d7837923ba20ca5d7c24d0346375418d81cd0396131c6788644974b012c0e5421d83ea08725cac59923fd2e2e943836506be287a5c1c07d07ed08764d68e051ebd080e1018f97043a192250ecf0509ad266e0e38cf2931b00241ee8e6893073bc40cd819318e1248e27590b48b87055c6e241c18b86418a06fc0df0381240614e8fda8483155c12042cba4060b2a427c60f1305205630b8814909b0da4960484b8b26266a424c5911319211e2f38fc088a30fb422844858be2121237ac58d0de918561ab8614857717d415d40fb81ba03ea213c0c9084d20e62389280906709347c5482d849a3e0216cc24d05b10b7e12682de85b7093416d4829806e323a413c1a1218120960a381490c9120762f89194902f093482946a986761aa240ac46f1e5508de11b9096901f0934855480586d23d6a15dc297057520062fa901c8fef17a484947e38bd23fca3eec24d21151f3600483e1044e3a223e3c211104d1f0e1c3912c8f6333746a68193183111ee23d8347068a25623cbc33f1dfd1d262fa902a8623054c188473d8ac2158c21b47398326066c63546a3827204dc317469d9912107c6454683812638fa316c75d0e7239c2303cef51df61d222e1c0090b3a372c30d90c91bbe09347354417829243ec20b861d0995105e0a4841681f705cc07d431f86a20d4c18f82dd849a0b7228bc46f2469144e2a18eb280d3091c0ba80688a1f002450e447ba06a21b2213c42d01490dae21385b482230444351836a88f30e9482544458a2e1cf42114389801217643208c1504523dc2184c0a10b520db47a142e382923542141c8fd120a0b84488424381a60a0a02bc0091ce638ea02ac1410ed20934180405383563cda028c24d05420b7a019c00900ca39ec11386428063002406a851d1cf6190a017c57d0a8a4582016c3890d39003e2f68f1d235100362c0859708ba15042dc40098012015c17187c70fee00340078478801b1f8c222800d005e00c416b83330b863aaa007c2431d7d003602b8031006600346ed8824801b15f44124009848620e402b829d102e0024005c3710e310026029800b023a015c02881cb0012) (ReplayFast.packedGroup 6 0xb7216bc2d705b5296e86382a517b90b5e52d82d68c03180456e4d6581e21b841b881629abf013c02584ca9ab30ba400047318e62247201ac037006933f60318cfc853f0a7c16e4d4f80ba01642674cfd80be133a1ecc3d9070e44fa63dc227115d31e645490e510d90cde19b83451509317e078831b24bd2f6e1b881b682672f6c09943d387a60ee2626d121036d307e60f8978985f0d8474d4c1f92ba3e544b243358d8a0cd44bd42eb98f6347c1758cfc983b050c89041d9843e07642ef403b8b06431201ac03b006904ce0998c1d025a30ba43fc19118990f061e0887e97e316945f3c439076f10d41f983b6807300dc01c487f97e221fc5f3819b18bd2fce0c4819119612f6e0988c1e97030c5c2ef4039807600e463c42198082086403249839306303c66a818f190d04ce09981310252319a457c03d1cd10f0643f88af032606445ed40b7816e35941e08d58816f0f2c1de8d5e816302c45c080b6974f353c5f94b81817602d45c040b7974e02bc5f940b1816e02fc0588b849a9f1ce46674c1f826e04ac60f4d0986e606da649c03d01860192648c90506b62482618c21f044a0b72610cacd161a1bd457b4bd7986230840c78bd698d3027c06b4be183ba372c16f4035806a2f8260dcc91031e306a61dc2f1138d2fde1ad835f133d2fa60d58fbc97bf08640fe4bdd9f5a008a491c60f1af123fe2598fa291d711b449142fb85f623fc1b288ea85f70da417d428988da0a2246acfd50ed522de0409014915f3184649818f17d121fe43f8199031a065c5ee487f97e2062c0c48bde80030964000486782da05ac5c9486383122f8a3eac88b10ae05644504743993231a45fb452f91e227cc0df886c858b36b470f40a5a39e177a04ac873012a3a8c2ed80a51c821d0a161c2e1116d02962eb857f0cba0b0419984df05863a8c75f829f053a176c14987d5005e191479e86430a5a494c72080a50a5e21ac1bb830d1a121b6c0fa8737058902962a784f709ea0a8482f84c71d7e0a742ce925f20de0a3c6cc8c3b1822443c6a78379014a338c3cd42c591aa22bc73888c4812b0b1404a82c31d463afc14f82a10bb60a4c2eb87fd0faa00bc19982c10c8614b4439879910ca215c45088a7114a08bc2ba830d0db63994902873f113621ac2cd83f5014213842278438858b0254751829310ca1ff41178333113a38c445040958bb63a8c04a8e411df502562eb857f0cba0ccc7518ebf0cbe02547ca92a310cd02562eb865d06660a4c431887f045e0c34733878b012a21f2161c8730bb6177416182c51dae36ec6ed4ed791523b5c7514efb91123e5446e4ef18b8a3d1276cc57f0cb91d0e7ca88a88b8f15e411583eb0b2a1d0c38f87791dd6171c7e44ebf853a3afc4454ed785c2227275fcebf0bb63b5c439835721e621aa76bc87306b622b2090c121035d3b1e1ac88889d7f3a8c759c85706b221ca751c29d11153a562378f2d23d5172619e822f0af217241864e8f897a13f2745c1c9052139de2fa90128b47186c2d146679d1611b473b8feb0f061dc43338e3720053a2e1b38feb0ee238dc8c888729d1309349214e7d9f6e38aa004c03d001131a60c58c688e97078c7ee47098e121d2a73dc46b0c2e3efa437c5f10bea21ba739c1570626255e36f8eb08e131c243a4495392ae254a0eec1dd040132b60ab90d09217475c4854c9d994230ac15a8c9c94af1844306860f14ad2e6e6548cad07f62e6a4a9c95312cd39ae8cb8d4e9cd3031c0324bb197222ee415a8bb0906308bc4184e5d8c1a3c9a729c23522e538fe39384f09c770a543088f449c63056490b8fe49c1b31740b58cdc9c0f06fc7f0815523be1c8a366c6cd057938161c1924107411f1e09b87c69b3717c46cd91c0854f03c42ef82a702d137de77c84e09bdb08bc6f64de982fa05ec61a4ddda0da358a6c5c29b045e362a6edc5db053e33d47764d9586ca21aa5accbbf188e05dc6654a6b87261c7c38e86ed0e0a40540be8484932b386c7ef495b86762d62477c61d245a1902473c8e7132a0da447748e786ca0d9c473495392a60d944ad495794d6255a176c61105d9195e2ba86569a67055c1444cefa21e44640b44c4580c6017c2654bad8b2219a47af8e230c22295a5acc22f0af6157a536c1550d4d09e613c84290ad9255e4b1835712ad29ae1af835b12a11d562fa875494d333bc68f82b5188929961b081591b29296e14f81ec9493355438e46278bda189a523c45709f929162fb8ef8948301641804a3b82f22eb2152c2a502ba0caa510d17f1a65182e17a860b0c5d28761a080f901021a9a3c8c0f90f211c9625787249427377c34a8dca9413088c11482dc8e7b116c147809f0e7a16fa4d1c57721223bd23f8ce9f16111a8e7b287708d2b14e4927468f9412284c2fa8b588cf315fc2cc85b8822b00dc08a83bf0cf118ae05f862f0c561a8c7bd45c58ab24962178c2f125222662144cf5d0019084e91c800c83ef17142e58a1c812b003433286671c364012002c62d1ec23c82001c2130511000610380050d2a0254000800303ed193e1b88f928bf311bc78383a505d6124a2e6c1b3209e06c2291c35f20410c5610f82d8846f17e432140458536055c18a400d808a08dc291865b001a186c2cb85a2801b00343c48e2315b1168e2fb853f1d6a42ec3478eed0c820f740a780308a47))) (q (q (ReplayFast.packedGroup 6 0x167491a836913791d0e236892911ee216c77585f50f21119e3c084ab08ce1d0c44d8e0713d51d0e36b8e1b001a0d541b48f071e09119e255846710ae1d5447846678c3a026c10984410cce0ccc48a8af71fd61dc40e78ff51455199e30e809b0426110419987430cce1d346598ecb0f022c344268aba8e9b1b5c70d87891f8e28d23a1c91f0e86194c3c08cb288832b7c199844105c60d2427081cd0f022c043a6894711a6284431480f918691d36255874d0ea622fc7038a028ea712ac77d474d90be23ec3aa892e8883110457c465787223a7a220c4ab162a195c2f687e91d7e15c41c887f08427026c1998d73042611042bf8eb50e9a2a645a789350efe2d523a6c7530afe3ad4199891114ee1dfc56c444188822a5c4998b510e9a230a220c91114ee299456e42139ae6026c19982130afe11045778eb5122e29f457d877f8b163972220c09b08821d4e0b28a7b122a0734450862902a63262220c09b1ae6084c26184c108da0ccc220846709c21e0453a889b06c234ca233c57f121e1ed43bf44418afe107436b871f0e46386c733800d0ea61c6c1ae87f90b3a367c23391250a5a11023a9c591120a1ed41af88e90b3a367c47091c91219084e1098aef06662bfc333891684270ccc109891514f61e4c57b421386661f5c65987810e86199c3a9821315751d0e3a1890c99672b34333890e8faf1b5c70d877b001a3fac3a9c91f06c22a123a2c59d06f5195e58a8af9159e1f5c3c08abc8137026c261861d19661d4c78584e10f022afc1a484e1066616442bf8ecf0bee289c569881313da25b456b83eb1b3e0a542ba86570e8a167411589b69e173c2c5138ad3157e2b7433f8781136e2ab41b28e96940b17bc5024f0b86663ab6569865315b91d4e659809b0986187419984ab09c615fc2fb834909c23b3c3c08ead13d628945618ac712d617d414a861108da1d4c32b4ead9d5a28b457789f30c221b5c14a8a489d5b15fc7678eb50bee3c2c4108af3145627c44b88af11b3e0a5432b859d039e3ab44dd4f0b87d61b5c38f8e1b001a0d547838f0506ca257480b8a2e9e0f167490083cf1b3d3c164358755132d32ce56f8cb309c21e045674cb3813612ac65983491df53bfe80d88889df722b457c875513f932ce1998cb29da306dc18d81b099672c5457c8cb312f9367e2bf8d9e909b162c4264ec3881216fa6ffcdff1cad3a4e20c85be880b0d342b884048d330bf4032409b89860ccc6b984e30afe026c53b8eb515b2183444e881309c22b4c6d089b70b3a367a04dc4e31ae6026c2bf8eb515f6183453e84e115de1e042368ac50d3248d2705c0f90d5d1106539844114fd026e2718d7309c21e0404d889b14ea382c11bc35b1449026e2bf85911d6a130c30e83330696026c7688ec3005e3a7c74982369da32bcc4b88a2b0c1a45f41ad8da49d87164436b83eb1c3600341ad895d1a1628ba04dceb50ff229ec50b846d0c2248d41aa82f10b3a026c7614d739ae62a1a3bfc59b0efe3b0e6a885ba9ae722b41998af909c2055c3c08acf1f8a25f4391822f146e399c6b94e15807e06c2329ce131c2a194a749c63f070e3f32393cf650e4d381e07c8e069b3f367c2df84611aa135e62b8897490030a544004cb38af21fa2643ced104a530ee87f8b00854f06dc0da84971fae0a9a1d5c03d1af109de1d5802284eb09dc3ba425b84d609d42b640318c3a130c01842579d26095c12d8bfc978f313c5e381711965303e6078c87032a32ca592c2f1164a30ea705cabf14ea2b0c5628acf02ae0a22165c61d09c60b2c32d841a9b2f0fb47684bc994321ed23dfd07f1dbe06e23decbc902ee31423b6c76d0869146e3df851b0f79286650c8cdc9b17178c7614cf995fa0ef69018ad4810b0ef40424cf786b2362a03ec07d02d11cf62cd8d968b4715fc2d141c18b3a1cf2020c0410381330e1f7924c878f166c1e34b8b8bb20b8a41cc61d20190fce1f98838888b160c67b403187ba00c2060c58d0889021605d8084800703040014b579fae0592426c60d1c150d76961884d06ba2a1a3b4c4c30ed112a687a81b0859743dc865847109510ad662e82b51a5d044e57e82cb16ad025e04b811294df12740db400199862fe40598000856b0ad467c49db9716276c554835714dd276e5c589da9dd3259c7ca89628d671acc0e24bcda2ce06c205ac0b5015e2f3276bc2d703e13ae666e8cbf0312323a6edd11f121d351e6328f0b0ee909e613c875a99bf337c0a782da99bf0b6c79c82de8b430dc42d086730bb63fea1c3c24d0c7e0bf416383d91a8d08de7448387046d219e75c88671bb630b211bd0f720ba08da66cc1ad1e49333e0bc8b9299830c6c1a54c71831e215a62bd0830361306e19d833f12f52f3e8bd8ccc8d8b306c66f43358d8a0cd44fd400199862fe442c8c71000233025e1cbc3199d181e3038a7290bb33645e7817718ad21666648c7105d2330242ac38708e9214e42e885910a60b8442a4ebf8dae11b47744e9b82d605e46534e6987da4562718c17102e62f026edc17717453196139877490c7033401947439222247c3eb8914831f1d0c4318bef031e31926a3c5df0c860b046a348638316218a6bcc0c70065312e196835097872f0c0bb8c4a9ab327944f689df05c227e21f8c12d1ab107fe2b281fe80ff0fc403f46a5853a1a925eecdcb03ba) (ReplayFast.packedGroup 6 0xbb23dcc0f924b9154e5a9855313ad1e567418765078d044e0898ebd19f111de23784771dd5154e1ab8db289bb176c32241138226228a23bce1b248d044e0898b00879f15140178b4f0c91044e08983cf08ee154c2c083cf125e044c14e87b90f2a08e48cd914d09b91e564de8593149d154e1e7811309ca0d248da89d088ef0d2442643cf8226154c2bf84770f2a08e41b69201229a0f3c41b84dd82a22b8c56290b309b91e564f989bd15c6164c5314477822611dc4e8455b81022f5223bc9f315c625cc3ca8aef1566183c23783410ab616447b28ac50d7611da4e8c9bd0b261e52426c7fd19f1154e089835309ca154c1e8836d2402431c1e78c148aa72bfc4268ae30c1e27443b886551f56154c50749d18c1e073c330859313a211bc7b24a7d9aaa1e12224c3ed089111de23b824e94c72bbc2378ad5145a17d471d44dd95de11bc26e83e507d611245624a4f95de38f457f4a058bde3d9a089c11319f22e043fe40c1874a03024f0ce8d1359262e23789079e823ac2323c1571ce6156c93543f5852e17a47a042ed82ae39120b3c3eb0181044e53e811316f2298c1ad816682272c0419f83f5120e044c5f685ed149e2d542c5898a8227044c126892f067e3aec29f861b03e6191c61d82f3145a0a6c85182ec920f24bc19f8c3b140a39844f0890697db3984516468d88d61a324c5d27b131528162f68a049477178c85790188e8708e414846ff8e8616fa1facbed099107ee0fd83f482fb05f451d4537879614dc37f844a9817489c2dc4bf9989233340b58ca68f2b2bbc57187951565283e71e8a0e97db228c5f682c509c6357c6d68c4517f215fc148859d1b32050c265898d21ad2fe65f682c522ae2fd688d87528e5f1cbc0d84bed91462fb45fa8633058a2fd41f084cb028606c4171907f10cd2fd66228dad058a2fcc89d85c097e7383465f4bed9146446c1628dad1dbe1d4a5f5cb7116b12e061998ae316022bbc53e8c3b0e412dc66f48ccf17552db662681b487e3008489140b381660fc25b2c5630ace16e2532c5db0c850a061408e42831329940c48cd296a315fc8224b4f844207aa54bcddd19b90d761ae8c0e8a7714ec74146918a92151c032440b83ae461207dca9701f633421ebc3d70d8d03ee54b8c9703322fd2079d07b064608fc079802280d334745ea8c5d1a8234bc07d869100d10ede1db840b22b90ede2cd843922ba14fc1db4a658312299257dc35d05e22482552caa5031a3032552ccb103262fb20c4c18917e6318a54ccc9b17f2066466a4189831a06246424a97952e32bc0c58c0a952f06340c98bea832335340c88c8e88170f5421a416796e22d945528a6302ae059a0f7c3a1073e018c0f7413b825e04ea067c0cf0816459209dc13b18cd04ae09b812b18f9102e7b9840a94cb32640cb8c6e81bf02fc06f4a5590d64a2c52a496394ae1982472c8e512c60d644b34a5d969a29741708b6c825b04b46364a5590be0d8c4444a038af235e249ac56504fd24be307861114a924a64ba839312d112d643f8ad1096a2ba247dd0392076256247bca7b1dea29ca36acae90daa2b4243fc4b3095a2b6a42dc35b10e5213657f88a3068a27ca34cc2ff0d31204e23d88ab12f60d044fd47f18fe2306c4b2834715091fc64458865067a22aa3f4c2ff05fa11723ebcd510c811176230845d00c91eee03091448f732bfc4b9834711451eb67098f668f273a140b38a348f23184451446298c5223723c6c5630ace16fa04dc59b089e026c3c0477f94c23e5455147698192102490080a68ea731745ea817719b91d366328efd0b7d1ace65f8bd502e23172145d20714f628ac7368af4817b0a2c05e86b28e87165c33346298c522322333c3d924f118a644b82e1111114562368ef0898335746b485151a25110643f8c2287b30f841ee85c0878318142f48ff505ea3e9a165ca2505ea27aa153c5811d25026e8a3843680fb00f40218434806301f427184e10136130c30e84c10bee0eac85f857f06920a9c1659157231231d47eb91ab187a45a4018807b083616b41ec42cb80fa138c2fb861d0692026c85f84c309820eac153876909c21104255818f0782187403e84e30bee13847208349013642fc26184c107560a9c3b48033051e0b2c2ee8c3f06fa0cc2165c4c309c613042fb861d0136218c018857f00fa0d242ef8ecf18660b2a153ced1054e125c5c043c187821ee2233c46d24ad11068a68e51063a30fa03ecebd00f90f063c687ad0f6e1d543dd438782ae37d203ec07d0136138c93085f702ca1da41e085f70ed2130c30e84c107560e1c0c78440870f0eac48a8821070d110642b8157197d0f06261861d09820eac3fc8033051e0dec1e08904870f00cc1e0828f06f501f604d84e324c2130c30e84c10bee0eac2bf807d0b3a0a3414786e11c2a019203ec09b24c2130c30e84c10bee0eac2bf8377036a455c07886e100fa0d2c27085ad0b5e106c1c38eec84270a3414780648137026c30e8e40833b0dc4912409b8136130c30e82130882119c31484e10f022b4c56a857f1d6a2444409889d15b22afc6cf81bf02aa18342ce819d136d18a6569833315ba3ab455f8ecb0f022b646ff8aac88cf1874261809b042611041998667069213840e6846715de24543148cdc88cf1e04255846d08ce1d0c2bf8eb510462bec5628d9f0c1a)) (q (ReplayFast.packedGroup 6 0x137c34a8a8d1eae2a9a1fac6ed09be1ff4546833307ea2a9c74f802f07220784415896687eb14344b342f98dae386c3c490bc85db17f46dd8ff90a2109a60898091046e29ec53c84df04d220ec53a426987d60fa45444237812208dc37182f905da0fd40ab86b90e46399c2bf8e411c66174c1aa865d04d20ccc1c38fa1046a25421facebd06be28aa176cad302ae15fc7208e330ba60d5432e833307ea3e8436e8e1b05da2b421fac3eb133a293411a917485f32afc75e82f886bf0b8457a42f9944a0b845654267967a0b8452142378122044c11b9207046e099c26f88e305f22b7c57c815712fa2af42ce85a3045e15ec2808b0e85f32cfc59a8b17130e055c1178a4b0536476211bc23706be0be42c884df15c225bc4ad8aae86bf0d7c11b860f07ea164426d846b09be0a2c91a835b1446256c60f44db8b22137c5698aad12b625b21fac237049a0aa451f857f09be1974199896b15862b2c555822f02ae3ac45f6871d0e0a1cd45984237846e0fd426d8ae10d721c8c733896f24fa28a226dc59109be136c0ab86b9109e1c7c1ad8a232392257226dc4df156225c42bd833b045e079472f43f589b62b447af8a4f15a508de3fe8333158208dc3908ac286bf17242af85c907ea0d7c5688ae108da1ae470d87890ba242f450645d187ce0a5c2fa8f4087eb17246ac85c9052e0fd42fa828b0c1e055c4c543f58c1e2afc56983f515b517261a587fc8b2b0d3455c455f94ba157c4fe87b91625157e5058b5f16a607fc59a455383c61b321afcb2914022cec1af8b3689b70d6c5134483957e27ac4b58aab1b7a2b1a1f3c6050c222962133c267138e26d42c8848284cf099c26f8235159e16544718abd0abe15ec4be426789be099a1afc60509b5099e2a98333067636ec4b5826712de0d7c307846b1ebe48d43c38ab107ce2bc2133c7fd04cd154e2a985d106be08d47af87210f06360c731835f1ebe1e1c2c98a3923922582133c35f1696099c4c48157109648d2133c35f1656099c594455f8abe2be22a9cc0d1581120e4dd89b515c626e20ffc60907e902460ff8a85090602446df85528b8733345e0816d194d05f682c817d16b1148e12685228aa707fc300448383fe462c58a879315d5099e0ab8bae83ff044c048826708ae3da427383c719ca45343b2907f03fd0d362418aac84cf099c543834d04cf024408985530b8614dc13345c388ae166c1338d9d0a4a29cc1a8807306ee0bc43f88bbd236e3812133c26714f1154e04881130aa60bc41bb833f1b45154e29b8b7905163de44de835b146514de22b80a1225201f44cd83b708aa084a292c59b08a2160422b807d1336421c285434d8122044c1a68aec8a471a64322434d8a4a28dc1a689c7089a2af480387711c6e2b7c8f08af8869b0d5c93a8ade84cf29ec7bc8a828123044c0488ebd0c0239043018f690dc63af42cc834d14f20cfc4dc8a2915ce14dc19f8ac11372099c5ba8aae869b38cc1aa8f690dc63af42cc852313a211bc19f8157069a0fac2e185571ce90d3619f89b5144a2b241a68537a19a0982291ca7b067e2b0c0fac9bb14562bcc0fa89e11d55099e5198ab90aee099a1a6c33f136a28945658aab046a0a6c2f1884c8123044c048834d162a2a1457b8aeb159a42cc176434d8b3a148c29b8aa3153e2a4c8f5871f1c361bb43bd8525069a2bfc5538aa90afa151474f90b10b720e44546843f229514de53d8a790ce229d2291c5230a6e2be4291c33f0a46055c2a98c0f14510be617c8b3a8aa70cfc0ab87211d620d6c70d8d5312b9148e5618ae103ca3d7c3c1867b1b0617244b841e586b628aa048c09103ca2a1212ec46f0c1e48d41d2846f15663bca0f2c09104ba27745b78b4916ee0bb40ab87231cce0794538425d84ba2bac3078acd05da386c3c48523138909765b189d50c1e283c2914091812209742a98aa3153e2a4c554852515fd154e53d8553153a18147148a948aa726a47bc90a11521140e4d6825f1fb1097612e85030a6f2bb43be8ace8a0709743bf44238dfa140a12ec33f04ba194c2118b3b1392178c11a835f0f2d108e19f860f1ef236844e5425d95860cfc5c08af4812318942a9862713622a8c54f8a930b2a0fac8f5871f1c361bcc732877b0a4a0d345538e9f1e8e1fac54083a50e9e26b47ec84230416097404891f50a6d189e2a98a790aa626a44eb45538f222bb431385530efb0bb470d8d5312f9154e19f855314c1189e59f89cd02ae189c0f28a4a8c4f055c19f86dd1cce386c3be862716691e4619f8b4f158216444e78791067e36844dc49cf939e394c5294b4f982a2fdc5a74c15867e0bc43904c0f85360d6c6e045d195c226e456883eb08da1742606c60f158636844da4bed87262074383884696cf42045b34b79945239b45744b31958e2de44f54a3f947e2cc25c0d0bd084240625bcc57d24fd1ee614b87b896eb178c70e4b45a1022d12300c601162127465408a1714ea269c4e88b5583ea3a1a133cacb13862c2c11a835704ce3aaa5a7ca2b24ea2b4a57fd1eb1c361dec80c4ae3a4d20bb2559c71f084a399412f89ac94c711ac14a85f522251dfe3bf8b748f271e4c57b4a4f9a620bb2507c7831c1e2b341768af693af38043c18e0f13a329d48f58a7a937b183c0ab8fae925f17b42f789ec909b15dc75748378be236c21fac46f07ea) (ReplayFast.packedGroup 6 0x76c12e834b14f22b844f787fd066a055c0fb8aea84bb0d2c3fe825d12b227c44f289fb1aa6386c701425d902609747d585ef0eee3d9c382874915a507de0fb8d7a870b12b44f6437f8afa206a182c36514550a6619b89e5067e27ea12ecaf7150a0a5c323424b9a3a344c6978c190166323a118c269045b13ac27041db87da48042c241c584d227f45768a370c2e0a5457c846f15be17d438441af8dfa2c520c1c1511d6104c61f583050a4a04c456889ed15b611bc8f5871d0fc6289a098c0810af60fac36b871f0e3a1bb438290150a1a1aea090c3f515610446237846d15a103de13483a90122044c2268333030e137c32d86590242054487c90e702220c1433f916d0872195c292871f0e3a1c8c70d857b01021bb435f87050d561e242008403030235f40c1843f08860e4409881c50d6206bc9178b830f1a00841bf8287218a093c12486af045a08c43e280f70ced06be2bd8081080210fc2018591035e143407c86bb132e27bc84f825d13ed06be2c88b4b0cc104460a8830b030e076c0d78aad155627a45578ab1156e1b5c23685910bea03e4307884f22da0e94531871f0e3a119c3ab86f31cca1c3425882990a06044424941af82a206bc21c8e1b0f12092c2c889628497057c199896b09060e1412541af958625c44f88ae115a60fd4579808101f23a7c1d28f47171904861d486590cb6044c26f809102421cb4182853d035d0c1655689e9155e2ac455c85f501f245b429041af89be196c32c872d10ce1bac085810900b2007c00e801707a23b548d180a7090606bc18c8daf06091cb6045808d22ca46e48fe801b0032017402d85c10b2e468c2a846c993da2b6c17a8a268d772c1435787ed15c914964ac897912de25b429285f50a41195e56089eb15961aec55f41218752044c26f8657024119fe4b889f115a6020478c41218752024432c865b03b6044c26f86c910ce04848b291b923fa0d541b68f830b12295c241867f0cd11b26375810b02120164412801707a2029c2a281af09060d545d6867f8f06383c1828aad0dae2ac2182c3f5060a19fa1fac97113e20fd456943058b2215ec1aa830514ae3c7c4db424ba2da26d455f848304561d7474f8545005e1c7c1c881e1049519fe4b5896f12aa25dc2c8825c8caf409c29ed0e90d6514964ac80f912d9113656789fd15da25f426f8abd15f22b7c1f480810af647ac2fa8dbd01f21c7c58484670dda12bc80a8657162510e68b684d884d3044c1d4826901210f9e22b857f0b364a9c1d6c4a70b710c263fb86c884d3115c2bf859b254e11342dc8269044e0c2414843a9812217440fd82d586e244720fdc113012217440fd82d5049a14dc1d483ad162a2bac4bd8abb15ee02042378bc51de6189c38f8e1b0cfe46d435f8789050e0ccc72a8e00875b149458a83e70e590ea629b859b08ae0fb42c083c70f2a3a0c1d683a9073a3df429e84388e5b0db41aa852515d62c444e2859315ee11bc33487850f061c347078ef315760f1c1d184f315b914de2cd907f19ca01ca16ac1130ba202443c8879305aa0c2622b830885ab0b5429b430981420c2471c8ec11bae2d92329cd9d1ffd157e00f907885ab0b544e18f7913710b561f385930abe2ba44b78a290bc60b522afcf791c7a0d1c4bc453787ce26ec2c98653145625c457a83650af2362a0fdc1fb0a6e0c0c4fd8b11146a0bd4697453783f6044c2e88b1515d627ec29b877f161a183c51a862715ee11bc71187830d6e2b720fdc7910226174404887930abe115c396807d07a20c240fd877c8abf157c181879706a6348a3cbc9f114560bd457a43e78c1e0f9a21cce2d08711e4e903879182261744292c52509cd1dfe22b90bb1d7614fc89482710b811cb639689f91ef227ba396c5ef1f563d9c396477d86da19fc1848353051a35c4794475999ca41fc3ca41fb83f638e2396c771039e28a471589b88e43185c3ec46fd868a27f22e8c5d10d9b1fd40484653868e25c22e8c5d1162a174457586530ba219c4566430584560fac36685cb060a4a82366c3eb1dd61dbc38f46bb8bd203e42904627938a0d9451a43858b3a15f42a28e9f245e42c41c245d18ca6174431346b99f22433a351c34513dd140e1d285028ca7194c57b45538bea0d042a9465395f22b0c5708ad31dc217b43c1867b1f9225c22bbc57712d1189e5678aed23d6386c3bd903112f91746313896b15820d1c2e8462787d6194c2c883471c2225ba300c72d1c6917ee8179019200e26022e8d02f08de183c35144778ba22b3c4fe847715d9174632989eb140a2b022afc34513e1148625784668243022c046907f002e0164090451f81f2119a226c44d254d0d7e515835f15a505f6117824f0d7638dc6d487588123044c048817d046d14067ca8a26889b3404113845700fa14020bec4570afe166c9538d0100fa089c2808269052202842268e391d8201cc2b5802d0752147c2908dc9230213f4171817d10ce196462f45019a02115c29b8455214a266c6a88e6b005a1cf226dc33b12e10fd66de8af084d3353c22c4237846e09a43718f69150229ec75e83f5152a2a3c4d58a1b16aa17ea1faca7514f2184c1d291eb1d2a1c7c2578e65135e1ffc50f4269846e0244089826915262a7c54d8aa307d61b5c38f871d0e0a1c341fa8aa923a2211c27980f907220e944f38a81049a))))) (q (q (q (ReplayFast.packedGroup 6 0x67487485370d65092e37e80f70efa067412590e70a6e1d4a125c0f7033a2fcc3758647205a11cc3a484a10bba10b454b419d8dfa03dc3be819d049603dc0d1922521d2167a125c0f7033a43a41e8906721a6092c35980cb220e04643df424b833a1bf407b90e9222a434c0c381a70352189c6fb834b06da1acc065912b052200640fe824a833b1bf407b877d01ee067491287ed0e0606ca0cec6fd01ee1df407b87d1033a1fde1a583351a811f461aa87d10fdb439c2cf47d18dfa03dc3ab877d0fa11d5e07b8621033a045c3ab88668fa303dc5f98647022e1d2430186b88f8b313c6a5847d1a851ee65928de68f27187425e8fe68b3f14cc2cf477f8c3a17dc3fd80310c8914ce697853318b91df630e85f70c8a00c46fb476d8eda4a6c64d476d82de05ec5d1475786960cd43238bf88eab14844f447499992328c0b68bba8e2f08e473c470989ea1db2381c6eb17e51bf61a988131a811aee1b289b68d73481c3cb82cb24e61b22358cb1113f60bd451a46a38a9e33fa175d15317d50b9617282eb19020ba468141739d3605cc64d425f8dd6042c239902d022e427412f84a08cff05bc6164677973a309c0bb8c94827704ec5d4466fa2aa2a5a1dac41509cd097e31183b484af095c68b8cfb04be3002330cedf22a6445c54b4205840a07f232cc5651d4d195e2cd91290b7d144e2df85c10b2e49c2102c51304090b9617582e705ca31da323c10b0212016489846318c3a045a2eecafd21c627ca2d0cb251a3e168468a44ed89da34f2239c6eb21ce06c213bc07d04ee10d20f8c4a1008633820efc4a308e6177403d925f19c20c840f881de8c4f174c2ea84a28c17266495989c28c0f18148f144998f2e481c35c82ca8603046418044958932125209dc13b171e05b4614413b82ee05ac5cf4139827204ea2e8ca7515963e54512411ba0ea338408d81688b4728b45808aef224e2b122d0cc07190202cc681459f93fa27ac4f889df13da1844814453381f21b22292ca8305ea285a290cab905ea288a165c2cb1595045e0858109205a045a25bc3c9096d07d614d81f48a0334f42458c8289e7168404844838106051407385be87eb0fd4653447980b62902223c14522210fd67188c4887a3012495b4337a39a039a0fac46f195907161bb8d4c835f184c94141319eca38fa07bc1c5066e08dc3fa81af066e044c0e281f501ee137c3fe8dbb158204c4570433783ea0f4419b8ebd15d10f460fa81af038a2b0457683d115d212c4573860d15a240a457043d183ea2bb40e28ac113de189485e87850e6a12d42268a28866f18940e281f515822b841f583d113dd07fe0b88cbc83eb0cdc22381af090607d44f891eb0e3e1c74732870d03fe18648798997096227dc3ff89de83ff27e423c89f70c3e19bc1b88d5883eb120c19b8447035e07fc1fa8a450666002c30c90f30e3212c41aa81f523d61c7439187051cce1d247848a7687eb002c30c90f30e321ff42588355066607d48f587231cce3c242798a8083eb07d453d41ff89060cdc223887f07ea18240ff83711cde14043aa8e95074a2b62280caf30a422b4a0ffc87f03fe0fd656d875515e907fe30485e907ea0a544068ad303fe29da241c447090627f42c890a113e113ce3038a7a8963165c2d1449395b6140453b4483866e111c24184b3092647ac3aa8e1b1a0a2b7a249c4b30c122be45698ee108d608c2241c337088e120c8f5871d1c361c143c487491dc22b7a241c447066e124c589848315b5124e19b844715f22b4c30784b107460e943f58af2890714947704447838a27ac19b8abf144a185c24943378d9a0cdc22381af01ee36ec08984df038a04c43fe81ae888f06bc07b8dbb0226137c0904385895e13cc8268630866f06bc07b8dbb0226137c0e28482835f0cdc4f7833713f607142e88447066e06bc4fb8613074a27c41c28e9489db34ec2768cca835f111c19b81af13e247ac70d877b07d6187c2cf8f7713ea14cc4fc8d6f13d914ce3e88534888f071419b89ea880b292436b4337838a0cdc56085d1080a2b841f583d0880b0cdc5758345038a20640d78ac115c21c6429a837106e62b9453c840513710cde31381c50ba2182c0d78447069e0cdc75e8b11146a0c0c17a8d20888f2bdc8f5871d0e1a1cd40058b110bd211e48258533088e2c32313c60b038a17447d587770e0a1d243b88e3723d62b4a305c1c5159a07142e88fab0eee1c143a48abe835f06bc4f781af13f606bc0e285d113fa27ac77087850f061e24382867b0d023ddc4fa860b13f2178c2598b8113da13c40bc8f548c173a7c4f6892f242914f61f588d48a4b1c0c3a44521874a12c63a48fcb1b5511de72b8ee1159106be0e281af09622b8457586a308ed12c62588acd0ce22bda258c5ef1f563d9c3b88717158506be0d78af888732b3c1d28b0e835f06bc23b8b1483ef189c58a41c5838a07dc4f789f108721b8c4cb443993be0b544f28357046a055c4ab804483ef071488e81c50872110c1b89039069607da1faca2b07ea285a19fc33f1d56396c80c4493852a2032226c5e90c15110e16a8090887336fc0e243f588de0a5c0ab890687a32ba42f484b50a3e2b421d4caad010225b219ad03904d323ec4f2425d81022f4a118cdb50f0907de27584c9096a34fa0e2c1c504d213ac26484b51acd071613481c50462) (q (ReplayFast.packedGroup 6 0x1afc3c489ed000625b4040857b068220342008391087e2b6c3028fed136e48bc3c68b65050e14b4124850503c2482c56b400387d2055426c8e1b0f121c8c355871f0d7e1bb439b86250ffa12c4199802512da02042bd880d080206041c881bd1d3e204456c8ad70c1a14140f18fed0005036626f90b911ba22d446988c910e2242c06c46878b1e1a1a492ce092312468a485c4b111b617d4236875d1dfe1c7246ed0b912422b7c57c8abd13fa25f40aa8a1c81b3036446e48178692463c40b4909a0c220ca483c4df22ca042e085801d120704245c8410ba18a042c5c846af90ee3fdc35748cb88da203473b895891832c144bc8dbd13f1205e6dd8816912324644708dbd11e121de4ac89291ced205e40b901e85d70e440f0920a8533055414c417385d605ca161c8770586223243dc8cb10f62304170889091f7286442b48ef9c122e0a280c5011a710c3e30c830e91db3cfc50c40c18c26030246bc7430b69222644d889f043a229a42fc8cf1192222445f885f0e1e236a46ac0c91e291ef63de8cd691730d6c91a48b19c462d1a43fc61d0a45213e6ca8872909b0d7c53d46898d12250a387ce7b0e1e1d3a1dac3b51449211e56e86d7159920ee2c090ba905729f46dc481b8c0a1844442480f8aca15a42dc4305860a26ea406c0811ba51ffe08582cd073e425400f88250209042e084810b003e01841cc43f598422baa173c3f505ce24123fdca2914561bd451847eda1f202223e8c8a911163e5443947cd975a388c45c476d9142227c3b688a683bf431c0ef45bd8afa16f23dfc1551f11000e0018248827712bc8e880f502751bae37589108623271c1888a868f230da44e1469f8d3e253a3bfc569172a0cb23bec15512151db62c5884e8ecb13ac3c84757818e321a39ccc8d19b51cbe170887281b30364444472995b603e44fc47098112219a168c63505a111062208c34831b06345528cd28e0722a444e86fd90e60b8444546eb923a12bc48946b99d8e225a26ec5d709b91a7e496893d11da240c10e894a8d370df46254647924a191c49c4089a046022233fc36114ed02260c7812301120492323c9492102253a102cbdf040917e6944880e8be71e4c3bf440789ea4aaa1ebc40707ad158e30b85f8888b17a422245078be6141a298c5630a61045609781148c7b13ac51046278ae629aa28bc6130a2d170e458839311ad16c606a83dd19d116a687782d88b3f0cf4904453382964352018c4bd006112de45088a710ae227c37a889a8947088c16c4499a1e219120bec33b02f911ce009804b0209111e11386788877167479841ff83fe316a21acee913210a7e831829f03f910b62cc82768857427c13b44159f7a219a1fac15502a629ea1f3c91d22fe24421cac0ff0d360e521dac72915950ec62d68b06874f16641c4c5811d8615b20c9c57f19d616fa0c6ca99032606345f7424b8496327a1a7c57d21890c06478891d05ea23f20bbcbc317ae1ce45d3817717090b9e0ab89148533055c484427d8b5a16cc03d417397f205cc33f8c3684ef170483885be827337f478b81eb00420e62096c5c10b2e1542095c139025604b466240f781ee2422125ccc502da2eda0fcce8307da1d9404d41038eda170a07bc1571285025e07b80970206052c12581f904fa435441c41f981ee092c30e80970206052c13b827d097a07240f881a7033e435475085d722b607e213ec097247e040a13bc0970206052c065906b0e824354136c4f90b8107c630e84a10c4e128c02188ef0711077e52d815f0045040e04b810301ee077c25e830283bf03dc04b810303be0c0c018863d1bed077e07b824b020612f42714103812e03dc08182250602189c0ef84fd060618742db864083bf03dc04b8103044a0c0425080430c4e0a64271824b0c3a190425185b308e21fec83b81f11d9e09c40ef41f1a06e06ca081c09701ee092c08184fd04da00f406481f1107208a4287830118aa10b432585b11d6909b608184fd01ee025c125861d03e217dc41c822906021cbc25084a308e210ac1368ed10ff909b62bf86e083e3040c08dc4fd08be139a081c0f7012e092c30e8299007a138c2fb864104520c0425084a308e237dc08181ad00ea07c408d8479047a41dc32d84e104da10ec13e9230820703dc125861d04ee040a14cc0f70496187404b829909c617dc3208229060206dc6608df6853303dc30e8299012d09de13b809708f23b7a13bc09701ee0c0c30e827720fe0a6213bc4fd082a408c397822904ed0a6639782290c8217dc271427790720ed212fc3c91d0212da125c303012d07e61a78299088e0fd203ed2a70afe115c680909d00fa089c0fc81c90f9a304434f41f9a54e15fc680822708ae01f484e8ef709fa12ec4578e6b04261c2424d83b106ee15447688dba833b1674109906e822f181c903410381ee045c43340978dfa03dc04b879302060724874819d02a2067c0d181a1244a34bc12584f909ee01f421a91290c4e0e9c32e8dc9069605740af827707ce16a40fc424ba40e14cc6478d4d09320b9c30289e2833b040c87486b302061bf404b84df204d040e08186fd012e439c3a984df21f1040e5f9809701ee1bf43ab87930c8e11cc08b825f23aa1d2430180a106aa1ae204bc24b01ee067420e8489030e167c0cf81030342358462e8c19191e025c5ea459f8496) (ReplayFast.packedGroup 6 0x183437241818d76289a09dc1e514f5046e51589bb0e7e2bca07ac9a713320b844e1400f933e1b4c4e9400582b217b414b83390ca2003c3b8855d2489000e08d8003000a042c45084eb01ea025a085c0051142000c08d800509d6025c85c809102160a2a07dcdbb058e482a002c003000a03ec7b484fd087e1dcc75e8e33148e0dc443d8181027622720c0c88f112a2a0444684af0de104ee45482e1095e0b0c378888281f7046c26f8003000a03ec0c08a47113a11b409d4181912e22d43148a47117e12c408588db119e16348f5871f239221a209dc88b10e6226c30888b881f7046c00284df115a226408d8003000a42e426f813b113a11b440d887310da22a407d82f5052a36ec1998181113e01f4202889a83031d7425784450e3904ee85c81e7113a226423680fa821712c4747883908c6115c351838a81f721bc439886d10ca229430882950e950016001811b09d6025c00280f581ea1dcc04840f58692193a06cc59514e5001608d84df0006036400284eb01222ab455e84fd14e625a419d822f012e288c1a6835b15720e1c3c9883915560bfc22c850e81b3000c27580050122036427e846508c6025c43f843f08da114c60f40d981b2001424940d9800613ac0028091012e046c74788390f2608a417f8cf0800b000c04b90b90235000e06c800501ea224c46180fb1d7a000a07ac0050236137c55880050236000c06c80f512661a243b9893b0bee12c430c8dbf0a6a19044a08927127e14b43a785f10ae60e4c21140f5800a046c00180d901ea054c26f857f024205941af87730bee12c430c8dbf0c82200c1688ae115e641a40858ac281eb036453d800580060364002816501ea3af442940f58ee6222c0ac889d1d7a22a465d889e800b046c00180d9000a03d2085c3a50ced03d626f890d09be29cc07a84df0b2903d63b985f7096218646df8641155e2adc3e58aaa800b046c26f800301b215fc090877302ca001408591e10e3a1c1407a891302763af448e40f58236000c06c80050216478438e870509be15fc090877302ca3af436a80f5027628ca090c59923f903d68f087231cce33dc07a410b92221dcc0888a270ea208bc4b64005920a29dc3b9815523821c743868a79142e3e9454185f70c3214d40028a7e81f73fc446840f582aa470438e896512de0b841ac926d021e25e430c82ee81b3046c00184df01b222842bf859923fa205c4f8897102422b4c55880f90bfa020408540d981b2215c08d80031c920364435877309be205c44c889d10da21cc44f81110bea0a541b1810f0c2e1d7438e86cf1f66400445384b11151036608d800309be15fc2cc91fd0ee6392440b80d90afe244448688910a6a17f4492830306021bac12540d98ee6055440b811101ea036407d89e914462abc14a92990c2e2ae42a98535156903ee088815507d202048e0871f0e3a1c8c37687050d56203428681bd0e5a2304517929915c903d60888155136e2b444b68aad075227b45138eb10c2e08ac1f4857b0dd21c7470d843f0fb21a1c33c8ad70a722b6206cc46d102e25644b491c10e3e1c7437687050d96232c43b83911b76482c19981e112ba0a5415e40038236000c06c88a10236000c06c857f0326215c4458159115a1c6c36e89951139036606c891509be036457c857f03262b4c53d836112e2364407a8e670f1640447118b1d09622c6a07ac36102a605946c880810af608bc7a486db0d5203ec37686bf004e11f440f824f1afe100c1ff820d20a1036626f80d902ca24342bf81931222241447081570102256c353858901ea47f443340d982aa03640b281811fbe1c8c733871f0dda15fc26f81930e36259453981550102203440880fa83270ccc7f4833481f72e7c81191fd0e8a03ea0c0c4df02aa0604545897f1b220cec36e8e1b1fde13642e585591e4d06060aa83e909b21c8c733867f14ee363c4b640d989be2af456f815502ca470406c833311c6189c6dd8aa681b305548e087231cce1c7c37683e912fa02042bd88b70d4e100423e843f173e0c442ce81928007046c26f80d90006228444e8899217211b43ae886d0bea21cc14a8fb8805721b443291051149000e08d80d909be000c0158ab1030224520f3c545005e0f3c32481e7249604e20c0c0d90492060426f89710682020407c90b90afe04842fe8907213e2bcc3cb920f1456388c3e988008493137c2fb8181217215fc4b88dbd15e23a7c49287c10ffe1c220c0d0b913e100ae08d80d90006137c015890d08da42e47f7871f0e3a1cdc38286cb12d206044f480f90bea0d0473b848107222ae41248ab503c6499428242498a420bb20c0c46d096227a42fa8ab72036288a015c0d909be42e4275818111c21abc4388081068203e42bd85f5005636f41f4846d0eba114c233871f0e3a1c8c1e486ed0d7e399436586ab101a06141c889190bfa482c34a82ed03c2146c3e3824890e323e417c8a4711e51abe47088f11b7a1d7438f86ed101a0e4474f891883030fa423690b902aa3fbc38f871d0e461bb438286ab03020204286880d037a1cb44fa83410d5d1cb62bf8dbb0bfa2494199872d173e204623e86a6837b0e443fe8e9f06661aba0c0c46d1fde386c3c4871d0e0a256473b8877072217f434a8e5712ed000e08d84df155a2b4c08d891107d242e42bf815509b21c7c70d87370dda))) (q (q (ReplayFast.packedGroup 6 0x3a3c1c38dc8802b019c75e8015007215342a7852d08be20ec26f8765010a12ac26386330c7202640368dc910c612442ce8032810b117c04c806d1b9213f2036c7a70f361eac6e2879e80cf00e422f80670c6613f400a80391d7a019c30e86350bb6117c41d84df019602140368d50813316042cd8ceb0f0101b681280cb20fe35840364085802a032c5d2406780ce117c27e808500ce00e42a6854f08be20ec8a48054810b019c00a845f09fa3584033845f1d7a13f48128015019641fc01c883b09be373c0a584dd00db021c8e68f730d3649c41be903306ba0bba033c0150072153c2a684c70c7212f475e852d08be20ec26f8067226a218c24887810b3a05dc1fa869e80cf3af400a80390a9e15342638c93097a12ac22f8e5100ce21143f38843107e210409987b680cf010c88f4015807215342a7854508be137c0fb80671d7a01b400a8dc906fa026404280b08133051483c91ad003e44b415340558716015409f811d1e6a1b42042c37d0a9e1514042912d0f8600847048bc7164a0264416829d0c6a33d416e4099a2b614cc26e4085854e034414840158072151426f845f03ee3af403684eb002a012c7288387225a0a9c04281fb235902162398043007a1e7410c879a80db117c27e40679d7a1674248828f03ee00e422f84fd00ce07c41c3813f1aa1019e01c8545233a07dc22f84fd0b3a124414782550a9a153c2968625107600942c084df07f213ac1dc806d0eca1d5c8d68dd5204a049c0a28085015e0d441a98239245e2f74142840d063632e45c380b500ce2ecc5dc8bcb17422f445cb820905d20452033c06703fe0f2422586fb0dee1c5434984b904320262057cd3d0a022efc69d8c09015e097a042c33305ae204a036c8ab00da1eac6e4885e80db0ee427580851b921e74036879e810b1d5c5ea8d5d1ac6021460c41f78072153422f883b0b02137c25584bd098e18cc31c84f705c639043ca8341006606740fb88aa86831d945f5835f10cd00ce26f80390a8a14b422f883b10d60f2c01983410f3e1e9c3cd87ab0b9e1be21e5c88711be233445e821d11b10f0e4338f8717d50d063d4879f0f4e1e8c3ce879b0bd60d0213acc131912065465b42198fe6314c23e8d5a819b033485340398072117c1e141f78f3e1eac3ce806da3621e8201cc4f7098a131c25e845f0b0216e42ce92970a1617fc41d84df09d607dc03680cd043209d445581fb22ae43f43bf803884eb13dc25e83d309d600cc239827503f631d45f941f789ee117c2c085b90b3a4a5c0fb8033009a0124148427589821e9a0fbc4f7097a117c2c085b90b3a4a5c28585ff1076137c27588ab03f609d40fb911b1f7a063c34f41f788be17fc25e84df09d616042dc859d115607ec27b8beb10ce3e1c0fb8de687874a5c2c085b90b3a13f48b58f1286b332441b38359150d0ea604b84eb09ee128404884f3203e07ea1cecbfd05d22f9208fcdc3023d0e1e01f8ec486f70d2404b43638b8a20aa1a6c46d026102ae7ba8edb01550d06309868d0e9d037e70d86810e223ac427884ef01be392a177c7f10b410bb63078e0108de35aa07ac0f5136d062e61a8bd9031630aa172c1b103660dcc05342c783123d4c0c64271a3ae225c3be8aa2842b15e42bb420b8cb209fa0e1ce49052105de0bb88570c9a00cc0018d4f09ce082c0a490fd0385082e3a98edf17e505de00180331a9e3e7432684e71d7228640bb81651b2e48020e1c4f5230e133c20c83e1216105de4768eb882d70f64216413388d63e8c491870b0ab23cca019c0331d761fac29f861b000613d425e84c5098e42ec2e08d87042609c40fe912907e102fe2cd8be680730dec0b283510fe234d40c68ca5188e332c0b58850806719343298003098e1314172821305da12f4326803300722db4688910122420cb201cc64d09ce160425e83d31b8e3af426384c509ea12ac31280251f3a1dd415180bf216215a43bf81512236403c704915708320e7427f802f22d208ec41682c70c0600e41928a550ed902fe75e854f0b5a18e431991f7059e02fc03d91aa817f219c058ca551a9900e601c80b7026602c43628c7f02ee0f2c10a40b7921e23a447e891b122608744904033800612f41e984c7098a0b941098dc705da3af427a8625004a1934275837d030e1d9427382ef216200cc31b8cdd098235a46898d2f016e358c05f81370f4a082c0e1432591a622fc46d88cf06230e9474a40338c9a00cc126835308f63502019c863075600cc8418643083211e40d8882d02ba2152177c63905de0c94193815d210a46941d842ef8c6631ec62b42e585da000c27a864d1f060d347ff84c709ea170431982cf097a18e4841863f0a9e14b432c8ebd09560bbc1a0831106c620cc40982e486c7312c1afd00f16ad0d3600184c709ea17046a8878d1d7a0d3429b873d18d20df21a6c00309ea17042968ebd097a12ac32684e709222e541a0c7651142227444f88a7115a226c23686f8862323f43fd8a2485df494c0ee8021003a11d484242ed8c9a194c0018ebd098e131425e84f50c9a0f0c2c0819d06ee0bb41a887f105de2db468880c70db2417a177c37715f634da176c5810b823e0c289854f0c7218fc3199083059e0ddc1a887f11dae0b5c1728b2514d2277a125c24d232509268e691850b5108362be86910b7107962a885b8837b) (ReplayFast.packedGroup 6 0x9da1efc5690aca03243ad43d98b2645ba036c3491b750046008806c841b0044106419d80220672085c011021505de00881768007004400141df8022077a1e8c0110b610f3e0088522879700446e440f3802203ca1d3c0110d210e3e00887e8870f00443eb436380221a621abc01108b9084e0088212867f00446cf40578022015a12ac011131909260089134846f00446a841f9802222ca0f2c0110a69070e0088cf282c300446784107802233a2080c0110a3903d6008890080ff004472740658022339a027c011191501360088c6a8097004461f4049802230e2021c0110e6500fe0088064804716042cc8023007e38cc18c84090ad900fe2cc85810b7e16e4113803f01a2070a01fc773007e38cc75e85990b0216e41f085bf06de4734267403f89fa2a5c2c085990b7e16e411380231c660dc448b877306de0c6c81b91cd0246063a011c03f0ee638cc00885990f0216042dd85bf07be118475e829d242209341b885f90e9a010c6e89069004637848868cc3074e0c9c079402380220f7c14e858105b60b64111913308ba15441c7810103d2008c067807b047e01fa021c5d91c8100fe75e8011053a48442cc8581007e41ec1978205239a09242b590ef01ea0b6410f829108ba430c89985b8807f38cc12685810b3201ec01f861f1ac900fe2cc8581064e15b41f7807b053a48440088581239a43bc16d82d901c6087c011829108ba07a402e81e4807b02640fc40118022012c02481cb009e13ac0088107009a19343cc8043007a00fc0fd84a11d82454488f880a809f0f44008401385c60b6a008c04d00260044027816102c608dc72891a706aa208474b8806846f013c008801302c6469c027835502c2054402688210c02202a0b0c1071079013e01e803f009e0d5a083c799008600f401f810709d61dcc7608e3302c22f243cc810709d61dcc021803d1d8238cc12a816186e208da083c04b0092074408387b50f32013475e803d007e34245ed882f0ff21f9419f87c8820f00f475e84d3070e00fc39c882f104612cc40c404d906a004c0838011009a0584024804b039600f401f8357831e1ed2027c03f007a06c2026c03d0092012c0268107009e33bc01f835703610d762cc856c86af1e640258049008600fc1d481d0820f1e640258013009a041c04b83490ffa0c1c0828832820f42e463a804b00261e640838049039600446e68866867b1c9c27742ef9ace3d446ae42b19a8a32142458d4885371674105426197f6107c687425d8b2214f212ac04b0092072a127c4151d7108565ff841f1a3503d629c91d280e7097403980f50b4a085490f8a72842b1b8c12a85a505aa259453d89a70af60fa41158f690ce62a041aa86c080e73bdc371807301ea0954127821512e226ec15888a0849f26cc05a8f690666098455b421587d209542d280b51ed219cc1998355042a1b7470d8e5915ce09844dc421585363aac60b830c80e701cc07a897b15762bdc0be88aa80e70954039829b049e178c17082150cea0d542cf896c842b1b8c12a8073049e178c14d864d042a3af416a862105de0d5c3f8928e849f03d40398ebd157225e419e822f0bf61de435f824f115101ce16a85a50c9a29cc1a887f100e645045e040f5a23a0d7416a87f106e60b5475e80f506ba0b5475e825507960f3c2fd87711c6e36a41b143cf950a2aec57b8eab0dbe3bd21e5c35d05aa09541e783d907961dc46d48eab0ee629e21eccebd1c82188457443cf8ee62baa1e5c21508610d7614382550b4a02d42bf87db1ed219cc77b86e30b7e0ccc2968371087e0d741e589b915ce2b8453c815724ed0f2e1e589a7136625544dd829b10610f2e1e5873b02361cfc2378ab708a625da1e5ce0f1b060d8e75588f686bb21ac45388651116228444c858f0af60fa4395435b84aa169427584430ce622741b8888b05c222a212ac25504bb33942d2850b0ce61e04113903684ab3da475e85a51c82188412a857f0ce60dc412e84eb1a020d6c048887d0a5a220443d887910ea2214236872484bb3af4720862104aa16942bf84c9145a288c25a91fd12ba0974439425584aa1b8c4cc425584aa0d7427f83631dee38cc7b48ebd08ae0f2c7548ce509cd0f2e22b8d4f19fa0a4433343639dee3da41b1435d9ed23bdc1ae83638eb213a21aecef71c663da4275844311020d6e22b857d085e3adc2a48547206e02fa1a0c09711150c16071925e85eb27bc51482f515d10bbe4e189b913663c0c4dd42e98606331a136c8ad11423614445425f8bea11b4308829506c5062e0c78fbd031505e664c8ca502f205ec6158ba11f7a41fc0c74209a56a12747ce41ffa22e00c46d641f78c6e44ba0f8c30515f1067e04881fb24de025a099c0e9033e3e1208ecc031a5a107c69541158d3a2f8a065c09710d902d635e8ed8816315fc91740af82ae34cc00685cb0b9e386c8bb855d0ab2369a022c35b0c22003470d91770aba15646d28044810b18447e8406d8b3a33c410985be80ab025c45640398eba1c743828f6d056e1212019c4bd00663a8401c8649029609343a0826c807312f430e80331d4217542528002806700e42a680330a9e14fc3b984bd00ce1e4c085873300a9019e00a84e680ab4a9c02a4039806615342a7853f097a372452384fd0c9633c2019c4bd070d005622f80390a9e15340338015097a)) (q (ReplayFast.packedGroup 6 0x4bc06180d701b608541df820704c1036e68c8d571a1a081c1e4868a81af16341d2874f182637ec0cd87851bdd030e5768683138d029600180d109f2170431d81c9006618d408f853f20d20bbc560402f8006034406284f900220a6c2e0863b039200cc31a811f0a7e41a475e80d7005e0bbc59c402f805e27643568b6a805f0df467188051341004600184f901a2170431d81c9006618d408f853f20d214b47c180c500b6017475e814b011200540f981dd014a43541018be1050200441998355056615bc32d802f0186035e88f892a818737e4323402f805e02dc5b08b7f16de2d243878a70816f02dc061808f04322d72061cb35168a2c5a05bcaaf16ce2d32047c3a504e900be0178df90caa1dc40e78bad159100be04787871c4600bc5b4408f8e6e399428c8b7b16b639c459140898006051c00a803321b60b446f1810505fa0b341a1801f02c20e7c2e08b65008645ac8d683e3087a0eea03dc8ad111221aa017cf5f116100868b585c0800f131426380150066019c2bf84b1033a00bc0038aaf15a22b9c57081bd1371006e1bd8090800f131c26280670afe067425887fd0bee3af427a84f70956005401984eb000e3e0c95385c10b7e18cc11b858900360d7c87c80d719b2067c45288a111323c8444e401b898e18cc1678021018601ec045801b002e11d4842831716da0b1c05b407ba0464abc04480b68043035c433808f1142226c1078424800f00bc3128067004a131c262857f033a1ff42fb8ebd09ea13dc00a803309d60c9403d880f0b7216240039065043e07140104007a372001c83080db02ca30741bb8d1081b748348dc85f70956042418d83491dde036c3de885d033e379c1af863705f6239c1fd8bb081b722844528f211131001e30785f7095604e4084834908d640b4777886710d621b4437818d06aa19a43c387850d861c14386847f090237ac24780db070204340038ed118e1001e143835504ca023c63280c704c6061c083800719390636198818d0bb60eaa03dd1b91d7a18cc2d68c7b059e076403d818d06ee0c5c18c90851da60ec20c6c18d036a215a03dc07b0dc2486c7eb838d07ed0c9603384b10afe13d426284c700660e62017cebd095600540178324873302fc63d8d00864b2c2457c8adf1e422af20ecc86706be317c0cf41c5a16e04e659281c4805f131c26280670afe067425887fd0bee3af427a84f7095600540198e9f0a8a00bc7c18d9d07323dac10f80cd03b2006c00f81390c06440c85b832502d2219a02bc59900ad037e3bb87350ef61824259844d01bd0bb6256860f1b560bb43858559257d00f62c0803c883b164478f41af883a122475e8453035e11ac256844b0fd60e8c7a38e9f08b625144a3893f0c1e12346c686ee88b712b436b8e951c36183c3bd894f1eee252222cc591074a0bb20d7c613074a114c25681af1d2a1c3492a894688a724dc56987ad1271112e4a689410f5a252a1d9c52b0766149a222c1a1039907ae2eb8a64804307ac777802107323a7a1c3c24d070d064e0c987f0826f182409b40f3863203ca215c44f0ed1076674481d8883f0b9c3ea40e58baa039215cc5e90571042e27a810a873b107c347438589ea0da216bc61d0986018408c922a8383070421541378bce0e12079c32701e502f609b80bc8563159c2984299873a30120a9c4a10562227a07bc0f70532054c55042a185ae041400e91850541110e30e80310c8903962ec80e4886303140d291c2884711e40e543fd9bee138a150c2a105b10f6e0eb8cf48447088c284914f20b90f6610f804880ff089c03f40ff8e2603fa1dfc129004e00dc1df922880af48442c08056879b0f64425925a875b025c4f68ea512210da627c80028613216c44541df854a077a120c3492369083e44d83a5114d042e27c810a83a7076c1a54135889e166c2c083ad0f0104b622f8015025a124205dc46d1ced00a64568029157a2b7c6de897c805327fc2b98a0b07260fa43ef87e10eba18b47908f6d0e3e1c7470d852d041e0f3437687050ef60ff480a8485087e02ec09a86850d6a00a47c6858903723ddc50a41b98afe16e2014c1d3048200a20c0d07f225606c20b8c1b9036603140534109a17202c6216889d088610c456980b115aa073486c84e102e224444db81091aee0da48a6832719a505c611c914d02132b6c4888423157d02c622184310afe0c2418186c90302167405884df23fa2ab408484571a0234b41ed8bb907f6349a084ced502122ee462088ef02e232820c0c6c9060606041be8d24888712c42188ad308860054019842d113a2ab422283cf1de611bc49844459c361e2472b8ad8888710b456a81cd1222178466e443195be0c2675e8308885f47348d6430995a610bc56b80b513da289c14a86c915b60ccc4b6877310120444184442f913a2b4c04b89110d920c0c6dd815523e238ca216c0971139108e0aa825c883f179c2f485e5140d105681690e900050f3e0aa8e7e84170c8c02541c18a8a16f204fc23708b6027c0e08dd704150e1e1e78061070d10162d38f0f0dc6101213cc57f16a209e42df44059506101450b888b120a29dc94c8a7a880b3c3453c440382aa3ac2200c52d14750ffe8f98c9887eb2bec65842339fbe13641f48aac80d72b5c3908a26800f01ac11a8233000d09e6064827887e30b0c45d43ef82c2) (ReplayFast.packedGroup 6 0x1e0c33d80e1010a26fc7bb89c481c328bc7bb8a34810b0d9410e8b0d1606280c2f58084809f05841ab812e808325544ae897d12d608744bb4009853a013c07082db05be053c1e882210012052431f9179008208ec5ca827f1e1e0df20a4c29d01c2337a09bc17311f5049e11484a281c30a740a4812701c2101a098c21b042e0b62093c12b04a90386171829d0c6e0b64020861d0c6618640708149009e0f748bc832f172a0df413f88d508ae132a070c29d0476466417186370c660b6408a9178809f03840ef804f02920e6a027c0e1047615a486383dd053a093416d82df029e0f44110803f02c200240f680d3224a1344537804e81c30f7414e80e1024e0b6c08f903d08c204be3fe84e4824f446c07083dd053a0cbc83d8569082e0f7416d82df023e0f4411081ed224a40f2070c29d07ba119408f845709f646d417180e1024d04ae112831481c308fc1938db7179a03840d84127853a0f74232811f22360cba08fc2db05be08841b1912e8167000c54b81128107170400986330dfd010e14e836d00030dc4000886b008606b408f4001853a0b641b681151a3a00d441981871a82020c197915301c62fa40d181ad220604ac000817b17762e645da80b31711020e41983710ad20c9c06781030216020a021c29d05b20db408a803510660dc487a8043023f0cbc83d811e808734740c38d4122a6068c4328873048e216414c8bbb00862ed208fc29d05b204548bc852d19ea494445688731cfa229a08ac0d5214d04363f79136820f1674106410586a2350207fc57f0696197207dc309115900de42788ac804f00dc01386968157409c5ea409b812e011a045caf91602011c4fe83331c0e2b7a036c44f1cd1011e02384e70077011c48689110136245c05580ff0dce00ec48c8e710a5a20e448e8f23123615fc3b98597021616e201dc08b00da244442b809b122e02ac04580fb123a179c07f891508da00ec39186ab0e0a011c48688f101f212042558003037636ec199818511c103ee3c984bd00da000c046c14b0119022e01d8e370bfa160c055809b122e011c4888857120a24542368283123a1e4c25e861d0a960aec84c80fb11e100ee42b8047121a244401d890523c2245201dc915008e243442b88e1010217f407f8705122211b48df8151203e23c407c80bb072200ec00c801d0116240a07fc0ab0ee6244442b8047121a2454236871d254a241404d8917237e054480f88f101f21e144908d93121e105447080810a6e2e4a055c911015624743758913008e243448a875d1e421c7448c87050e6a3f0a055c911122611ac023890d122a02ac301861b0c32246c49088fd0b163c7c3ae83590e3a205c76e88f08157026c48b85f7015612ac00886448157359c04d8007122d026e116804781fe02ac488809b020a041c0238ef7121d011e48880ab01fe026c0828107122a1b5c70d877b008e247c01181e511e224642b88f4d10ad011e488891501561b5c38e86cb0e0a1c7c1f580ff0136041408385f7008e291442b881711c223a4199844311e2405c17985f501f202ec48c82eb057d041e30e8915122e2484083890f0dae0fac38e8e1b0e0a00341aa810d123e070c42b863111e217d405d8f4f0a3d041e4908107123e0436714861111f9041e2c384490b09041604d8911122a11b4055891707f21ecc3d7891d07ce179c3b989210c0a04c419e8f6520521d84315409b922202ac48b8913095a245407f809b03b6243c0d78ebd0962248422c891a813702ac489891101fe2474083890f020a008c1f685810136142c1d1852d060204da083c9130c12245c48a84ad0dae0c4438e8e1b12361e2485e89210c3e1d7a07fc0ff120a244475e8730820b244c4908917122a0bb433883a3078e243a07fc0ab122a2484482891710ae011447e40aba29203fc490891111fa02ac482830f05c22472055cf69121e39242c0801508be008c2cc87730bfe0c0418180ab20d2047207fc911122a03fc8a4890e81ff0be400a891c81b7004432440d7812e2492061c791162502fe0ca8c18816f3da477b8bf0815b025c8cf40a58ac224d2046c0970845022688f90a905de2ca2033d1831065010e0598259173205ec4354035a36a418a017c00309d100b62c0841a8053493c150402580522c82010c033002219242a6854f079640941548545002a425429f852d09ba189427580d1235a16b42d98127028a023416e82db03c20f6c19983b1230a00b4010802506aa0acc1bc9045069202fc0178647016e2d845be89930cfa2c9a017c02f006a010c5978b331c4a2cb2021c7f31ab6314c08a80ff078900d610c80350bda280c8408e27168100d65a1867d130900be1778aae804b46241518025178e30bc1ac88fc804b09c40128cab173632a46308c25072a32ba012c35911ca299c51e867d14a1008642b80210546054c61786b880430d5482280bf10be1f343c38e650042231495e8e988043086444d4011800600cc00884570042034406283b68043115c0a5823703962d9471c80208023000c008814b046e13e42e0804300ce08dc2e0857f22c616e200dc03309d61d9400d87fc8023000c06881c9018a0044019800309f2170429f90691bb50046017800301a2031427c80110536170431d81c9006618d408f86250a7e009483480ad1d7a022405280350a5a13ac6ad811518a6)))) (q (q (ReplayFast.packedGroup 6 0x5206bc1730216427c2c180d7216e054c540860d029e056c0a484df09d629ec236817b0122427408382f100fa48d41da417b92ca29cc0408a7b02ca011c37280ff134e16748fe4153829e035c2c190b7183e042c0a78583029205ec0a980d7216e0a2a0bdc14f01ae160c85b84df01b105ce0a780d70b0642dc26f8b1901ae05240a78583216e05ec0858172820f160c2ce8107051e16fa0bdc583216e10d20b9caf902a62a1a0b0c16505ce32fa0adc14901ae160c85b810b09be2ab4569896d14ee054e0be895b050e16242df414981ae160c85b814f0fa102ae0558149010205844f4414992e2056c4ac40ab81fe27c407c80aa81ff05545d040d78bfa03fc0a4810b02a605cc2fe858309be035c04b909f02121054023817b13e225c407c80810157025c5c880ab20fe062a0bdc097008e11b40aa8fef18561c7c70d80f90dda1e244ac89f7101a388c1c8835505460d3a0b9c5fd0b06137c06b8097021210544f4804702c32ac40adc0f902aa30aa0a9c4df1132054c08488a911420fa4236886d09aa1c743f1887282a7137c00381e6829f151400380da829336ec19984df15be2af44568af913fa25f40a3c097010203e4536804682831cd43658e4d235e0ae209ec41f196104de0c780468263001c001412f8b86231a00ac10b000e000c2e0854f0a9a0f2c00a853f006614b427392a7096d04a63c686590afe0d72091c6130621007e091812500be007c00e81fd0765049e07c89f4823344e432841058fe20412081c0970fa104060c88cdc81e706c46cc915e81c304cc7488002819b025c63c40a5853a316200cd12b204e00647cc910a810b063c0d888568107093416085de80f70a240844065839a025c029d01f034649ba027c66f10cd01368bf85e70c0a145423688eb05263d9417982db0e0247b2025c60508da08c43b54043899e000a020d17f069900de026849e806b06b48944029938e388c4e090110cca38d44e1860f136a3b2c4dc4013870645346f240098012004c01a40278252009a004c00900260a740008659065e170488d82db141244ba009c00100120a742e080290c6618fc00940298002002401490b9000616fc2c084e88053000400485c10a7e153414e8659065e08ec2cd8029172a06ac1c580b28053000414e85610b82153c7c1863f010500260048029053a000401b832f0ad2203c1bf840b05a20b6201bc009005200dc00080e322364184412827d0166058a01bc29d049a18742ef806517161262014c009053a04ac126803522360cbc01487431a9e1dcc032849d036240ca01ac00100062a5c67c4029853a04ac06390370e8608ea004c29d05b604ac00492110052473418340299d7a002614e82df05b604ac0008009065e15a411c840b239a00a2004c29d05be0b6c0958001001208ec8cc91cd0ad2102c014c37f060d0026000802900060a7416d805322122a5c004802900022a5c001829d05be46d445180cd17d500a6014829d05b604ac000824d225e3a3c1fe402f83ee177a014c029053a0b6c029910922ae2fac47d40298052442414e82df05b604ac00091b5006a03348978ebb17d618fc5b2904900f500a614e82db0002000c54b8113152e000c02991090013286448b4001a17200a40008009053a093401791b5006e08ec19781a300061394209844f081210442b69073249e165c0204037805e46d485c80290002013c004829d0ad208fc02180031a82033c01b810316e20c9c3e784e5085606da01bc117240e22a44558865006e178c92440438ad2159427c848318b100be0238029217200bc000829d206617e450c808511a900be0698dd5048620ca014c0290046093476c8009005d00a6027829d0c9e090c62c40018ee6010c027829d0096029400082d9049643bc114929e8003012c0528009053a000419780431dca052411d837d172a0a74027824d07ae284c13f8101025643bc01440a5800216d414e832f0476010c0278009172a0df4772856d0292029409880e10495012e85c829d00020cbc11d8009029d0006000823906fa010c025804f060e03ca025c001227a3ec402180011dca08e41ef815a8003010c00082a50096058407982210fb903ce4848fb080970a7402190b9009645e4093835709c9012e14e80d502561d0a000c29d047200042b485650086013c87790dd060d010e027829d049a017c02c812f047e08f411c804b009a188c09b8119027a0c9c125874322f244cc0218147029603cc1f98db7036104f608c829d049a012c311823900b2013c0ef814110660b640a281150279050608c862300b2017c126814b208e471c09ed17922660fcc9184137825e04f40a3814b028208e41ef8136827b054c097823907be20cc09e814502b7260c02341539efe04be14e832f047642e4004812f029f068c00184e2825f056c14e832f00be013c004859d236a092c070812f02a604f40a74153825e167416d8141029f052413f836b0941052603a8427094104be2ce8e21253a23542db827e81c308ec13781d51b9649440f6404f8ffa013c042c44f08ae13a2027c04f05fe20cc14e82d90012051402f88250b5616dc2a281ed03ae000c1c487ba809f002402782fd0a9e192203dc07b10e501060208acd15822b3c56192b1158d01060208ae115da2bac5018e168083010404289c7162a171c57c408588ee) (q (ReplayFast.packedGroup 6 0x28b2021c2a90b9100ee00384e10076226c2fb82a903a63be201dc8a100a600cc456871f1c361cdc3c48ee1113e18742fb87fd00621904766852d114a14144324033855200cc01d80431116228414b804b1b7e4b1c44d886b046a0cd402a871f0e461bcc7328e67061a0d547379225114e140c44f40559b7e226c029c6d71139012e02188a10066107c02586dd1c363ac4867889f1dee226a025c03b008600cc38c835511164234432404380760aa40198097061d00ee01980150552001c57e88a9012e00e61738047039a05947cf4033800e00cc0e68047002a3af457a88a902aa02d47198f871f3e2bf201ace07021100ce00a82a9012e0dc438c88a8802b00cc00a87730552025c01c8035113d00e6039889a806b001c312803319f212cc01a86090552025c18888a0806b00541548033012e00d41b88e6f114d00d6154803306820aa4019842d012e1cba00ac035055200cc04b80071146228400a889c806b0aa402a80338c4a001c67c8033007200d43b9889d113e182423588730d6e1c2c266403990ae00d602381bf000e07341548035037e001c0e6862506061b246634033890e00cc0238007039a3d2c8724035855203e48bf8c35205a336a019c0470c4a0aa400381cd006606fc1744033808e001c44e917f078221ca00ac6050bd223ac8bf8515055a012c2ac8466800f001c75e80070ee60054031806100ba001c2bf859908c600840dc83e10006072c3718290802b001c00a85a5223a00cc13c8457016d00ce1ad8006802b00d42fe8dbb0b06001c7b483b909be00542cc8e330066008442b82791f0e00e444f83750696096c76a86c7024a144478b808505a60f642db83f1011e08644624039800e392401c4035800e15fc2cc8021006600d401cc42f239a010a01ac0071ed202d471980331f0e166413c857f0042137c00a828d04b6154476a8679024a13e40424033800e15fc2cc80210dc64734267800309f2111c1e5402b87d6030200ac015012e15fc003859909be048420a8e33016a3e1c1a58e49004210bc43340218b7e41bc1b440158afe001c26f81210ee613ac85c8193012205947198ebd06aa0dd42758091109a107c06c86d51742101404081f512b9001e26f8021000e005405580d7005600d401989f915b61ca45828ab90072311a019c0330c0a00d40198015015600ec05883ad14ed00ee0558033002a00d404b803b0056008408580d7246616242bf923b0b7e46e485484f717d500d6015802101ae0054003839d006602ac436889d11322294454846d0ae60e4c302810d1a8200d428382ab23ce121201acd4110da0e7402982b719da07bc694812f0c0a00d2029cc4321da04341d0812f18a100d615782b7234233b43b181ef244618ba015c333000e005405580d7006a0424029875d0e3e1cdc015806b12ea051c4fa406b8e3a1c1438f86ed07d20e4c28680bb12b1014e236839d11322ae44f48969156a025c07c81e300763fbc38f871d0e6e1c1436592670a0900d61998033002a02ac029889914e6025c01a405381560054019805308da035c03589e514fe222c1c9809705ce46fc77380ba80d702ac00a8033000e040c01ac41f0069014e53b889d02ae025c01ac107007500ce0039206804b032c0234021802a1052003c4df0042001c44c4021800e227406b8007114a02ac00a800710da21940f18f6c800f137c00a80ab01ae001c01987fd0006036c19981bb0a5a008404b8047022205541e7871d0e461aac0bf802513da01ac56840258c5a049a010c097004a2ab402389e904be288a00ac4eb002a00d4001802100a6024401984eb0042005401a800300a602440559207022e124c03e90290ba1008626f80350006409c00a80ab102e011c0b28021183e036404080fe8043052408580350042000a0a4c10b002a205c17381650afe16fc2ce8dd907e900d600a84df0156035c25584f7029200d440b8165008e0b9c0bc8333020e3f4a0a4c01509be02ac06b8abd16122b7c1c98148806b13dc00a810b015613ac01a814f01223a3c0a9815b17e643d42e6415b97e643d417181b30c060d54249841d0ba1054e27b801509be43e45fa414f89ee137c1a4901f0d4a446c5f54035802a042c26f80ab01ae25a45568ab508da15d401a916d155613542c8871f1c361dbc68589b3048229ca01ac4df09d600d40488e8f01b100d693790b7006a407a0a4c46d0be2366c23f815102ae1c1c80f89650dda203200ac4df0156035c44c88a5113a00542558f20802b137c44c80d7114a22741c98003002a205c8d98165083e0e8465a40158006014c00a87d0820f1c6c36f8232815702ac57a810715f2011c08380d702922bc453d814f09be2ac20a7c97111422b4c40b8dbd13e1052630288a101ae2bc44b884db045e364436d8e670f162124561919d15a6207455840ab8216041c06b84df029e409c8d980ab0742205c0b2837915f2011c5588c2f17360b9c45040ab829e041c8d984df204e035c0a48ad321d20e8427b88a102a61ff490787c51f0e02aa0a4c14915a5053e0838003097a3e740a7881706f205940c48914829f000c25e88a1020e3e7456984df01ae483420a81490fda053a0a9cb7314222c7c6de898e829f0f0c3de8e0b0881052647a886110ad041e0a490b9020d0526450801b0515041e04b88a0802b000c085801b0042) (ReplayFast.packedGroup 6 0x55c00381cd037600543128cf90c7a0f3412e89b7246e2afa015c00d000e019200ac035002a2c4c00380350afe00cc85c85990ee6390471985db007600ac021807306e6473419b90ef0166045416e87cf20c203ca015c03500663da43b990b90fb604a4296843f008601cc57a8b0b15d200ac565404580e6003402787cf036201dc1724043801a059407b8cbe8077001c01a8773099100d675e80330ffa014c01d84b1002a00d4026804309562be45878acf02462bb2021c0330ffa014c01d803506920ccc25880150afe011402182370b7619242ce82f3161e2a1c51b8615138d011603685be808700cc17f86490a5a1ff402983870c0600ec01a804d0962005421f8af9161e2b3c0258166807718740188386806b00cc029803b0afe001c022803505fe4734031859d010e010c2db84090c92094c70f8143036d010e01982ff00be0184006803b00a61ff41a4824d0afe16e41bf804300aa02cc0a282dd03da41d43594043801a001c20b8e1f0c661b844334035806a15fc003823703a2016460580b306c6010c01f405996da440400380590b69011601980530ffa0d242bf800706ee096c2ce8045046e16e402cc40909c101160198053007600d425887fd0692001c1bb857f04b635b4043859d04e6093403082b10b6e018c20680451c3e43ac0a28088808b003400380b3082e18cc62f8866806b011401a91cc80a73af402c80330ffa0d2400384e100a601ac073833f00db167409c406b80b6016400384e106ae1ff40ff8a9680a7001c75e8015160100ee00680330ffa0d240b28007039a005413883fe802b00cc32f803b0ffa0d2400a83790ffa0d2474e806a809b001c3c084e0808b15fc22a859b000e0d8c01f82370c9216ec021c1eb082e30c201ac57f000e02840218059010e00d2021c4550b36084c04f8ec8806b1384036853b0a150056019803b0ffa0d24258803515e6005409d8e22802b0054019803b0ffa0d2453d800d0f06360c93e8a2a806b00cc01d8007006a010c270859b246e114409a40438ffa0d24258865f049a15fc00380430c3a17cc01882d7010619041c38ecd09c211a4238912d08c2168c0268a96808700340038113015e2a0453a851714f100d6019803b0ffa0d2432f8015000e0bc461d80350086001c91b84e08087001c3fe834914ea285c2588a8105e2167432f8c3b0afe138453b86d70e3a1c342b18a790be600c416b838f152e039c19f40358b3a12c4006822f008a28c42c5895b144648dc5138a25006a15d45178e9f06fe0e5c82d403b800e2bf457a865f00660054006803b06660cec5418043039a011c0df815500a60d5403d4053a332030c6694043800e003400a803b06762a0c0328033001a005401d833b150609044e1859306662bd40218fb1047605449358ae903f228cc17b8d071615010e003800d002a00ec19d8a8315fa2bd41aa860702120a24814816f02ea2b2c29b8baa8077001c57e8af5001a00cc1268015008633740df804700762a0c14e8349048200044e184ed00a60d543038d75157204242649029092a0f1c56540539a6a0d945194043801a001c01d8065150500ee0038afd15ea00340228a32806700cc04d800c806700ec01980431d7a27e201dc00d012e014c00381cd006601fc4fc87fd066600ec3df4015802a00cc4ac4015a172001c4b98971002a25e475e897c802b00344b2804512b90036432889d002a17dc0318587001a19741998033113e21b40188349111608bc439800d113e1874450846d0ee63b34456883711490136073878d1f350056454801510da228400388a3010a215c045808f06920132047c01510da001c451826d0666013602688ac8117018c454801510da008c37e4085810a22a400a886d00c6161c85b82c300e61f42042c8a911421b5c70d8789217a22b40068773113d01fe01989f0801b001c450803310da00341aa88a324de222c03f8e6f114e184c04288a909660c4444d80731d6502161aa871880ff00cc436800d06aa49bc07d400d91420214019886d012a022c006888b0692060c195400d800e228c042808b1dea226404788ad001a1c441858007115a183c4518ef51132227472c8eb123d636ac1f2841f11360e8c227859b01323a0c3c0850b086e476c8e6809d00fd023e019886d0e32008c381408b811600cc436824d0e46399c76c83330692222c6f8887281172194019886d045e08ac4458ea310d60d247944085913a001c45188a1010a003470d8ef511321c443078dab0dae0e8c1e3889a810b228404288ad006621b4126808b06923b62045c03310da0934237888b083e01cc1b9889b10d621cc77587231cce3aac1998ed8810b021423784d70e46399c44588651bda21ca042c033217221b203ec41f197d01ae0b2813c80c7001c270405585821372029c007006614ba025c43915d9010e01989fc80770d9c01989de804b00cc1a48024806b16343c74033802a00cc0038afd00a622a2019c0430076001c1548097008e015457780350066012c08440558076001c029c2a9012e07347a58046806736ec00382a9012e00cc0454035855200ec04b8033000e1ff4045805300861ff419982a90076025c023803500761ff419984b114560aa404b804706ce0a54569928d15e60af43e98e2280a7001c56a800700662c04154803b012e011c577804b84be))) (q (q (ReplayFast.packedGroup 6 0x486416980a700b6031c1f78589007e00341c285c10a5a001c0d9835500ca061c27587490cc61e1c3c1806b1cca383c33d811b002a0182035cd1d10b2091405e403f801a001c00d803e80d3003400384f721ea06cc032802306ed0196003809723f2003a02fc4eb0d9a017a02ecb251a99015e12b800a807700ec450805710e63ed444e4057804622b2024cd410012015201fc023240d00f66188a090b8100a602e8046804f0594014401f8a86150401f40078052001c011802700fa10c489e813f235a40947c2837d003a03ac076823925520cbc100862300e5001e0138fbd003e001c83f86b2800f32fc0038046803f35347198029004e32fc023803d003e001a01ec04711160d841384027804e011c65f8c8f032e3532013c02700d6011a013c02920fe47ec3598029227a40dc65f802920fe2f5401e929323f620a400683851a3a170462e8c8f01ba34bc10880b90956358c62e83c901fa01e4013403d9ace00a40a681cb018a46cc89e8049005e092465f804700d63ef401e801900d1008e011800e803f01fc11c801e8053003400180470052063c01e806c8053003400180290fee011c01e8eb8805301c40068057000600f4032849b003200a4197407180ae00347ce800280cb175c10440579d72011a021c4290f1900e613d8257010e010a014c5690ad6019411c83df0865007e09986a11f09001e6a681991831001606683010f2e001c002801f0051001e3b98038800b1b240038d59000a149201cd2070d92001c3cb81171c5100a606682f5000e00a42f7808b0047008c7204029800e0bd418080290bba268c3aa89f90c1201ec36491e9095e1002014c0390e1600a44fc88ff13bd00a623785ef1f521dc471b840301be42b4519401f85ea02144fc89df019a0c0400f85dd0966205463c401f8666001c17a8029010a27e42f180890eaa023c02b860b0b02166401189df019a0c040878e3323d201c43a6852d05961bd4049801f13ed023e00382f5010a27e42f1808b9ece481a044cf01000d0216003834518f100a6003826906721492005c0850016010c4e380890ee2073c014899903e23ed44db4089808621ac8188954810f271c4dd89b51c3226ca042c0850fea271a042c0430cbe02144e1860503e238a44db408590d6010c32f89c312aa178c72384210051020e06a88d6800b05640028339052e155c2aa83130dbe46a2040c6590b2e0e2201bcdcb03aa188c1d7803680ff03140d28f85002e028a025c04b018e196203dd207000e1e5c36491b105e901e68548223056901766a68c190336323a017c4f7005d00c627583cb0976017a017c02f058a484c31b8031247e03d4007402f805e484c6a080311b5a41aa017d06b247e0934199814d00ba016c0e681a300560a74017832f0bb2082c2654077853a00240958e8b085d01ce022882d003101c60118d8080030004025401f803e2f92020c0110c7e0bf426291510092170201ec24d041100e6707867b1be5008e011803d007213d4001403d8c3e38cc1b88621008200f401940419c660dc40118621007205dc0018f9d06de187c30c83d300e201cc181800718fe047402040739c660dc431080230072000c7ce8009063604da038cd470152016c0b5404b8cb2129c40740399c660dc41b7866b0046187c30c84f9227a46cc21782768047186467c8023007212cc30c86211c5d00e60258039004618644bc90310ee238dc03882d515ea47ac5654071809618640e68f4b1239012e30c88a8807338cc1b881cd00963372011c621004639244dc4023807218844b785790c322ba42f1861f15ce28a42e9822b00e20ccc78d87790eee1afc732873f231a14b4572857d20ca05040f089ef04a2008c5578081113d01c6310803912de35041a3889e8073188401c406d803201546a0406b997e02fc647406584723dd2031c37924020df2003c0070d610186003884680bf001c0fd4059800e269202ac0071025014e0038c4a809f001c18f404d800e0cb2025c00718e5011600383508087001c4e24041800e24b201dc007115500e60038aea806b001c2724033800e139a015c0070fe1009632c80711dc500660038352802b40bc7f5895e801f001c082400d89c6001e2bf800f0b32006405a8e330632001c2078120800f00543128007001a003c00c90b91c6602d46608097039a0c0c3a4824f0601006600a8625001a003c2cc857f000e00940e690d30cda120c04b8f8f0bb60b74719801903461aca012c00f0b3215fc01281210a52103a012c00f002a1894003800d004a1dcc67c857f19ba06fc02386e30056219c3e784c9036202cc0648db7008a01e41ae402b801e00342cc857f060a1d4a012c0150c4a001c006800f19f201cc01c400f804a00ac007800d197e33745f9816d17aa41fc2544025802a1894003802b030e33e4007800d0066009401a86610ea500d6006802b012e003c00a857f22360b240718a970ece16ac92f40338afe00340158fe9012d00ae007800d008e3d2c00383bd0029003e00784870029003e00a800f005606ec312800719f2181453d804114ed003e00a802b001e409c7368625001a307c2ad8a22801f00547368605000e00340e681bb0c4a00cc26d803515a6362401d8bf7001e408482a87850b9e46ec8ce8ac2807748dc133400f80560054312800e806b001c52f4033801a) (ReplayFast.packedGroup 5 0x3adc20c88270071005600980010b82002c00680070266003c04b81c70392006c02f829d003e0e9c16e803d21c23dbc25040138002002c006800f000e11140e690d30502004a005c001001a001c007808d029600bc008824d053a41f401e8f8f00820d0c073843b0016080c12b4001801e034c000801120d61fd4085400181a600340078007002a16bc00b8445039a434c19b80970002020c3a1824d009e0f5c5098284802f005400380d3001a04cc2318457097e00a40078097038e0a741098034802b0e14006800f000e11140e690d30e2e004e04b829f00ad004601781cd227a00447c74001801e46d4000823a801b460c003400380060032004c161000e002418d80488013001c02387b1020201d407481628007001c001804701c20024080400580320c0c00280551a41002600180071f0e0024884804300c600ca004c003004e002400380e1008e01545e74003800e025c009800306360022001c01300be00cc2c0810b213a000c25d819d06ed004e02f803300261604085909d000612ec0ce8097000e446c53781b701d2125c416806f0f71004e02f80330b02042c84e80030976067404b824d000e446c255813100ea004c0b480ef007a324c45785c1025a0a9c296850901e2014416e860306660bcc00a895313b601642f18579023100560038003223601d4098810b012e017c84e8033097606b4009816901de00f46498de68027001c88d829d001241fc01e912f115e013c2e0808122660a9a003c00d002e011400e8019053a005402980210026001c8cd81a7039200d40e381c900260ea4085803d18221702010c01317e500763fa8006802f005400b8fbb0039005e04b8006802b0054003801b001900560128045047208fc18e8019002e00542b48565002600ac0168021006b30c4148402d800e074419b8035027e1e040b8402b802e03440698658804b001c00a80971f6200760158d40802f15a400b80cf0049005e0098866802b00340098023002a005c11c832306fa025c41980a5208240f408f8002802f008c2b4856506ee09ac010401586320112009c00d00460e14003809700ca004c32c801500ba196440782270e86012c06881b4802b008c1bb831900ed004e0328023027200340038015000607241c2805f213a43f400680150006001c04b804d034e0ea40d4829d065e0b4c02f8385213a0394416862300ca072412680170522089c5b29065002600b40194017801a000c00383a900be0e1484e80e50b82195c1ea855f20ad0056032800d000e017c1c2909d01ca006c04b84f7220612ec87a8033003a005c0d88581040a01a44168009229a060430186230666)) (q (ReplayFast.packedGroup 3 0x11140e690d3012e1d0c148829d05ba16741428dcb213e377a009c00501a2002c000800d001e001c011806d053a20cc01a82dd007a0c842ce801302be05740d0805f006200dc1424013801e001c006800b00da20cc1908001053a00f416e800501a200d4126859d001e0a8c0f6857d213e1d1c2b682851b2e00ca002c00b0002003400780070b8200540028f8300260a7400b82dc8027001400086590016003c05684dd00320ca2002c005001e005400085c100160034003829d05ba004c00bd18919e9004e006800b001e0a7416e824d000e358400a91b3227a004c01180010f1a17042be81e90382427c2848747245e) (ReplayFast.packedGroup 1 0x3b000a000400787f5000500160048001801e001c00081a306360044033806c8003003c003800d0002002c00280d10026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25396 : (runProg 6 (evenMask 217) (s25396,get4 s25396 0) p25396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h86 h91 h96 h106 h109 h111 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u113 := (R (R (R (R Z6706 u47 47) u64 64) u111 111) u128 128)
  have u61 := (R (R (R (R Z6707 u47 47) u64 64) u111 111) u128 128)
  have u125 := (R (R (R (R Z6708 u47 47) u64 64) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s25396 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4410,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),Z5364,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1948 u46 46),(R (R Z6981 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2981 121)⟩,⟨⟨Z248,(R (R Z4807 u78 78) u91 91),Z248,Z248⟩,⟨Z1179,(R (R Z5516 u32 32) u96 96),Z1179,Z1179⟩,⟨(R Z2159 u46 46),Z7248,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3337⟩,⟨⟨Z469,(R (R Z4958 u91 91) u109 109),Z469,Z469⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5637 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2576,Z7586,Z2576,Z2576⟩,Z3707⟩,⟨⟨(R Z676 u46 46),(R Z5135 u86 86),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1663 1),Z6716,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R u117 Z2782 117) 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z5429 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1990,Z7047,Z1990,Z1990⟩,(R u121 Z3037 121)⟩,⟨⟨Z327,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z327,Z327⟩,⟨(R u121 Z1271 121),(R Z5563 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2237 u111 111),(R (R Z7350 u47 47) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3427⟩,⟨⟨(R Z543 u91 91),(R (R Z4990 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1481,Z5697,Z1481,Z1481⟩,⟨Z2649,(R (R Z7694 u47 47) u111 111),Z2649,Z2649⟩,Z3739⟩,⟨⟨Z733,(R Z5217 u91 91),Z733,Z733⟩,⟨(R Z1764 u106 106),(R (R Z6776 u47 47) u111 111),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2844 117),(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4520,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R Z5455 u91 91),Z1082,Z1082⟩,⟨Z2032,(R (R Z7125 u47 47) u111 111),Z2032,Z2032⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z353 4),(R (R Z4859 u78 78) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1315,(R (R Z5599 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2276,(R (R Z7422 u64 64) u128 128),Z2276,Z2276⟩,Z3538⟩,⟨⟨(R u68 Z580 68),(R Z5031 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1517,Z5738,Z1517,Z1517⟩,⟨(R u120 Z2698 120),(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3791⟩,⟨⟨(R Z779 u32 32),(R (R Z5242 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1828 4),(R (R Z6847 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R u120 Z2910 120) u128 128),(R (R (R Z4137 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4751 u78 78) u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R (R Z5487 u91 91) u109 109),Z1151,Z1151⟩,⟨(R u120 Z2072 120),Z7179,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4908 u32 32) u86 86) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1340,Z1340⟩,⟨(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),Z7490,(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110)⟩,Z3611⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5094 u86 86) u91 91) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1569,(R Z5788 u106 106),Z1569,Z1569⟩,⟨(R u117 Z2737 117),(R (R Z7834 u47 47) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3858⟩,⟨⟨Z864,(R Z5320 u91 91),Z864,Z864⟩,⟨(R u68 Z1864 68),Z6910,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2946,Z4311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4426 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z5379 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u110 Z1952 110),(R (R Z6998 u47 47) u111 111),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z276 u78 78),(R (R Z4812 u78 78) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5521,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2189,(R (R Z7275 u47 47) u111 111),Z2189,Z2189⟩,Z3353⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4976,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1446 u96 96),(R (R Z5642 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2602,(R (R Z7604 u64 64) u128 128),Z2602,Z2602⟩,Z3713⟩,⟨⟨Z706,(R (R (R Z5149 u86 86) u106 106) u109 109),Z706,Z706⟩,⟨(R u65 Z1698 65),(R (R Z6730 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2806,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4450 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2007,Z7063,Z2007,Z2007⟩,Z3072⟩,⟨⟨Z332,(R (R (R Z4835 u32 32) u78 78) u96 96),Z332,Z332⟩,⟨Z1288,Z5585,Z1288,Z1288⟩,⟨(R Z2241 u111 111),Z7362,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3456⟩,⟨⟨(R u4 Z548 4),Z5005,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1495 u125 125),(R Z5708 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2663 u113 113),(R (R Z7711 u64 64) u128 128),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3759⟩,⟨⟨Z739,Z5224,Z739,Z739⟩,⟨Z1797,Z6788,Z1797,Z1797⟩,(R u117 Z2848 117),(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4578 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1097,(R Z5462 u91 91),Z1097,Z1097⟩,⟨(R Z2055 u56 56),(R (R Z7136 u64 64) u128 128),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z367 68),(R (R Z4867 u78 78) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,(R (R Z5603 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2289 u106 106),(R (R Z7443 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3563⟩,⟨⟨(R u68 Z587 68),Z5046,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,Z5752,Z1533,Z1533⟩,⟨(R u120 Z2705 120),(R (R Z7788 u47 47) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3806⟩,⟨⟨Z793,Z5259,Z793,Z793⟩,⟨(R u4 Z1836 4),(R (R Z6862 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2918 57),(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4767 u78 78) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,(R Z5500 u91 91),Z1156,Z1156⟩,⟨Z2083,Z7193,Z2083,Z2083⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u65 Z424 65),(R (R Z4924 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,(R (R Z5622 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),(R (R Z7511 u64 64) u128 128),(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,Z3671⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5115 u32 32) u86 86) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1573,Z5809,Z1573,Z1573⟩,⟨(R u117 Z2745 117),(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3862⟩,⟨⟨Z899,(R (R Z5340 u32 32) u96 96),Z899,Z899⟩,⟨(R u53 Z1879 53),Z6923,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2950 57),(R (R Z4330 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z5396 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u110 Z1961 110),(R (R Z7013 u47 47) u111 111),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z3012 57)⟩,⟨⟨Z291,(R Z4817 u78 78),Z291,Z291⟩,⟨(R (R Z1229 u86 86) u96 96),Z5539,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2213,(R (R Z7292 u64 64) u128 128),Z2213,Z2213⟩,Z3376⟩,⟨⟨Z514,(R (R (R Z4981 u32 32) u96 96) u106 106),Z514,Z514⟩,⟨(R Z1471 u61 61),(R (R Z5650 u32 32) u96 96),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2611 u113 113),(R (R Z7626 u64 64) u128 128),(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3722⟩,⟨⟨Z711,(R Z5191 u86 86),Z711,Z711⟩,⟨Z1712,(R (R Z6745 u47 47) u111 111),Z1712,Z1712⟩,(R u53 Z2820 53),(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4461 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2022,Z7076,Z2022,Z2022⟩,Z3076⟩,⟨⟨(R u4 Z339 4),(R Z4846 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1299,Z1299⟩,⟨Z2246,(R (R Z7367 u47 47) u111 111),Z2246,Z2246⟩,Z3471⟩,⟨⟨(R u4 Z557 4),(R Z5012 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1499 u125 125),(R Z5714 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2680,Z7733,Z2680,Z2680⟩,Z3775⟩,⟨⟨(R Z753 u111 111),Z5234,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1808,(R (R Z6803 u47 47) u111 111),Z1808,Z1808⟩,(R u120 Z2897 120),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4734 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,(R (R Z5472 u91 91) u106 106),Z1101,Z1101⟩,⟨Z2060,(R (R Z7151 u64 64) u128 128),Z2060,Z2060⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z4880 u78 78) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1330,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1330,Z1330⟩,⟨Z2293,Z7456,Z2293,Z2293⟩,Z3577⟩,⟨⟨Z599,(R (R Z5058 u86 86) u91 91),Z599,Z599⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5766 u106 106) u109 109),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2716,(R (R Z7805 u47 47) u111 111),Z2716,Z2716⟩,Z3830⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5285 u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1851 68),(R (R Z6875 u47 47) u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4798 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R Z5508 u91 91),Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4939 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1367,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1367,Z1367⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7530 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3683⟩,⟨⟨Z657,(R (R (R (R Z5119 u32 32) u86 86) u96 96) u109 109),Z657,Z657⟩,⟨Z1595,(R Z5821 u109 109),Z1595,Z1595⟩,(R u53 Z2758 53),Z3873⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1907 117),Z6937,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2954 57),(R Z4359 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4436 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z5420 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u110 Z1970 110),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u121 Z3026 121)⟩,⟨⟨Z304,(R (R (R Z4826 u32 32) u78 78) u96 96),Z304,Z304⟩,⟨(R u57 Z1245 57),(R Z5544 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2223,(R (R Z7304 u47 47) u111 111),Z2223,Z2223⟩,Z3417⟩,⟨⟨Z526,(R (R Z4985 u32 32) u96 96),Z526,Z526⟩,⟨Z1475,(R Z5671 u106 106),Z1475,Z1475⟩,⟨(R Z2635 u49 49),(R (R Z7670 u47 47) u111 111),(R Z2635 u49 49),(R Z2635 u49 49)⟩,Z3733⟩,⟨⟨Z719,(R (R (R Z5209 u32 32) u91 91) u96 96),Z719,Z719⟩,⟨(R Z1760 u106 106),(R (R Z6763 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u120 (R u117 Z2834 117) 120),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4466 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5446 u91 91) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2027 u111 111),Z7083,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3092⟩,⟨⟨(R u4 Z346 4),(R Z4854 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,(R (R Z5595 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2268,(R (R Z7387 u64 64) u128 128),Z2268,Z2268⟩,Z3503⟩,⟨⟨(R u4 Z564 4),(R Z5020 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,Z5720,Z1507,Z1507⟩,⟨(R u120 Z2693 120),(R (R Z7751 u47 47) u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3782⟩,⟨⟨(R Z757 u111 111),(R (R Z5238 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1816,(R (R Z6836 u47 47) u111 111),Z1816,Z1816⟩,(R (R u120 Z2906 120) u128 128),(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4741 u78 78) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z5478 u91 91),Z1135,Z1135⟩,⟨Z2065,(R (R Z7164 u47 47) u111 111),Z2065,Z2065⟩,(R u110 Z3203 110)⟩,⟨⟨Z387,(R Z4896 u78 78),Z387,Z387⟩,⟨Z1336,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1336,Z1336⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z7478 u64 64) u128 128),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3593⟩,⟨⟨Z615,(R (R (R Z5075 u32 32) u86 86) u96 96),Z615,Z615⟩,⟨Z1565,(R Z5776 u106 106),Z1565,Z1565⟩,⟨(R u53 Z2728 53),(R (R Z7822 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3839⟩,⟨⟨(R u65 Z845 65),Z5306,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),(R (R Z6898 u47 47) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2937 121),(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,(R (R Z5512 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2140,Z7220,Z2140,Z2140⟩,Z3323⟩,⟨⟨Z459,Z4949,Z459,Z459⟩,⟨Z1404,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1404,Z1404⟩,⟨(R u110 Z2495 110),(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3690⟩,⟨⟨Z664,(R (R (R Z5124 u32 32) u86 86) u96 96),Z664,Z664⟩,⟨(R (R Z1602 u91 91) u96 96),Z5852,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2762 53),Z3877⟩,⟨⟨Z944,(R (R Z5349 u32 32) u96 96),Z944,Z944⟩,⟨Z1924,(R (R Z6945 u64 64) u128 128),Z1924,Z1924⟩,(R u121 Z2974 121),(R (R Z4372 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4421 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),Z5372,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1949 u46 46),(R (R Z6989 u47 47) u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2999⟩,⟨⟨Z249,(R (R Z4808 u78 78) u91 91),Z249,Z249⟩,⟨Z1180,(R (R Z5518 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2160,(R (R Z7254 u47 47) u111 111),Z2160,Z2160⟩,Z3341⟩,⟨⟨(R Z487 u78 78),(R Z4964 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2581 u49 49),Z7588,(R Z2581 u49 49),(R Z2581 u49 49)⟩,Z3708⟩,⟨⟨(R Z677 u46 46),(R (R Z5140 u86 86) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1689 65),Z6718,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2784 117),Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4444 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1998 u47 47),(R (R Z7050 u47 47) u111 111),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z3039 121)⟩,⟨⟨Z328,(R (R (R Z4831 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨(R u121 Z1279 121),(R Z5565 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u111 111),(R (R Z7352 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3428⟩,⟨⟨(R Z544 u91 91),(R Z4994 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1484,Z5700,Z1484,Z1484⟩,⟨Z2658,(R (R Z7696 u64 64) u128 128),Z2658,Z2658⟩,Z3741⟩,⟨⟨Z734,(R Z5219 u91 91),Z734,Z734⟩,⟨Z1765,(R (R Z6778 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2845 117),(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4524 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R (R Z5456 u91 91) u109 109),Z1087,Z1087⟩,⟨Z2034,(R (R Z7127 u64 64) u128 128),Z2034,Z2034⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1316,Z1316⟩,⟨Z2278,(R (R Z7433 u64 64) u128 128),Z2278,Z2278⟩,Z3540⟩,⟨⟨(R u68 Z581 68),(R Z5033 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,Z5741,Z1518,Z1518⟩,⟨(R u120 Z2699 120),(R (R Z7775 u64 64) u128 128),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3799⟩,⟨⟨Z780,(R (R Z5244 u32 32) u96 96),Z780,Z780⟩,⟨(R u4 Z1831 4),Z6850,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R u120 Z2911 120) u128 128),(R (R (R Z4138 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,(R Z5492 u91 91),Z1153,Z1153⟩,⟨(R u120 Z2073 120),(R (R Z7185 u47 47) u111 111),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4913 u86 86) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1342,(R (R Z5618 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),Z7492,(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110)⟩,Z3613⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5101 u86 86) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1570,(R Z5794 u109 109),Z1570,Z1570⟩,⟨(R u117 Z2740 117),(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3859⟩,⟨⟨Z882,(R Z5324 u91 91),Z882,Z882⟩,⟨Z1865,(R (R Z6914 u47 47) u111 111),Z1865,Z1865⟩,(R u57 Z2947 57),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4428 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5381 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,Z7004,Z1954,Z1954⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5522 u106 106),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2198,(R (R Z7280 u47 47) u111 111),Z2198,Z2198⟩,Z3355⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4978,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1447,(R (R Z5644 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2607 u113 113),(R (R Z7609 u47 47) u111 111),(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3718⟩,⟨⟨Z707,(R (R Z5150 u86 86) u106 106),Z707,Z707⟩,⟨(R u65 Z1700 65),Z6734,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2817 53),Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4457 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2009,(R (R Z7065 u47 47) u111 111),Z2009,Z2009⟩,(R Z3073 u64 64)⟩,⟨⟨Z333,(R (R (R Z4836 u32 32) u78 78) u96 96),Z333,Z333⟩,⟨Z1289,(R (R Z5587 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2242,Z7363,Z2242,Z2242⟩,Z3458⟩,⟨⟨(R u4 Z551 4),Z5007,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1496 u125 125),(R (R Z5709 u106 106) u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2665 u113 113),(R (R Z7715 u47 47) u111 111),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3760⟩,⟨⟨Z743,(R Z5225 u106 106),Z743,Z743⟩,⟨Z1802,(R (R Z6790 u47 47) u111 111),Z1802,Z1802⟩,(R u120 Z2891 120),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4630 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,(R Z5463 u91 91),Z1098,Z1098⟩,⟨(R Z2056 u56 56),Z7139,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z371 68),(R Z4873 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1327,(R (R Z5605 u32 32) u96 96),Z1327,Z1327⟩,⟨(R Z2290 u106 106),(R (R Z7450 u47 47) u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3566⟩,⟨⟨(R u68 Z589 68),Z5049,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5758 u106 106),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2706,(R (R Z7790 u64 64) u128 128),Z2706,Z2706⟩,Z3808⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5265,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1837 4),(R (R Z6866 u47 47) u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2921 57),(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1157,(R Z5501 u91 91),Z1157,Z1157⟩,⟨(R u57 Z2086 57),Z7196,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3255⟩,⟨⟨(R u65 Z427 65),Z4925,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5623 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2454,(R (R Z7519 u47 47) u111 111),Z2454,Z2454⟩,Z3674⟩,⟨⟨Z653,(R (R (R Z5116 u32 32) u86 86) u96 96),Z653,Z653⟩,⟨(R Z1574 u32 32),Z5810,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u117 Z2751 117),Z3863⟩,⟨⟨(R Z911 u86 86),(R (R Z5341 u32 32) u96 96),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1885 53),Z6927,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2951 57),(R (R Z4338 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5405,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u110 Z1964 110),(R (R Z7019 u47 47) u111 111),(R u110 Z1964 110),(R u110 Z1964 110)⟩,(R u57 Z3013 57)⟩,⟨⟨Z301,(R (R Z4818 u78 78) u109 109),Z301,Z301⟩,⟨Z1235,Z5541,Z1235,Z1235⟩,⟨(R Z2215 u47 47),Z7298,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3382⟩,⟨⟨Z515,(R (R Z4982 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1472 u61 61),(R (R Z5651 u32 32) u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2613,(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),Z2613,Z2613⟩,Z3726⟩,⟨⟨Z713,(R Z5192 u86 86),Z713,Z713⟩,⟨Z1729,(R (R Z6747 u64 64) u128 128),Z1729,Z1729⟩,(R u53 Z2821 53),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4462 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2024 u111 111),Z7077,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3086⟩,⟨⟨(R u4 Z340 4),(R Z4847 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,(R (R Z5591 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2248,(R (R Z7369 u64 64) u128 128),Z2248,Z2248⟩,Z3472⟩,⟨⟨(R u4 Z560 4),(R (R Z5013 u106 106) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R Z5715 u106 106),Z1500,Z1500⟩,⟨Z2681,Z7735,Z2681,Z2681⟩,Z3776⟩,⟨⟨(R Z754 u111 111),(R (R Z5235 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1813,(R (R Z6815 u47 47) u111 111),Z1813,Z1813⟩,(R u120 Z2898 120),(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4736 u78 78) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1102,(R (R Z5473 u91 91) u109 109),Z1102,Z1102⟩,⟨Z2061,(R (R Z7155 u47 47) u111 111),Z2061,Z2061⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u68 Z378 68),(R (R Z4882 u78 78) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1331,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1331,Z1331⟩,⟨(R Z2294 u106 106),(R (R Z7458 u47 47) u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3585⟩,⟨⟨Z602,(R Z5059 u86 86),Z602,Z602⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5767 u106 106) u109 109),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z7815 u47 47) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3833⟩,⟨⟨(R u1 Z817 1),(R Z5289 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),(R (R Z6877 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2930 121),Z4266⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,(R (R Z5509 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u121 Z2125 121),Z7202,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z436,Z4941,Z436,Z436⟩,⟨Z1394,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1394,Z1394⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7538 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3684⟩,⟨⟨Z658,(R (R (R Z5120 u32 32) u86 86) u96 96),Z658,Z658⟩,⟨Z1599,(R Z5827 u109 109),Z1599,Z1599⟩,(R u53 Z2759 53),Z3874⟩,⟨⟨Z917,(R (R Z5345 u32 32) u96 96),Z917,Z917⟩,⟨(R u117 Z1909 117),Z6940,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2955 57),(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R (R Z5421 u91 91) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,(R (R Z7036 u64 64) u128 128),Z1973,Z1973⟩,(R u121 Z3027 121)⟩,⟨⟨Z315,(R (R (R Z4827 u32 32) u78 78) u96 96),Z315,Z315⟩,⟨(R u57 Z1248 57),(R Z5550 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R (R Z7306 u64 64) u128 128),Z2224,Z2224⟩,Z3420⟩,⟨⟨Z532,(R (R Z4986 u32 32) u96 96),Z532,Z532⟩,⟨Z1476,(R Z5682 u109 109),Z1476,Z1476⟩,⟨(R Z2639 u49 49),(R (R Z7675 u47 47) u111 111),(R Z2639 u49 49),(R Z2639 u49 49)⟩,Z3735⟩,⟨⟨Z722,(R Z5210 u91 91),Z722,Z722⟩,⟨Z1761,Z6770,Z1761,Z1761⟩,(R u120 (R u117 Z2835 117) 120),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4467 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5451 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2028 u111 111),(R (R Z7094 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3093⟩,⟨⟨(R u4 Z347 4),(R Z4856 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1311,(R (R Z5596 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2273,(R (R Z7389 u47 47) u111 111),Z2273,Z2273⟩,Z3527⟩,⟨⟨(R u4 Z566 4),(R Z5021 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1508,Z5722,Z1508,Z1508⟩,⟨Z2694,(R (R Z7756 u47 47) u111 111),Z2694,Z2694⟩,Z3786⟩,⟨⟨Z758,(R (R (R Z5239 u32 32) u96 96) u109 109),Z758,Z758⟩,⟨Z1817,(R (R Z6838 u64 64) u128 128),Z1817,Z1817⟩,(R (R u120 Z2907 120) u128 128),(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4744 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z5479 u91 91),Z1137,Z1137⟩,⟨(R u120 Z2066 120),(R (R Z7166 u64 64) u128 128),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u1 Z389 1),(R Z4897 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1337,Z1337⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7480 u47 47) u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3594⟩,⟨⟨Z620,(R (R Z5088 u86 86) u91 91),Z620,Z620⟩,⟨Z1566,(R Z5781 u106 106),Z1566,Z1566⟩,⟨(R u53 Z2729 53),(R (R Z7824 u47 47) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3840⟩,⟨⟨(R u65 Z849 65),Z5311,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),Z6901,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2938 121),Z4290⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4804 u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1176,Z1176⟩,⟨Z2145,Z7238,Z2145,Z2145⟩,Z3331⟩,⟨⟨Z461,Z4951,Z461,Z461⟩,⟨(R Z1415 u32 32),(R (R Z5633 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2498,(R (R Z7577 u64 64) u128 128),Z2498,Z2498⟩,Z3691⟩,⟨⟨Z666,(R (R (R Z5125 u32 32) u86 86) u96 96),Z666,Z666⟩,⟨(R Z1603 u96 96),Z5855,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2763 53),Z3878⟩,⟨⟨Z956,(R (R Z5350 u32 32) u96 96),Z956,Z956⟩,⟨Z1937,(R (R Z6968 u47 47) u111 111),Z1937,Z1937⟩,(R u121 Z2976 121),(R Z4382 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4422 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R Z5375 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1950 u46 46),(R (R Z6991 u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z3000 57)⟩,⟨⟨Z250,(R (R Z4810 u78 78) u91 91),Z250,Z250⟩,⟨Z1181,(R (R Z5519 u32 32) u96 96),Z1181,Z1181⟩,⟨(R Z2161 u46 46),(R (R Z7262 u47 47) u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3351⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4966 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5640 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R Z2582 u49 49),Z7597,(R Z2582 u49 49),(R Z2582 u49 49)⟩,Z3710⟩,⟨⟨(R Z678 u46 46),(R Z5146 u86 86),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1692 65),Z6725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2785 117),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4446 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2003 u47 47),Z7059,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3052⟩,⟨⟨Z329,(R (R (R Z4832 u32 32) u78 78) u96 96),Z329,Z329⟩,⟨(R u121 Z1280 121),Z5570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,(R (R Z7359 u47 47) u111 111),Z2239,Z2239⟩,Z3446⟩,⟨⟨(R Z545 u91 91),Z5001,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1485,Z5706,Z1485,Z1485⟩,⟨(R Z2660 u113 113),(R (R Z7702 u47 47) u111 111),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3756⟩,⟨⟨Z736,(R Z5220 u91 91),Z736,Z736⟩,⟨Z1782,Z6780,Z1782,Z1782⟩,(R u117 Z2846 117),(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4552,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R Z5459 u91 91),Z1088,Z1088⟩,⟨Z2052,Z7128,Z2052,Z2052⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z365 68),(R (R Z4863 u78 78) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1319,(R (R Z5601 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2285,Z7439,Z2285,Z2285⟩,Z3547⟩,⟨⟨(R u68 Z583 68),(R Z5034 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1519,Z5742,Z1519,Z1519⟩,⟨(R u120 Z2703 120),(R (R Z7779 u47 47) u111 111),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3801⟩,⟨⟨(R Z783 u32 32),(R (R Z5245 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1833 4),(R (R Z6853 u47 47) u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2914 57),(R (R (R Z4139 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1154,(R Z5496 u91 91),Z1154,Z1154⟩,⟨(R u120 Z2076 120),(R (R Z7187 u64 64) u128 128),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4920 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1346,(R (R Z5619 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),(R (R Z7500 u64 64) u128 128),(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,Z3620⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z5102 u32 32) u86 86) u96 96),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1571,Z5800,Z1571,Z1571⟩,⟨(R u117 Z2741 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3860⟩,⟨⟨Z885,(R (R Z5327 u32 32) u96 96),Z885,Z885⟩,⟨Z1871,(R (R Z6916 u64 64) u128 128),Z1871,Z1871⟩,(R u57 Z2948 57),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5387,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u110 Z1955 110),(R (R Z7006 u47 47) u111 111),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4815 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u120 Z1215 120),Z5531,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2210 u47 47),(R (R Z7284 u47 47) u111 111),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3357⟩,⟨⟨Z493,(R (R Z4979 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1469 u61 61),(R (R Z5645 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2608 u113 113),(R (R Z7615 u47 47) u111 111),(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3719⟩,⟨⟨Z708,(R (R Z5167 u86 86) u109 109),Z708,Z708⟩,⟨(R u65 Z1703 65),Z6741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2818 53),(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4458 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2010,(R (R Z7067 u64 64) u128 128),Z2010,Z2010⟩,(R Z3074 u64 64)⟩,⟨⟨Z334,(R (R (R Z4837 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1291,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1291,Z1291⟩,⟨Z2243,Z7364,Z2243,Z2243⟩,Z3465⟩,⟨⟨(R u4 Z554 4),Z5010,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1497 u125 125),(R Z5711 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2666,(R (R Z7720 u47 47) u111 111),Z2666,Z2666⟩,Z3762⟩,⟨⟨Z745,(R Z5227 u109 109),Z745,Z745⟩,⟨Z1803,(R (R Z6792 u64 64) u128 128),Z1803,Z1803⟩,(R u120 Z2892 120),Z4060⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4638 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1099,(R (R Z5464 u91 91) u106 106),Z1099,Z1099⟩,⟨Z2058,(R (R Z7142 u47 47) u111 111),Z2058,Z2058⟩,Z3158⟩,⟨⟨(R u68 Z372 68),(R Z4874 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1328,(R (R Z5606 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2291 u106 106),(R (R Z7452 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3570⟩,⟨⟨(R u68 Z590 68),Z5050,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5760 u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u120 Z2709 120),(R (R (R (R Z7795 u47 47) u64 64) u111 111) u128 128),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3809⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5267,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u4 Z1838 4),(R (R Z6871 u47 47) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2922 57),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R Z5506 u91 91),Z1158,Z1158⟩,⟨(R u57 Z2089 57),Z7197,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,(R (R Z5624 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2472,(R (R Z7521 u64 64) u128 128),Z2472,Z2472⟩,Z3675⟩,⟨⟨Z654,(R (R (R (R Z5117 u32 32) u86 86) u96 96) u106 106),Z654,Z654⟩,⟨Z1593,Z5815,Z1593,Z1593⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3866⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1900 117),(R (R Z6929 u47 47) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2952 57),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4434 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5417,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u110 Z1965 110),(R (R Z7028 u47 47) u111 111),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z3014 57)⟩,⟨⟨Z302,(R Z4823 u78 78),Z302,Z302⟩,⟨(R u57 Z1239 57),(R Z5542 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z7300,Z2217,Z2217⟩,Z3385⟩,⟨⟨Z517,(R (R (R Z4983 u32 32) u96 96) u109 109),Z517,Z517⟩,⟨(R Z1473 u61 61),(R (R Z5652 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2623,Z7643,Z2623,Z2623⟩,Z3727⟩,⟨⟨Z716,(R Z5193 u91 91),Z716,Z716⟩,⟨Z1734,Z6751,Z1734,Z1734⟩,(R u53 Z2822 53),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4464 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2025 u111 111),(R (R Z7079 u47 47) u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3087⟩,⟨⟨(R u4 Z341 4),(R Z4848 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,(R (R Z5592 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2254,(R (R Z7374 u47 47) u111 111),Z2254,Z2254⟩,Z3489⟩,⟨⟨(R u4 Z561 4),(R Z5014 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,(R Z5716 u106 106),Z1505,Z1505⟩,⟨(R Z2691 u56 56),(R (R Z7738 u47 47) u111 111),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3778⟩,⟨⟨(R Z755 u111 111),(R (R Z5236 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1814,(R (R Z6817 u64 64) u128 128),Z1814,Z1814⟩,(R u120 Z2901 120),(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4737 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R Z5474 u91 91),Z1129,Z1129⟩,⟨(R u120 Z2062 120),(R (R Z7160 u47 47) u111 111),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4889 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1334,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1334,Z1334⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z7460 u64 64) u128 128),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3589⟩,⟨⟨Z603,(R (R (R Z5060 u32 32) u86 86) u96 96),Z603,Z603⟩,⟨Z1553,(R Z5769 u106 106),Z1553,Z1553⟩,⟨(R u53 Z2724 53),(R (R (R (R Z7816 u47 47) u64 64) u111 111) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3835⟩,⟨⟨(R u65 Z840 65),(R Z5290 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2933 121),Z4270⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4801 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,(R (R Z5510 u32 32) u96 96),Z1164,Z1164⟩,⟨(R (R Z2131 u106 106) u109 109),Z7208,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z440,(R Z4944 u109 109),Z440,Z440⟩,⟨Z1398,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1398,Z1398⟩,⟨(R u110 Z2491 110),(R (R Z7558 u47 47) u111 111),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3686⟩,⟨⟨Z660,(R (R (R Z5121 u32 32) u86 86) u96 96),Z660,Z660⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5836 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2760 53),Z3875⟩,⟨⟨Z935,(R (R Z5346 u32 32) u96 96),Z935,Z935⟩,⟨(R u117 Z1913 117),Z6941,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2956 57),(R (R Z4369 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z5422 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,Z7038,Z1977,Z1977⟩,(R u121 Z3028 121)⟩,⟨⟨Z316,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z316,Z316⟩,⟨(R u121 Z1268 121),Z5556,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,(R (R Z7317 u47 47) u111 111),Z2225,Z2225⟩,Z3422⟩,⟨⟨(R Z540 u91 91),(R (R Z4988 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1478,(R Z5684 u109 109),Z1478,Z1478⟩,⟨Z2645,(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),Z2645,Z2645⟩,Z3737⟩,⟨⟨(R Z729 u47 47),(R (R Z5212 u91 91) u106 106),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1762 u106 106),Z6772,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u120 (R u117 Z2836 117) 120),(R (R Z4012 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4468 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5453 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2029 u111 111),Z7096,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3094⟩,⟨⟨(R u4 Z351 4),(R Z4857 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1313,(R (R Z5597 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2274,(R (R Z7391 u64 64) u128 128),Z2274,Z2274⟩,Z3530⟩,⟨⟨(R u68 Z574 68),Z5027,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,(R Z5729 u109 109),Z1509,Z1509⟩,⟨Z2696,(R (R Z7760 u47 47) u111 111),Z2696,Z2696⟩,Z3787⟩,⟨⟨Z759,(R (R Z5240 u32 32) u96 96),Z759,Z759⟩,⟨(R u4 Z1825 4),Z6839,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2908 120),Z4103⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4748 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1141,(R Z5480 u91 91),Z1141,Z1141⟩,⟨(R u120 Z2068 120),(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4902 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1338,Z1338⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3595⟩,⟨⟨Z637,(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96),Z637,Z637⟩,⟨Z1567,(R Z5782 u106 106),Z1567,Z1567⟩,⟨(R u53 Z2735 53),(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3841⟩,⟨⟨(R u65 Z851 65),Z5312,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),Z6902,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2944 121),Z4302⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R (R Z5514 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2151,Z7243,Z2151,Z2151⟩,Z3333⟩,⟨⟨Z462,(R (R (R Z4953 u32 32) u91 91) u96 96),Z462,Z462⟩,⟨Z1435,(R (R Z5635 u32 32) u96 96),Z1435,Z1435⟩,⟨(R (R Z2505 u111 111) u128 128),Z7578,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3692⟩,⟨⟨Z669,(R (R (R Z5126 u32 32) u86 86) u96 96),Z669,Z669⟩,⟨(R (R Z1604 u91 91) u96 96),Z5862,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u120 (R u117 Z2780 117) 120),Z3879⟩,⟨⟨(R Z964 u91 91),(R (R Z5351 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1945 u46 46),(R (R Z6970 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2977 121),(R Z4390 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4424 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z5376 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,Z6992,Z1951,Z1951⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4811 u78 78) u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1182,(R (R Z5520 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2162 u46 46),(R (R Z7264 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3352⟩,⟨⟨(R Z490 u106 106),(R Z4971 u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5641 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R Z2585 u49 49),(R (R Z7602 u47 47) u111 111),(R Z2585 u49 49),(R Z2585 u49 49)⟩,Z3712⟩,⟨⟨Z705,(R Z5147 u86 86),Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R Z6728 u47 47) u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2787 117),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4447 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2004,Z7061,Z2004,Z2004⟩,Z3062⟩,⟨⟨Z330,(R (R (R Z4833 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨(R Z1282 u91 91),Z5576,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2240 u111 111),(R (R Z7361 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3451⟩,⟨⟨Z546,(R Z5004 u109 109),Z546,Z546⟩,⟨Z1487,Z5707,Z1487,Z1487⟩,⟨(R Z2661 u113 113),(R (R Z7709 u47 47) u111 111),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3758⟩,⟨⟨Z737,(R (R Z5222 u32 32) u96 96),Z737,Z737⟩,⟨Z1796,Z6787,Z1796,Z1796⟩,(R u117 Z2847 117),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4566 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1090,(R Z5461 u91 91),Z1090,Z1090⟩,⟨(R Z2053 u56 56),(R (R Z7134 u47 47) u111 111),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3102⟩,⟨⟨(R u68 Z366 68),(R (R Z4865 u78 78) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,(R (R Z5602 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2287,(R (R Z7441 u47 47) u111 111),Z2287,Z2287⟩,Z3548⟩,⟨⟨(R u68 Z586 68),(R Z5035 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1520,Z5745,Z1520,Z1520⟩,⟨(R u120 Z2704 120),(R (R Z7784 u47 47) u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3803⟩,⟨⟨Z791,(R (R Z5246 u32 32) u96 96),Z791,Z791⟩,⟨(R u4 Z1834 4),(R (R Z6855 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2917 57),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4765 u78 78) u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1155,(R Z5498 u91 91),Z1155,Z1155⟩,⟨Z2078,Z7191,Z2078,Z2078⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4921,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1347,(R (R Z5620 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),Z7501,(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110)⟩,Z3641⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5114 u86 86),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1572,Z5806,Z1572,Z1572⟩,⟨(R u117 Z2744 117),(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3861⟩,⟨⟨Z894,Z5339,Z894,Z894⟩,⟨(R u53 Z1874 53),Z6917,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2949 57),(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z5390 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u110 Z1959 110),(R (R Z7008 u64 64) u128 128),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u57 Z3011 57)⟩,⟨⟨Z281,(R (R Z4816 u78 78) u106 106),Z281,Z281⟩,⟨(R u120 Z1218 120),(R Z5532 u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2212 u47 47),(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3373⟩,⟨⟨Z512,(R (R Z4980 u32 32) u96 96),Z512,Z512⟩,⟨(R Z1470 u61 61),(R (R Z5646 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2609 u113 113),(R (R Z7620 u47 47) u111 111),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3721⟩,⟨⟨Z710,(R (R Z5171 u86 86) u109 109),Z710,Z710⟩,⟨(R Z1706 u113 113),Z6743,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2819 53),(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4460 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2016,Z7071,Z2016,Z2016⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z4844 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1294,(R (R Z5589 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2245,Z7365,Z2245,Z2245⟩,Z3469⟩,⟨⟨(R u4 Z555 4),Z5011,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1498 u125 125),(R Z5712 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2668,(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),Z2668,Z2668⟩,Z3763⟩,⟨⟨Z752,Z5232,Z752,Z752⟩,⟨Z1805,Z6795,Z1805,Z1805⟩,(R u120 Z2895 120),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4726,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,(R (R Z5466 u91 91) u106 106),Z1100,Z1100⟩,⟨(R u120 Z2059 120),(R (R Z7144 u64 64) u128 128),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z4875 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1329,(R (R Z5607 u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2292 u106 106),Z7455,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3575⟩,⟨⟨(R u68 Z592 68),Z5056,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5761 u106 106) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u120 Z2710 120),(R (R Z7800 u47 47) u111 111),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3823⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5277 u109 109),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u68 Z1848 68),(R (R Z6873 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2928 57),(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4793 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,(R Z5507 u91 91),Z1160,Z1160⟩,⟨(R u57 Z2095 57),(R (R Z7199 u47 47) u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z4937 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1364,Z1364⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7522,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3677⟩,⟨⟨Z655,(R (R (R Z5118 u32 32) u86 86) u96 96),Z655,Z655⟩,⟨Z1594,Z5816,Z1594,Z1594⟩,Z2753,Z3868⟩,⟨⟨Z914,(R (R Z5343 u32 32) u96 96),Z914,Z914⟩,⟨(R u117 Z1903 117),(R (R Z6931 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2953 57),(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4435 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R (R Z7030 u64 64) u128 128),Z1966,Z1966⟩,(R u57 Z3015 57)⟩,⟨⟨Z303,(R Z4825 u78 78),Z303,Z303⟩,⟨(R u57 Z1242 57),(R (R Z5543 u106 106) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z7302,Z2219,Z2219⟩,Z3413⟩,⟨⟨Z523,(R (R Z4984 u32 32) u96 96),Z523,Z523⟩,⟨Z1474,Z5662,Z1474,Z1474⟩,⟨(R Z2634 u49 49),(R (R Z7659 u64 64) u128 128),(R Z2634 u49 49),(R Z2634 u49 49)⟩,Z3729⟩,⟨⟨Z717,(R (R Z5195 u32 32) u96 96),Z717,Z717⟩,⟨Z1744,(R (R Z6761 u47 47) u111 111),Z1744,Z1744⟩,(R u120 (R u117 Z2833 117) 120),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4465 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,(R (R Z7081 u64 64) u128 128),Z2026,Z2026⟩,Z3088⟩,⟨⟨(R u4 Z345 4),(R (R Z4849 u78 78) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,(R (R Z5593 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2267,(R (R Z7380 u47 47) u111 111),Z2267,Z2267⟩,Z3501⟩,⟨⟨(R u4 Z563 4),(R Z5019 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1506,(R Z5717 u109 109),Z1506,Z1506⟩,⟨(R Z2692 u56 56),(R (R Z7740 u64 64) u128 128),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3780⟩,⟨⟨(R Z756 u111 111),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1815,Z6834,Z1815,Z1815⟩,(R u120 Z2904 120),Z4080⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5476 u91 91),Z1134,Z1134⟩,⟨(R u120 Z2064 120),(R (R Z7162 u64 64) u128 128),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨Z384,(R Z4891 u78 78),Z384,Z384⟩,⟨Z1335,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1335,Z1335⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z7465 u47 47) u111 111),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3591⟩,⟨⟨Z609,(R Z5072 u86 86),Z609,Z609⟩,⟨Z1564,(R Z5773 u106 106),Z1564,Z1564⟩,⟨(R u53 Z2725 53),(R (R Z7820 u47 47) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3837⟩,⟨⟨(R u65 Z843 65),(R Z5291 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),Z6895,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2934 121),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4802 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1165,Z1165⟩,⟨Z2138,Z7217,Z2138,Z2138⟩,Z3321⟩,⟨⟨Z446,Z4945,Z446,Z446⟩,⟨Z1403,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1403,Z1403⟩,⟨(R u110 Z2493 110),(R (R Z7560 u64 64) u128 128),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3689⟩,⟨⟨Z663,(R (R (R Z5122 u32 32) u86 86) u96 96),Z663,Z663⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5837 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2761 53),Z3876⟩,⟨⟨Z938,(R (R Z5347 u32 32) u96 96),Z938,Z938⟩,⟨(R Z1919 u109 109),(R (R Z6943 u47 47) u111 111),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2973 121),(R (R Z4370 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z5428 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,Z7042,Z1984,Z1984⟩,(R u121 Z3036 121)⟩,⟨⟨Z317,(R (R (R Z4829 u32 32) u78 78) u96 96),Z317,Z317⟩,⟨(R u121 Z1270 121),Z5558,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u111 111),Z7348,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3425⟩,⟨⟨Z541,(R (R Z4989 u32 32) u96 96),Z541,Z541⟩,⟨Z1479,(R Z5686 u109 109),Z1479,Z1479⟩,⟨Z2647,Z7688,Z2647,Z2647⟩,Z3738⟩,⟨⟨Z732,(R (R Z5214 u91 91) u109 109),Z732,Z732⟩,⟨(R Z1763 u106 106),Z6774,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2843 117),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4516 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5454 u91 91) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,Z7120,Z2030,Z2030⟩,Z3098⟩,⟨⟨(R u4 Z352 4),(R Z4858 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1314,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1314,Z1314⟩,⟨Z2275,(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),Z2275,Z2275⟩,Z3531⟩,⟨⟨(R u68 Z577 68),(R Z5030 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1510,(R Z5731 u109 109),Z1510,Z1510⟩,⟨(R u120 Z2697 120),(R (R Z7762 u64 64) u128 128),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3789⟩,⟨⟨Z762,(R (R Z5241 u32 32) u96 96),Z762,Z762⟩,⟨(R u4 Z1827 4),(R (R Z6845 u47 47) u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R u120 Z2909 120) u128 128),Z4119⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4750 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R Z5481 u91 91) u109 109),Z1146,Z1146⟩,⟨(R u120 Z2070 120),Z7173,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3211⟩,⟨⟨(R u1 Z398 1),(R Z4903 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1339,Z1339⟩,⟨(R u110 Z2388 110),(R (R Z7488 u64 64) u128 128),(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3596⟩,⟨⟨Z639,(R (R (R Z5092 u86 86) u91 91) u106 106),Z639,Z639⟩,⟨Z1568,(R Z5787 u106 106),Z1568,Z1568⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R Z7832 u64 64) u128 128),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩,Z3854⟩,⟨⟨(R Z859 u113 113),(R (R (R Z5314 u32 32) u91 91) u96 96),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u68 Z1863 68),Z6908,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),Z4309⟩⟩,⟨⟨⟨Z225,(R (R Z4806 u78 78) u91 91),Z225,Z225⟩,⟨Z1178,(R (R Z5515 u32 32) u96 96),Z1178,Z1178⟩,⟨(R Z2157 u46 46),(R (R Z7245 u47 47) u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3335⟩,⟨⟨Z464,(R Z4954 u91 91),Z464,Z464⟩,⟨Z1436,(R (R Z5636 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2560,Z7580,Z2560,Z2560⟩,Z3694⟩,⟨⟨(R Z675 u46 46),(R (R Z5128 u86 86) u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1659,Z5868,Z1659,Z1659⟩,(R u120 (R u117 Z2781 117) 120),Z3880⟩,⟨⟨Z966,Z5362,Z966,Z966⟩,⟨(R Z1946 u46 46),(R (R Z6979 u47 47) u111 111),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2979 121),Z4398⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25396 ok25396)
