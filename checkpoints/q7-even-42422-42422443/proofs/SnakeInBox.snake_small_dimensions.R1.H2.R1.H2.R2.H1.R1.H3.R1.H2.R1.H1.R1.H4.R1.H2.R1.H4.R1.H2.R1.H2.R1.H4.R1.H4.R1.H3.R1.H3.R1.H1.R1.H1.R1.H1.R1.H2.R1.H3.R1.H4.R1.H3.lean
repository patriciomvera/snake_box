import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s20914 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7527055295275178770462) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 7969930265536739541004) (lf 11342766243) (lf 11342766243)) (node (lf 1679437) (lf 120958090985520) (lf 1679437) (lf 1679437)) (lf 134155989614776)) (node (node (lf 13624270987) (lf 119858445107246) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 5903633724897170210836) (lf 1433647) (lf 1433647)) (lf 745555) (lf 3457325)) (node (node (lf 12013723795) (lf 102262903799866) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1044916484390502420) (lf 103915996881045) (lf 103915996881045)) (lf 14832836769) (lf 3391859)) (node (node (lf 1279055281669775380) (lf 5903597691702104670220) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 14161584323) (lf 7674692299359418548256) (lf 14161584323) (lf 14161584323)) (lf 7584194661) (lf 117656804900950))) (node (node (node (lf 1597587) (lf 10604118046) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 6789077437138304417806) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 7674728343549600366652) (lf 121510062301325) (lf 121510062301325)) (lf 14093884496544365527102)) (node (node (lf 918828891447050372) (lf 117659824472116) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105872015) (lf 8560009907512451268628) (lf 105015105872015) (lf 105015105872015)) (lf 1761367) (lf 3506491)) (node (node (lf 84023517546404981246148614) (lf 14362312790) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622761) (lf 747680007824130070) (lf 12416622761) (lf 12416622761)) (lf 107598678076771388835266596) (lf 3408255)) (node (node (lf 10805829775) (lf 7674512144379207122956) (lf 10805829775) (lf 10805829775)) (node (lf 1630279) (lf 936836689732173856) (lf 1630279) (lf 1630279)) (lf 7584210991) (lf 1026919677798285340))) (node (node (node (lf 1171591) (lf 1026907583976079390) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 6789140487533087719438) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784527) (lf 990899682912272446) (lf 52232238784527) (lf 52232238784527)) (lf 3162383)) (node (node (lf 7600842263877932630150) (lf 12482723894) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 990888684977258516) (lf 797232803100295312) (lf 797232803100295312)) (lf 14564384969) (lf 3260753)) (node (node (lf 3825410069) (lf 981897975981359182) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 855766398881218582) (lf 1548349) (lf 1548349)) (lf 15570878630) (lf 86870345105438)) (node (node (lf 10805829777) (lf 990879888347234316) (lf 10805829777) (lf 10805829777)) (node (lf 5973286983) (lf 7969840206738331500580) (lf 5973286983) (lf 5973286983)) (lf 974931) (lf 102262903357468))) (node (node (node (lf 1253509) (lf 11543740460) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 7969840194643703595022) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 8560262135479863541828) (lf 1712209) (lf 1712209)) (lf 3522847)) (node (node (lf 14026940559) (lf 981902372551442486) (lf 14026940559) (lf 14026940559)) (node (lf 29140480991253) (lf 7674701299961603538964) (lf 29140480991253) (lf 29140480991253)) (lf 1126020867820241098) (lf 3539291)) (node (node (lf 12550660243) (lf 1130507970812559392) (lf 12550660243) (lf 12550660243)) (node (lf 34638576148527) (lf 6936723457217891975200) (lf 34638576148527) (lf 34638576148527)) (lf 909411) (lf 13825515598)) (node (node (lf 88253503491431971867082756) (lf 7010609501709550452748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 990896382766727206) (lf 15638077641) (lf 15638077641)) (lf 7852564533) (lf 113257214492700)))) (node (node (node (node (lf 548875) (lf 810734801861902366) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 120955675066380) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 990895284463042616) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1007675)) (node (node (lf 24740957888523) (lf 918829989817319470) (lf 24740957888523) (lf 24740957888523)) (node (lf 34637770711055) (lf 7969669061156398088212) (lf 34637770711055) (lf 34637770711055)) (lf 14698602707) (lf 3260721)) (node (node (lf 1220629) (lf 119860458373196) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 6936696430122569564182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1777873) (lf 3449251)) (node (node (lf 18144022421519) (lf 6936615359831718608908) (lf 18144022421519) (lf 18144022421519)) (node (lf 945866985711370435) (lf 8560136014899087638560) (lf 945866985711370435) (lf 945866985711370435)) (lf 8389501029) (lf 10603446300))) (node (node (node (lf 172037) (lf 7896125284738862252062) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 7969669057857863204878) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 7969885255928744820796) (lf 130305886822541) (lf 130305886822541)) (lf 3416479)) (node (node (lf 81604190059559036492267526) (lf 12080611380) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 7674584206371291693076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 52232641372183) (lf 3547567)) (node (node (lf 118208171532435) (lf 14630748250) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665770) (lf 6936804516513626652694) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 134705812644005) (lf 3539327)) (node (node (lf 105014166282383) (lf 6124994649384040972300) (lf 105014166282383) (lf 105014166282383)) (node (lf 12027664488512367419398) (lf 1044956070567280672) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1958063) (lf 442396))) (node (node (node (lf 598023) (lf 95669054717996) (lf 598023) (lf 598023)) (node (lf 12550758539) (lf 8560027918612425900046) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 936853182406590526) (lf 114912858300615) (lf 114912858300615)) (lf 3178773)) (node (node (lf 2214731791) (lf 13825065014) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 7674674278363839266836) (lf 1466419) (lf 1466419)) (lf 14564384921) (lf 3490133)) (node (node (lf 5973155865) (lf 117656066588758) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 936831192174034966) (lf 68723570860077) (lf 68723570860077)) (lf 62129454227497) (lf 1026915279751708679)) (node (node (lf 2885984291) (lf 7969732107153134878732) (lf 2885984291) (lf 2885984291)) (node (lf 7047028805) (lf 6789194543922755797030) (lf 7047028805) (lf 7047028805)) (lf 679987) (lf 14362001436))) (node (node (node (lf 1646737) (lf 981879284283686956) (lf 1646737) (lf 1646737)) (node (lf 130304812916909) (lf 7305766415188206534670) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843418129) (lf 990910678565584966) (lf 62127843418129) (lf 62127843418129)) (lf 3277089)) (node (node (lf 11879587985) (lf 112162668904506) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 8560145015501272629268) (lf 33538661720085) (lf 33538661720085)) (lf 69825364451415) (lf 3375461)) (node (node (lf 14698373279) (lf 1130506872374657072) (lf 14698373279) (lf 14698373279)) (node (lf 69823216705583) (lf 7010555469509138186272) (lf 69823216705583) (lf 69823216705583)) (lf 614443) (lf 1089648)) (node (node (lf 99517413499043) (lf 990895281510252556) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302231115) (lf 7231970450385677025328) (lf 5302231115) (lf 5302231115)) (lf 16443547829) (lf 117655261069340)))) (node (node (node (node (lf 1335429) (lf 963857187447685150) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 7010429358823966933006) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 120958627856440) (lf 114912724082829) (lf 114912724082829)) (lf 14020088513050675347516)) (node (node (lf 80999653353768227677749252) (lf 95665834033198) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 6493974571253223391252) (lf 97318524510351) (lf 97318524510351)) (lf 14698569875) (lf 3522869)) (node (node (lf 810731505810817156) (lf 13691240524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930791) (lf 7969714098252183502870) (lf 34638441930791) (lf 34638441930791)) (lf 120960776274080) (lf 3391869)) (node (node (lf 52229017165839) (lf 990869992742436876) (lf 52229017165839) (lf 52229017165839)) (node (lf 112713432342723) (lf 7969849211738563002400) (lf 112713432342723) (lf 112713432342723)) (lf 8389500973) (lf 1026907583170199580))) (node (node (node (lf 1220741) (lf 927828392979054622) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 6789122473134578204686) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 990906279847919676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3211529)) (node (node (lf 96217938927759) (lf 7896134304032744914996) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 6789149498030877360148) (lf 1450033) (lf 1450033)) (lf 118211661586583) (lf 3342661)) (node (node (lf 963857191877664902) (lf 15301853284) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11585104751532957909034) (lf 7010609507207108591638) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1099005867796758692) (lf 10603446277)) (node (node (lf 105014031999119) (lf 7969669056758351577100) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393151171) (lf 6936768495413189017636) (lf 118211393151171) (lf 118211393151171)) (lf 13577312605488510992464) (lf 7516635164))) (node (node (node (lf 598041) (lf 11543167020) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 7674638246268285353998) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967695) (lf 1044939574134685758) (lf 131405666967695) (lf 131405666967695)) (lf 3326229)) (node (node (lf 3288473613) (lf 917558) (lf 3288473613) (lf 3288473613)) (node (lf 92484965266054652776169490) (lf 7010609506107596963860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12765696389844703002698) (lf 3277145)) (node (node (lf 14563877015) (lf 138001326563388) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810909) (lf 1044917583902130198) (lf 68723570810909) (lf 68723570810909)) (lf 1908937) (lf 98964502642693)) (node (node (lf 12013838499) (lf 6936768482219049484300) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 6936804525309719674918) (lf 13490512069) (lf 13490512069)) (lf 2056403) (lf 1015836))) (node (node (node (lf 7379454317793767374980) (lf 918829986595913774) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 7305793436785970806798) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 972891875030270032) (lf 14027448525) (lf 14027448525)) (lf 3227941)) (node (node (lf 1204243) (lf 125356808634426) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 891794096388620308) (lf 101716973740181) (lf 101716973740181)) (lf 69825364451359) (lf 3309929)) (node (node (lf 119857371824266) (lf 882808887701962812) (lf 119857371824266) (lf 119857371824266)) (node (lf 69823216672799) (lf 6936804522011184791584) (lf 69823216672799) (lf 69823216672799)) (lf 1941707) (lf 1106044)) (node (node (lf 6641602578041397330052) (lf 7674701295563557027852) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980291) (lf 990895283926171696) (lf 13758980291) (lf 13758980291)) (lf 2007273) (lf 125352647884828)))) (node (node (node (node (lf 1204363) (lf 113260301500446) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 666610816484802574) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 7969849227131725791292) (lf 121510062301381) (lf 121510062301381)) (lf 1711436585663037500)) (node (node (lf 112711552868493) (lf 102266661453876) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155279) (lf 7674566191972782178324) (lf 105015240155279) (lf 105015240155279)) (lf 1531287650886631492) (lf 3359035)) (node (node (lf 98966248267908) (lf 13825441870) (lf 98966248267908) (lf 98966248267908)) (node (lf 34638307581975) (lf 6789149499130388987926) (lf 34638307581975) (lf 34638307581975)) (lf 1876069) (lf 3506557)) (node (node (lf 52231030431767) (lf 6789068428839538032652) (lf 52231030431767) (lf 52231030431767)) (node (lf 8412634141899923931268) (lf 7674737335355692335136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906480301) (lf 11543085084))) (node (node (node (lf 122887) (lf 963857190132301854) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 7674566188674247294990) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 8560262131081817030716) (lf 1695823) (lf 1695823)) (lf 3326217)) (node (node (lf 113811198697611) (lf 981883682330198068) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524526761) (lf 6789194534027151147028) (lf 97318524526761) (lf 97318524526761)) (lf 118211594469526) (lf 3457357)) (node (node (lf 2214797335) (lf 963882477960216652) (lf 2214797335) (lf 2214797335)) (node (lf 12819325107) (lf 990895282181341206) (lf 12819325107) (lf 12819325107)) (lf 15637995687) (lf 927828393717252126)) (node (node (lf 10625473221738958618640) (lf 6789122472035066576908) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7896134315035445444742) (lf 7674674287159932289060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 958563) (lf 918836583665713180))) (node (node (node (lf 1253511) (lf 113261241024556) (lf 1253511) (lf 1253511)) (node (lf 103915728511147) (lf 7305739393590442262542) (lf 103915728511147) (lf 103915728511147)) (node (lf 936862535504150670) (lf 990906280384790596) (lf 936862535504150670) (lf 936862535504150670)) (lf 3277079)) (node (node (lf 5436219409) (lf 963883575726948406) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 990895282047123476) (lf 12550824099) (lf 12550824099)) (lf 12765696389844703002698) (lf 3391835)) (node (node (lf 12416458905) (lf 846758100450377748) (lf 12416458905) (lf 12416458905)) (node (lf 12685099188) (lf 7674584212968361459744) (lf 12685099188) (lf 12685099188)) (lf 909421) (lf 7516635143)) (node (node (lf 801734203301724323) (lf 6936804511016068513804) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14027399365) (lf 7010609516003201613862) (lf 14027399365) (lf 14027399365)) (lf 8389566565) (lf 112157702848540))) (node (node (node (lf 11476770955) (lf 95665967775790) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 990900779202691086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432081) (lf 120960775340120) (lf 14027432081) (lf 14027432081)) (lf 3211559)) (node (node (lf 1220755) (lf 927843786276061242) (lf 1220755) (lf 1220755)) (node (lf 103916265447573) (lf 990910675210141716) (lf 103916265447573) (lf 103916265447573)) (lf 69825364353055) (lf 3408241)) (node (node (lf 18143888187405) (lf 120958896332860) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819316894) (lf 990893083829141536) (lf 12819316894) (lf 12819316894)) (lf 2056395) (lf 112157702848519)) (node (node (lf 1368103) (lf 8560145011103226118156) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 990896383437815856) (lf 14698537163) (lf 14698537163)) (lf 1908953) (lf 94568603549726))))) (node (node (node (node (node (lf 286727) (lf 8043564129339985739806) (lf 286727) (lf 286727)) (node (lf 11745435815) (lf 990906276626694156) (lf 11745435815) (lf 11745435815)) (node (lf 44535388921869) (lf 1044931877553291312) (lf 44535388921869) (lf 44535388921869)) (lf 1024123)) (node (node (lf 1400971) (lf 11677859886) (lf 1400971) (lf 1400971)) (node (lf 34637904994343) (lf 6789077440436839301140) (lf 34637904994343) (lf 34637904994343)) (lf 680003) (lf 3522861)) (node (node (lf 14161207443) (lf 102263038017594) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 6125039690877872898070) (lf 134702322458773) (lf 134702322458773)) (lf 1810641) (lf 3424627)) (node (node (lf 1279055281669775372) (lf 6051171644292049518604) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 13624729795) (lf 7969840204539308245024) (lf 13624729795) (lf 13624729795)) (lf 8389533805) (lf 125351842578439))) (node (node (node (lf 1597603) (lf 10604216350) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 6936651389728249266190) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 7969876248729490063420) (lf 130306155323533) (lf 130306155323533)) (lf 115457101795695841518534718)) (node (node (lf 918828891648401540) (lf 119858847760436) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403384938639) (lf 6789140490831622602772) (lf 131403384938639) (lf 131403384938639)) (lf 52232775721031) (lf 3522875)) (node (node (lf 84023517546408279848181766) (lf 14362329174) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416622745) (lf 6936768487716607623190) (lf 12416622745) (lf 12416622745)) (lf 130307766132933) (lf 3441023)) (node (node (lf 12819112095) (lf 990873291277369356) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 990910676015448096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523735119) (lf 98963563118620))) (node (node (node (lf 1237127) (lf 1026907584915603486) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 7010501416418004992014) (lf 12550791339) (lf 12550791339)) (node (lf 52232104501263) (lf 882809986878046270) (lf 52232104501263) (lf 52232104501263)) (lf 3211535)) (node (node (lf 7600842271574514024582) (lf 981886979388424246) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318457409680) (lf 792714904586289172) (lf 97318457409680) (lf 97318457409680)) (lf 1777879) (lf 3342673)) (node (node (lf 5972893717) (lf 981897976920883278) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504349) (lf 882787996645490710) (lf 33539064504349) (lf 33539064504349)) (lf 15973531814) (lf 86870479323166)) (node (node (lf 88521290481808) (lf 720652912501719052) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028807) (lf 990895283120865316) (lf 7047028807) (lf 7047028807)) (lf 974899) (lf 102263037575196))) (node (node (node (lf 1384581) (lf 11543756844) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 990895281644470286) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 120959433162820) (lf 44535523156041) (lf 44535523156041)) (lf 3178785)) (node (node (lf 10805715085) (lf 1026938369496236086) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 7969849205141493235732) (lf 33538930286629) (lf 33538930286629)) (lf 14832853197) (lf 3162463)) (node (node (lf 14698143891) (lf 846766896543399972) (lf 14698143891) (lf 14698143891)) (node (lf 34638576148511) (lf 7010510433512864399392) (lf 34638576148511) (lf 34638576148511)) (lf 909387) (lf 14362386518)) (node (node (lf 88255274378863047984037892) (lf 7231970430594467725324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 6936804530807277813808) (lf 15638143177) (lf 15638143177)) (lf 958517) (lf 113258019799068)))) (node (node (node (node (lf 286739) (lf 810734802667208734) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1044956069225103372) (lf 2751782949) (lf 2751782949)) (node (lf 12249124496039062568972) (lf 846777891324133432) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2056411)) (node (node (lf 42333143932939) (lf 963865986091106350) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 990874391325884436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14430134467) (lf 3309873)) (node (node (lf 1946361877) (lf 125358016593996) (lf 1946361877) (lf 1946361877)) (node (lf 9002839869819446395028) (lf 7010483406417541988374) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14564335777) (lf 3187075)) (node (node (lf 34636831121431) (lf 7010402336126691033100) (lf 34636831121431) (lf 34636831121431)) (node (lf 1613893) (lf 7231979448788838760480) (lf 1613893) (lf 1613893)) (lf 7315693645) (lf 918821190502694940))) (node (node (node (lf 303109) (lf 918821192918990878) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 990874390923231246) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 990900782289698876) (lf 130306960629901) (lf 130306960629901)) (lf 3514795)) (node (node (lf 81605370651179753903570950) (lf 12080627764) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651726) (lf 990882087907393556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 119311441748167) (lf 3178821)) (node (node (lf 711652314142883974) (lf 14630764634) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751533025091634) (lf 7674674279463350894614) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 128108474179749) (lf 8926396423)) (node (node (lf 10671546511) (lf 6493929530858903093260) (lf 10671546511) (lf 10671546511)) (node (lf 118211393167559) (lf 1044923081460269088) (lf 118211393167559) (lf 118211393167559)) (lf 16040714415) (lf 112155286749212))) (node (node (node (lf 598021) (lf 98967589650476) (lf 598021) (lf 598021)) (node (lf 1417261) (lf 6936723447322287325198) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 990910678028714046) (lf 114912858300559) (lf 114912858300559)) (lf 3195157)) (node (node (lf 3288473615) (lf 14362001462) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 7969822183543728963604) (lf 3691421747) (lf 3691421747)) (lf 1777865) (lf 3178841)) (node (node (lf 10268893333) (lf 117656200806486) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 990910675344359446) (lf 68723570860061) (lf 68723570860061)) (lf 1621353596925313064) (lf 94565516541959)) (node (node (lf 3422855203) (lf 6936723446222775697420) (lf 3422855203) (lf 3422855203)) (node (lf 5973352521) (lf 6936768496512700645414) (lf 5973352521) (lf 5973352521)) (lf 111830139851395718072385586) (lf 14630469660))) (node (node (node (lf 1384601) (lf 94566456721452) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 7674701296663068655630) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 972886377472131142) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326241)) (node (node (lf 14027071633) (lf 113262180548666) (lf 14027071633) (lf 14027071633)) (node (lf 64325524299813) (lf 7969876226739257507860) (lf 64325524299813) (lf 64325524299813)) (lf 52232909938719) (lf 3391845)) (node (node (lf 14698373267) (lf 96763667791920) (lf 14698373267) (lf 14698373267)) (node (lf 69823216705567) (lf 7674638256163890004000) (lf 69823216705567) (lf 69823216705567)) (lf 109412288176133264657432618) (lf 917511)) (node (node (lf 125905692565667) (lf 846753702068322316) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107537483) (lf 7305757426680649449520) (lf 6107537483) (lf 6107537483)) (lf 8523800663) (lf 117656066375708)))) (node (node (node (node (lf 1138823) (lf 981871586225602590) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 7305577264003856629774) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849541) (lf 1044936275599802424) (lf 121509793849541) (lf 121509793849541)) (lf 1711436586065756220)) (node (node (lf 81000833945388945089052676) (lf 95665968349230) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 6789122476433113088020) (lf 105015240155303) (lf 105015240155303)) (lf 981902380672499858) (lf 3227961)) (node (node (lf 83572884127876) (lf 117661569302606) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638441930775) (lf 990879889018322966) (lf 34638441930775) (lf 34638441930775)) (lf 827491) (lf 3416479)) (node (node (lf 52231030448159) (lf 639588119208902668) (lf 52231030448159) (lf 52231030448159)) (node (lf 125907840311491) (lf 990896382364074016) (lf 125907840311491) (lf 125907840311491)) (lf 7315497005) (lf 86868935032860))) (node (node (node (lf 1351813) (lf 927828393113272350) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 6936696425724523053070) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 936852082894962748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227913)) (node (node (lf 113810124972175) (lf 8043708256622689763380) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688749) (lf 6936723450620822208532) (lf 62125695688749) (lf 62125695688749)) (lf 118761685926086) (lf 3162439)) (node (node (lf 963857191810515078) (lf 1015920) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819341499) (lf 7305757412386998288406) (lf 12819341499) (lf 12819341499)) (lf 1099008066820014244) (lf 10604290078)) (node (node (lf 855771900802154638) (lf 990874390789013516) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13893165251) (lf 990888686051000356) (lf 13893165251) (lf 13893165251)) (lf 13577312605488510992432) (lf 8321941532))) (node (node (node (lf 598057) (lf 94566456148012) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651596) (lf 990888684574605326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 7674737355146901635140) (lf 113813078204559) (lf 113813078204559)) (lf 3162391)) (node (node (lf 5435957261) (lf 1015862) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 7231970434992514236436) (lf 12550840499) (lf 12550840499)) (lf 1558312547588464722) (lf 3293529)) (node (node (lf 10805780629) (lf 846753702403866636) (lf 10805780629) (lf 10805780629)) (node (lf 68723570745373) (lf 6789140497428692369440) (lf 68723570745373) (lf 68723570745373)) (lf 1908905) (lf 98964502642695)) (node (node (lf 11476983971) (lf 7010555458514021908492) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 7674674288259443916838) (lf 14027399367) (lf 14027399367)) (lf 1728691) (lf 1032220))) (node (node (node (lf 1006739467) (lf 963865983540707374) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 7674728318260832927758) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448521) (lf 8560262142076933308496) (lf 14027448521) (lf 14027448521)) (lf 3260709)) (node (node (lf 1543675923) (lf 12483166266) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 7969930269934786052116) (lf 103915996995749) (lf 103915996995749)) (lf 69825364418639) (lf 3457387)) (node (node (lf 119859250970770) (lf 891816086956720188) (lf 119859250970770) (lf 119859250970770)) (node (lf 69823216607263) (lf 7010591498306157215776) (lf 69823216607263) (lf 69823216607263)) (lf 1941675) (lf 1089662)) (node (node (lf 8412490009117514285188) (lf 7969849200743446724620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698520779) (lf 846773493277622320) (lf 14698520779) (lf 14698520779)) (lf 2007257) (lf 8322416668)))) (node (node (node (node (lf 1335435) (lf 117658348077086) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 5903633721598635327502) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 990896384243122236) (lf 130306155323589) (lf 130306155323589)) (lf 14093884496544902529118)) (node (node (lf 774698310208405636) (lf 837768494254080052) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458762415) (lf 7969714097152671875092) (lf 131404458762415) (lf 131404458762415)) (lf 1531287650886631444) (lf 3391803)) (node (node (lf 47832447049751) (lf 13825458254) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 6936723451720333836310) (lf 1515577) (lf 1515577)) (lf 57731139018789) (lf 3539325)) (node (node (lf 52231030431759) (lf 6936642381429482881036) (lf 52231030431759) (lf 52231030431759)) (node (lf 1026930679425286276) (lf 7969885240535582031904) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 130307430383788) (lf 94566456066076))) (node (node (node (lf 188423) (lf 981871587702292510) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 7969714093854136991758) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784583) (lf 120958896291900) (lf 52232238784583) (lf 52232238784583)) (lf 3195149)) (node (node (lf 113811198828687) (lf 1026919679543509044) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524526737) (lf 6936768486617095995412) (lf 97318524526737) (lf 97318524526737)) (lf 1777753) (lf 3457359)) (node (node (lf 3825410071) (lf 963883577471844430) (lf 3825410071) (lf 3825410071)) (node (lf 12819325099) (lf 846759199626461206) (lf 12819325099) (lf 12819325099)) (lf 16040648871) (lf 963857190736281630)) (node (node (lf 1297054836638023696) (lf 6936696424625011425292) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1646665) (lf 990893084097576996) (lf 1646665) (lf 1646665)) (lf 958547) (lf 927843783054671900))) (node (node (node (lf 1384583) (lf 117659287601196) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 828740403070435342) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416656526) (lf 936856480941473860) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3293463)) (node (node (lf 9731956877) (lf 981897974504865846) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 846758100114833428) (lf 12550824083) (lf 12550824083)) (lf 14832853203) (lf 3440987)) (node (node (lf 14563942553) (lf 846759199962005526) (lf 14563942553) (lf 14563942553)) (node (lf 12685099180) (lf 7969732118148251156512) (lf 12685099180) (lf 12685099180)) (lf 893027) (lf 12483338298)) (node (node (lf 1351717) (lf 7969822179145682452492) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 7674692302657953431590) (lf 14564270277) (lf 14564270277)) (lf 1024117) (lf 112158508154908))) (node (node (node (lf 13624254603) (lf 102266258800686) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 990906276760911886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 1044956074325377112) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227943)) (node (node (lf 12013707411) (lf 963872583295090746) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 972858889681436692) (lf 101716973625493) (lf 101716973625493)) (lf 12913288357382577635358) (lf 3457393)) (node (node (lf 33537319477269) (lf 103360737558588) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819218590) (lf 828750298675085344) (lf 12819218590) (lf 12819218590)) (lf 1663147) (lf 963883579015348302)) (node (node (lf 88858040197222780681601030) (lf 7674737324360576057356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893197963) (lf 855780692532379696) (lf 13893197963) (lf 13893197963)) (lf 1908921) (lf 6641611579735509680158))))) (node (node (node (node (node (lf 155659) (lf 810734797969588254) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 936825694615896076) (lf 11745419427) (lf 11745419427)) (node (lf 44535388872717) (lf 7010609525898806263864) (lf 44535388872717) (lf 44535388872717)) (lf 1040507)) (node (node (lf 1663115) (lf 11677958190) (lf 1663115) (lf 1663115)) (node (lf 26941189316623) (lf 6936651393026784149524) (lf 26941189316623) (lf 26941189316623)) (lf 679955) (lf 3457327)) (node (node (lf 1466515) (lf 102263038115898) (lf 1466515) (lf 1466515)) (node (lf 6936804533563976614036) (lf 6493974572352735019030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832771233) (lf 3539315)) (node (node (lf 1279055281468375052) (lf 6493893502061884063756) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 14161600707) (lf 990895282852429856) (lf 14161600707) (lf 14161600707)) (lf 7584194637) (lf 8456634375))) (node (node (node (lf 7158066364012550996100) (lf 10604232734) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 7010438366023221690382) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629957) (lf 990899682778054716) (lf 130306960629957) (lf 130306960629957)) (lf 3162371)) (node (node (lf 43432789811215) (lf 125356405981236) (lf 43432789811215) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 7010501419716539875348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 52232775720983) (lf 3244349)) (node (node (lf 118207768879251) (lf 125358956118106) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716906541208) (lf 7010555464011580047382) (lf 101716906541208) (lf 101716906541208)) (lf 130307766132901) (lf 3473791)) (node (node (lf 88521357582479) (lf 666609716973174796) (lf 88521357582479) (lf 88521357582479)) (node (lf 12027628456416746422278) (lf 972865486751203360) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 8523735087) (lf 98964368424988))) (node (node (node (lf 1368199) (lf 86869741010974) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 7305649321597894688782) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 7674737351848366751806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3244303)) (node (node (lf 1187857) (lf 102263037575222) (lf 1187857) (lf 1187857)) (node (lf 97318457376912) (lf 6936804515414115024916) (lf 97318457376912) (lf 97318457376912)) (lf 14564384921) (lf 3375445)) (node (node (lf 3825475609) (lf 981902374027870294) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 990900779739562006) (lf 68723570860085) (lf 68723570860085)) (lf 1908841) (lf 11543814188)) (node (node (lf 1335331) (lf 8560009903114404757516) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 972867685774458916) (lf 5436416069) (lf 5436416069)) (lf 811091) (lf 13690830876))) (node (node (node (lf 1253521) (lf 927836089694666796) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 846754801579950094) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434573) (lf 1044956072983199812) (lf 62127843434573) (lf 62127843434573)) (lf 3211553)) (node (node (lf 11879456909) (lf 117656066375734) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 990896381558767636) (lf 33538930286613) (lf 33538930286613)) (lf 14832845004) (lf 3318163)) (node (node (lf 12550660235) (lf 846767996055027750) (lf 12550660235) (lf 12550660235)) (node (lf 69823216705591) (lf 990883188224344096) (lf 69823216705591) (lf 69823216705591)) (lf 909355) (lf 14630821978)) (node (node (lf 88255274414891845003001860) (lf 7674692288364302270476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443769540) (lf 8560118009296671146032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2007269) (lf 113258154016796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10603642910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 5534689832924518449166) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531337228) (lf 7674701319752812838968) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2056379)) (node (node (lf 42333143965709) (lf 981880384600621102) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957880799342247591950) (lf 675621314274443284) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 14430134419) (lf 3195187)) (node (node (lf 3557007381) (lf 13691125836) (lf 3557007381) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 7305631311597431685142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1777825) (lf 3219847)) (node (node (lf 52229017165847) (lf 7674485122781442850828) (lf 52229017165847) (lf 52229017165847)) (node (lf 6778626117) (lf 7305766425083811184672) (lf 6778626117) (lf 6778626117)) (lf 7315693613) (lf 927828389891653660))) (node (node (node (lf 565253) (lf 918821193724297246) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 675618015739559950) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 891816086621175868) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3383707)) (node (node (lf 81605370723237347941498886) (lf 8043699249423435006004) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 8560027921910960783380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 119311441748119) (lf 3227973)) (node (node (lf 7895918115861830975622) (lf 15301738596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091626) (lf 990893083158052886) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1099008067021611204) (lf 1105948)) (node (node (lf 12819095703) (lf 6936651388628737638412) (lf 12819095703) (lf 12819095703)) (node (lf 13893181639) (lf 6789149506826970382372) (lf 13893181639) (lf 13893181639)) (lf 62129856913489) (lf 113254932594716))) (node (node (node (lf 335889) (lf 7896017206044386557996) (lf 335889) (lf 335889)) (node (lf 24741897609229) (lf 990883187016384526) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967751) (lf 972881979425620030) (lf 131405666967751) (lf 131405666967751)) (lf 3227925)) (node (node (lf 5435957263) (lf 14630469686) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 990893083023835156) (lf 3959857203) (lf 3959857203)) (lf 1777817) (lf 3211609)) (node (node (lf 10805780631) (lf 117656200904790) (lf 10805780631) (lf 10805780631)) (node (lf 33538661785629) (lf 972859989193064470) (lf 33538661785629) (lf 33538661785629)) (lf 1908965) (lf 11678031918)) (node (node (lf 11208532131) (lf 7969741114352389636108) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 990888686185218086) (lf 7047094345) (lf 7047094345)) (lf 2007251) (lf 15301640220))) (node (node (node (lf 1646745) (lf 810743594062610478) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 990896381156114446) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 120959567380550) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3178789)) (node (node (lf 14027202705) (lf 117660227125306) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 882786897133862932) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 69825364451407) (lf 3424613)) (node (node (lf 14698373259) (lf 846777891659677752) (lf 14698373259) (lf 14698373259)) (node (lf 34638307647519) (lf 990888685782564896) (lf 34638307647519) (lf 34638307647519)) (lf 1958125) (lf 1106032)) (node (node (lf 125906229436579) (lf 8560136003903971360780) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107553867) (lf 7674692308155511570480) (lf 6107553867) (lf 6107553867)) (lf 8523800631) (lf 117656200593436)))) (node (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 7969660050658608447502) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 7231979464182001549372) (lf 112713566560397) (lf 112713566560397)) (lf 1711436586065690684)) (node (node (lf 81000834017446539126980612) (lf 12080037940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 6936696429023057936404) (lf 97318524477583) (lf 97318524477583)) (lf 5570600981) (lf 3277113)) (node (node (lf 810731505810817156) (lf 119860592590926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 720658410059857942) (lf 31339772698647) (lf 31339772698647)) (lf 811075) (lf 3441021)) (node (node (lf 34636696838159) (lf 6051198665889813790732) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840344261) (lf 855771896439357472) (lf 125907840344261) (lf 125907840344261)) (lf 15906676941) (lf 86869740339228))) (node (node (node (lf 1613957) (lf 963857189192777758) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 7010483402019495477262) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 990910677894496316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260681)) (node (node (lf 113811198713999) (lf 8412679166894570913844) (lf 113811198713999) (lf 113811198713999)) (node (lf 11215841098488869093392) (lf 7969741118750436147220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 118761685926038) (lf 3260743)) (node (node (lf 1253401) (lf 1032304) (lf 1253401) (lf 1253401)) (node (lf 12685107379) (lf 7674692293861860409366) (lf 12685107379) (lf 12685107379)) (lf 16040927431) (lf 10603446279)) (node (node (lf 1318945) (lf 675616916227932172) (lf 1318945) (lf 1318945)) (node (lf 14430036163) (lf 792723700679311396) (lf 14430036163) (lf 14430036163)) (lf 13577312605488510795824) (lf 8456159260))) (node (node (node (lf 79791760605869320014184452) (lf 102266124582956) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 792711606051405838) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405532684431) (lf 891820484667686980) (lf 131405532684431) (lf 131405532684431)) (lf 3211543)) (node (node (lf 3288604689) (lf 1032246) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 7674692292762348781588) (lf 12148170915) (lf 12148170915)) (lf 1558312547588464714) (lf 3342681)) (node (node (lf 12416393365) (lf 120955675107340) (lf 12416393365) (lf 12416393365)) (node (lf 11658617006051033448476) (lf 6936714450018637217824) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 15638241481) (lf 1089590)) (node (node (lf 12013854883) (lf 7674638245168773726220) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 990893084231794726) (lf 14564270279) (lf 14564270279)) (lf 137455329755314) (lf 927853678659469340))) (node (node (node (lf 9597722763) (lf 981880382318624814) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 882783598598979598) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448465) (lf 120960238469200) (lf 14027448465) (lf 14027448465)) (lf 3309861)) (node (node (lf 3422724115) (lf 12483264570) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995733) (lf 990906277163565076) (lf 103915996995733) (lf 103915996995733)) (lf 52232641437727) (lf 3539307)) (node (node (lf 119859250970762) (lf 936852083230507068) (lf 119859250970762) (lf 119859250970762)) (node (lf 105015911243935) (lf 7674674284960909033504) (lf 105015911243935) (lf 105015911243935)) (lf 1958091) (lf 1032199)) (node (node (lf 8412526037914533249156) (lf 990896381021896716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 8560136023695180660784) (lf 13758980235) (lf 13758980235)) (lf 2007225) (lf 8456634396)))) (node (node (node (node (lf 1597579) (lf 119857371365406) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 6124994650483552600078) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 855787289602146364) (lf 114912724033677) (lf 114912724033677)) (lf 14093884496544902529086)) (node (node (lf 918813498284261508) (lf 112162266251316) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904807) (lf 990879888884105236) (lf 105015105904807) (lf 105015105904807)) (lf 1531287650483863572) (lf 3440955)) (node (node (lf 84022336846697872777953286) (lf 119861129461846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405154423445192728) (lf 7674593214670058078230) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 107598678076773038304280644) (lf 3359103)) (node (node (lf 10551960982613844549654) (lf 7010429357724455305228) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1026932878448541828) (lf 990900780410650656) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8523751535) (lf 11677319196))) (node (node (node (lf 319495) (lf 981871588507598878) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 990879888481452046) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 1044956072446328892) (lf 44535523106831) (lf 44535523106831)) (lf 3244301)) (node (node (lf 6420178585566483398790) (lf 98964368916532) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 797232803100295312) (lf 7010555462912068419604) (lf 797232803100295312) (lf 797232803100295312)) (lf 5973401625) (lf 3178833)) (node (node (lf 5972893719) (lf 963883578277150798) (lf 5972893719) (lf 5972893719)) (node (lf 12550824107) (lf 7674701301061115166742) (lf 12550824107) (lf 12550824107)) (lf 15973810374) (lf 86868935032839)) (node (node (lf 1297054836503805968) (lf 7010483400919983849484) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4899528773) (lf 7010609514903689986084) (lf 4899528773) (lf 4899528773)) (lf 958515) (lf 1026922976333217820))) (node (node (node (lf 1646727) (lf 119858310889516) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 8560117990604973473806) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416623758) (lf 8560226106682844512324) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3326231)) (node (node (lf 10805715087) (lf 113257214492726) (lf 10805715087) (lf 10805715087)) (node (lf 837768498751226002) (lf 8560136008302017871892) (lf 837768498751226002) (lf 837768498751226002)) (lf 14832853195) (lf 3473755)) (node (node (lf 14564139161) (lf 137998776385558) (lf 14564139161) (lf 14564139161)) (node (lf 12685050028) (lf 990882088712699936) (lf 12685050028) (lf 12685050028)) (lf 893003) (lf 102262098051079)) (node (node (lf 55528894275619) (lf 990893082486964236) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012101) (lf 846767995719483430) (lf 15638012101) (lf 15638012101)) (lf 8389566517) (lf 112158642372636))) (node (node (node (lf 1171595) (lf 113261375242286) (lf 1171595) (lf 1171595)) (node (lf 8707709974640019669132) (lf 972855591146553358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1044953867785846872) (lf 1728595) (lf 1728595)) (lf 3260711)) (node (node (lf 14161191059) (lf 1026922977138868282) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 120956211937300) (lf 134702591025317) (lf 134702591025317)) (lf 14832836817) (lf 3482023)) (node (node (lf 33537319477261) (lf 1044938474623098940) (lf 33537319477261) (lf 33537319477261)) (node (lf 4765294659) (lf 7010609512704666730528) (lf 4765294659) (lf 4765294659)) (lf 1126030764565676202) (lf 113258758389838)) (node (node (lf 10846892702916925472774) (lf 7969885229540465754124) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698504387) (lf 990899681972748336) (lf 14698504387) (lf 14698504387)) (lf 1777849) (lf 783713200205316126))))) (node (node (node (node (node (lf 286731) (lf 98966650126366) (lf 286731) (lf 286731)) (node (lf 783718705347707014) (lf 990910674673270796) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386436) (lf 7674692312553558081592) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1007707)) (node (node (lf 1155085) (lf 11677974574) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 7010438369321756573716) (lf 34637904994319) (lf 34637904994319)) (lf 6107619411) (lf 3244337)) (node (node (lf 1728659) (lf 117661435084876) (lf 1728659) (lf 1728659)) (node (lf 9002857885867424759972) (lf 6789122477532624715798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810593) (lf 3252619)) (node (node (lf 1302559) (lf 6789041407241773760524) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 846764697184600096) (lf 14161633475) (lf 14161633475)) (lf 7584194605) (lf 86865042718748))) (node (node (node (lf 106501) (lf 7600977379558972555294) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 7305586271203111387150) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 882808887366418492) (lf 121509793800333) (lf 121509793800333)) (lf 3195139)) (node (node (lf 43433863667727) (lf 12080513076) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 7231862348601457147924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48934106488855) (lf 3350935)) (node (node (lf 118208171548823) (lf 14630649946) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 792716004097916950) (lf 1531963) (lf 1531963)) (lf 134705812644037) (lf 3506559)) (node (node (lf 105014166282391) (lf 8559955859918876213260) (lf 105014166282391) (lf 105014166282391)) (node (lf 12027664485213765386246) (lf 120957017243680) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1958095) (lf 98964502642716))) (node (node (node (lf 1630343) (lf 86869875228702) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 7969732108252646506510) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465358) (lf 891817186132803646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3260687)) (node (node (lf 1140973581) (lf 13690830902) (lf 1140973581) (lf 1140973581)) (node (lf 97318323159184) (lf 7010591491709087449108) (lf 97318323159184) (lf 97318323159184)) (lf 14564384969) (lf 3424597)) (node (node (lf 5972959257) (lf 981902374967394390) (lf 5972959257) (lf 5972959257)) (node (lf 33539064438813) (lf 891795195900248086) (lf 33539064438813) (lf 33539064438813)) (lf 62129454227529) (lf 918828887084204039)) (node (node (lf 2617548835) (lf 6936714439023520940044) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1044925280483524644) (lf 5973286981) (lf 5973286981)) (lf 811059) (lf 13825064988))) (node (node (node (lf 1384593) (lf 963864886713696300) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 8560136005003482988558) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523155985) (lf 990906280519008326) (lf 44535523155985) (lf 44535523155985)) (lf 3244321)) (node (node (lf 14026940557) (lf 8456732726) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 855765299369590804) (lf 31339638464533) (lf 31339638464533)) (lf 52232909938767) (lf 3514795)) (node (node (lf 14698143883) (lf 846773493613166640) (lf 14698143883) (lf 14698143883)) (node (lf 34638576082975) (lf 6936768493214165762080) (lf 34638576082975) (lf 34638576082975)) (lf 811051) (lf 15301910628)) (node (node (lf 95119098552483) (lf 7969840193544191967244) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663051) (lf 7010609521500759752752) (lf 1663051) (lf 1663051)) (lf 2007221) (lf 1026938369496236060)))) (node (node (node (node (lf 1204357) (lf 918821190502891550) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 5903624714399380570126) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082885) (lf 990896383974686776) (lf 114912724082885) (lf 114912724082885)) (lf 1711436586065756268)) (node (node (lf 42334217805837) (lf 1026916380874407982) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155307) (lf 6051252713483388846100) (lf 105015240155307) (lf 105015240155307)) (lf 14698569923) (lf 3424565)) (node (node (lf 83417800140907063963435012) (lf 13691224140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 7674566193072293806102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1712289) (lf 3375485)) (node (node (lf 34636831121423) (lf 7969633027961332547596) (lf 34636831121423) (lf 34636831121423)) (node (lf 97926681079912863791333380) (lf 7674701306558673305632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389501005) (lf 963857187447488540))) (node (node (node (lf 1155205) (lf 927828392173748254) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 6493974567954688507918) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 7969930291925018607676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178761)) (node (node (lf 81605370723245044590043142) (lf 918833288486420532) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959233624260750) (lf 6494001592850987663380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311441649815) (lf 3293509)) (node (node (lf 963853893275631750) (lf 15301836900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104750433446281258) (lf 828744801116946454) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1099008067021611172) (lf 7516422151)) (node (node (lf 12819095695) (lf 7010438364923710062604) (lf 12819095695) (lf 12819095695)) (node (lf 14430052551) (lf 6789194542823244169252) (lf 14430052551) (lf 14430052551)) (lf 62129454063665) (lf 117653515976732))) (node (node (node (lf 598033) (lf 810742499382820908) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 6936768483318561112078) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 120959030509630) (lf 114912858267791) (lf 114912858267791)) (lf 3293461)) (node (node (lf 2214731789) (lf 15301640246) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 8560117993903508357140) (lf 3959873587) (lf 3959873587)) (lf 1794139) (lf 3227993)) (node (node (lf 12416393367) (lf 119855224062042) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 120956346155030) (lf 68723570810925) (lf 68723570810925)) (lf 15638241449) (lf 12080685108)) (node (node (lf 11476967587) (lf 990883186882166796) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 8560081975002093977638) (lf 7047159881) (lf 7047159881)) (lf 2007219) (lf 917532))) (node (node (node (lf 1646761) (lf 11677384750) (lf 1646761) (lf 1646761)) (node (lf 130304812884133) (lf 855762000834707470) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716465226405969936) (lf 990910679236673616) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3195173)) (node (node (lf 7674638256168252850316) (lf 119859250413626) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 990900779605344276) (lf 101716973740197) (lf 101716973740197)) (lf 52232909873183) (lf 3457381)) (node (node (lf 102265185779850) (lf 855787289937690684) (lf 102265185779850) (lf 102265185779850)) (node (lf 69823216672815) (lf 792721501656055840) (lf 69823216672815) (lf 69823216672815)) (lf 2056429) (lf 1089660)) (node (node (lf 125906229502117) (lf 7231979437793722482700) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893214411) (lf 7969840213335401267248) (lf 13893214411) (lf 13893214411)) (lf 7986667575) (lf 119855089664028)))) (node (node (node (node (lf 1597575) (lf 112160789856286) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 990873291411587086) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 7674701321951836094524) (lf 121509793849485) (lf 121509793849485)) (lf 14020088513050675347516)) (node (node (lf 112711552835723) (lf 963869282075590708) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221927) (lf 7010483405318030360596) (lf 131403519221927) (lf 131403519221927)) (lf 5973254165) (lf 3309881)) (node (node (lf 98966046916740) (lf 13825343566) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638307680279) (lf 738672808569372694) (lf 34638307680279) (lf 34638307680279)) (lf 811043) (lf 3473789)) (node (node (lf 52228882882575) (lf 6493920523659648335884) (lf 52228882882575) (lf 52228882882575)) (node (lf 918844288368394372) (lf 8560145022098342395936) (lf 918844288368394372) (lf 918844288368394372)) (lf 15906676909) (lf 86869874556956))) (node (node (node (lf 1105927) (lf 963857189998084126) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 7305631307199385174030) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 972880879913992252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293449)) (node (node (lf 113810124955787) (lf 963869283820683316) (lf 113810124955787) (lf 113810124955787)) (node (lf 11216124826914660876304) (lf 990883187419037716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 118761685827734) (lf 3342663)) (node (node (lf 1677910037) (lf 1032316) (lf 1677910037) (lf 1677910037)) (node (lf 12685107371) (lf 7969840199041750106134) (lf 12685107371) (lf 12685107371)) (lf 16040927399) (lf 10604306462)) (node (node (lf 10625473221738958618640) (lf 6493974566855176880140) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14430101703) (lf 7010591500505180471332) (lf 14430101703) (lf 14430101703)) (lf 974965) (lf 12482723868))) (node (node (node (lf 1187975) (lf 837764097147093036) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 6936804512115580141582) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656582) (lf 7969930296323065118788) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3227927)) (node (node (lf 5436088337) (lf 963882476215304246) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 7969840197942238478356) (lf 12148170899) (lf 12148170899)) (lf 1558312547387064394) (lf 3359067)) (node (node (lf 14563877013) (lf 846754801915494414) (lf 14563877013) (lf 14563877013)) (node (lf 103916399665325) (lf 7010501426313609642016) (lf 103916399665325) (lf 103916399665325)) (lf 15638241449) (lf 117653515976711)) (node (node (lf 12013887651) (lf 990888684440387596) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 8560118003799113007142) (lf 15638012103) (lf 15638012103)) (lf 2007157) (lf 963882476215304220))) (node (node (node (lf 1155211) (lf 95665833558062) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 7969885230639977381902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432137) (lf 1044949469739335760) (lf 14027432137) (lf 14027432137)) (lf 3162407)) (node (node (lf 10134659219) (lf 12483280954) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 936830092662407188) (lf 103916265447589) (lf 103916265447589)) (lf 69825364418591) (lf 3285391)) (node (node (lf 119859250872458) (lf 972880880249536572) (lf 119859250872458) (lf 119859250872458)) (node (lf 12819316910) (lf 7969822190140798730272) (lf 12819316910) (lf 12819316910)) (lf 1958059) (lf 1106046)) (node (node (lf 8412526040113757855876) (lf 855760901323079692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893198019) (lf 7969849220534656024624) (lf 13893198019) (lf 13893198019)) (lf 16443580601) (lf 8456732700)))) (node (node (node (node (lf 1335443) (lf 125354929586206) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 6493929531958414721038) (lf 11342766245) (lf 11342766245)) (node (lf 130306960662733) (lf 8560145037491505184828) (lf 130306960662733) (lf 130306960662733)) (lf 14093884496544902398014)) (node (node (lf 7527046280383705464964) (lf 113261777895476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 720657310548230164) (lf 96218744414351) (lf 96218744414351)) (lf 1531287650886516756) (lf 3473723)) (node (node (lf 84023517438318590189256710) (lf 14362214486) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405154423310975000) (lf 990883187553255446) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 107598678076773038304280612) (lf 3383707)) (node (node (lf 10805829783) (lf 7231790286609372577804) (lf 10805829783) (lf 10805829783)) (node (lf 1026932878649892996) (lf 7969930276531855818784) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7584211023) (lf 12080021532))) (node (node (node (lf 581639) (lf 981871588641816606) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 720654012013346830) (lf 11611234443) (lf 11611234443)) (node (lf 61029271347279) (lf 1044938474623057980) (lf 61029271347279) (lf 61029271347279)) (lf 3293453)) (node (node (lf 7600770206283894702214) (lf 98964503232564) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318457409704) (lf 7969786154746709934100) (lf 97318457409704) (lf 97318457409704)) (lf 1549287205854838808) (lf 3244369)) (node (node (lf 2214797333) (lf 963883578411368526) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 990896381692985366) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15973810342) (lf 86870479306782)) (node (node (lf 10805829785) (lf 7674566187574735667212) (lf 10805829785) (lf 10805829785)) (node (lf 5436416071) (lf 7674692301558441803812) (lf 5436416071) (lf 5436416071)) (lf 974947) (lf 102262098051100))) (node (node (node (lf 1187973) (lf 11543642156) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 7010609502809062080526) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071970524325265550) (lf 972885277960503364) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3490077)) (node (node (lf 11879456911) (lf 113258154016822) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 7231979442191768993812) (lf 1482805) (lf 1482805)) (lf 14698569931) (lf 3490139)) (node (node (lf 7969822190145161576596) (lf 846764697520144416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 6789149504627947126816) (lf 1564735) (lf 1564735)) (lf 892971) (lf 13691297868)) (node (node (lf 55528894341157) (lf 828739303558807564) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 7674701309857208188966) (lf 14564335817) (lf 14564335817)) (lf 958565) (lf 963883575726948380))) (node (node (node (lf 11476787339) (lf 117659421818926) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 120955809284110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 712787) (lf 3309863)) (node (node (lf 1237139) (lf 1026922978078392378) (lf 1237139) (lf 1237139)) (node (lf 134702591025301) (lf 1044956069761974292) (lf 134702591025301) (lf 134702591025301)) (lf 1810649) (lf 3359091)) (node (node (lf 33537050976269) (lf 5460875833932270125068) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 7231970441589584003104) (lf 13356277955) (lf 13356277955)) (lf 1941613) (lf 981902375571374166)) (node (node (lf 10846928731713944436742) (lf 990900779068473356) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698504331) (lf 990910677089189936) (lf 14698504331) (lf 14698504331)) (lf 15638143161) (lf 95668115193886))))))
set_option maxRecDepth 524288 in
private def p20914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ca270c60b09c1028601780a0813b00bc04e41178062045a089c0310225030602080c0818701040614ca9806232a2096c043025904be021812e8267010c0994131808604c205ec041017902fe02080be813f00bc04f40a3805e028a08ac031022904ae021812a823300c408c41f1806607c20fbc03303ed07d601981f4873300d41cc4397806a0e5a1cec03507390e6e01a839a873f00d41cf433f8c1a0cfa645c603191535c60208d70990700d464146258c4a00326bec2850ff935ee040857c8c970154087864b0c6135e64998885056621826bbc249048e17546bac48b091a00926b9cbcb17c60c545914d7181c2112c04080be9adf35bc27984f9106d35be4188d6d89ee24f26b5c58d03be09426b4c047096d35564fa8ae502f22e4a265c4cb1aa9132626484b69acf2bf40bc8a0895e32bdc50c843d15e1311e5378c49087a311a6b2c013002a05c230bc6030c2d2ba63018ae89ac717642c486118c061842340c6fd0d0135861f68c849abf00c401985e71935184e3018612991f08dc647425984b215f2672c48709d2134a574c6110e3b339438e46bb8dfa1aea56fc4e90c3527e657489f902f22e5a4f7c031005e00d434ccadf171605e44f746178c2e1a626aec609046e0d8419446ef8dfa1bba320c0390e1619040554d5b902a34e61b888c08c671c1c31980548cd71b0c0dc86a70cd511b62368d3900a91bb637687090e2935660a780708d9f06ec36784be9aaf1b2c329c70b0ca5355626680709a8705646a147018e261c042e54d539aa621541a2884a9aa70d241a788988c971c343254d518cce06f26a4c0f3023d34fe0a8812a912723d469f8d491125353e6a089369a9b1784381c7090e06172a6a5c70b0c811b3e36787070ccd35066a088f49a930d84473463b8e1a18ea6a3c315063935160ad8d4381d201c26a0c36511a534fe1b2836910ed34f607580709a7334e43194d3b8d9e34e638386be9a6f1914338c7070ce134d60ae807082eb1744351417382ea00640b946a3898612d226cc32d0d461362699c489070a0ee2698c21303c11a8e35186a90dc132be3048cae9a5f1aa43514ce98c120d946744d2d876e14f238ec71d0d321876302861d0b860ca2695cca30e1d34a606f80be9a4f0fbc2164d2587ba01c2691c6690c6b18d402a46938e0e1a4a34bc6e50d2d13562ce84d49a4318b430d4cb18b3a186a379c6f30ad51c4624780248c5318a4388462d8c0e1c74390862d0c521c3c36c8cb099ef181c1f5858f19ed1b5e05d845a89ab181c68c84d50dae186c31685b70e1e183a682c71f0dad135630384d509a6158c68246218c0a188268fc5a30c41347608d8b409a3717b430f4d198c061c74390862d0c521c3c36c85bb89aa134c2ae85bb0c1d0b0e07f8132857f0b0c03382be9a2f169430285ed06de187268ac3fb07ee0092689c5a7076e150a688c3ef19f1343e2c786198bb6186236fc225043e14ba315c62b0dbd343627686051a16183c387862d0dae1c7464c4d0b89da0fb42d186050b6e16ec30d8c9f09a1342638986d887eb0fd41f88024993f327c36c4d07804205c21c3c085070e041c012429385260b12682c5c10c35340e2f584f30c35340638b86b98dfa1ae267fc58708ca0fa4047840899fb16cc67dc7110e261be267cc599199933de39086290db21c74316870f0c1e16ec2684cf58b3a33ce302861c99e302ec1218375055533be12182aa99db165c6664ceb99ca1c72674c2cf0651186e302861a99cf1b5c672c71f0e1d1a1637e86848d2b01142d48206863b0c7402a86950c6b1bdc31a430f8066087c0e681f4860b0c142e7830e99c701141108293040d338606781b681f703f407d85d499bf0b4c19f4cdd8062179c08c4cdb87a6113423d4b9b8ba612ca5cccb9917360efc5cf4b9987820f2c5cc4cd9806205540384cd78a7615f266ac1cd03e5334e023838307de0ee2668cb8d07862e5a667c3d107a610b2666c60d047a15f2665c15d07c6331a664c3ef0af9330611c8cc0998f01141118070822303e40aa8110998b08e42cc83f30af9330e0ac81c2998316a415443d7808e0f5c0384cbf84ce0b1a65ec2fd0bca07d265dc5e7061932e607c82fb022132de04d809d0b3209da04dc02f013519be386866e8d671c2c3594cb588ee01c230bc62d0e1e185a659c6030d321a84316862b0e1e1b7c658c4d309aa16ec2ae8616995f0cbc2e484d6995b18142f683710c4532ae1f080708d3b1a7430b870f0c5a1a6437f83290ace172a34ec55b0abe172c19487030e121a72654c0f7022d32463058c9084ab09542b4840a994f16ac22f44c7898e12ca652c16302ce0092651c71f0d31328630282cf0bda0cc464a861c993f18a43904c9d8762009260bcc1513c2101460b42558b260952646c5130bc216346464c9b85a60c3264cc6050b460fb430d85c109a1067608d819c8c2b18542af8328992f182c2448c9187f21382645c5dd0b220d3c308469b8c0a3244316870f19161a6c31487210c3e18842db85590c21322e19585bd191532563908c938e261a6a648c6050d321c7419585c30c3d09560478254991f0b341944c8d83be1482645c32d0abe1842644c6050dae1b6431686290e1e1c8430785590c35321e320870b0d793216303848109a1320e1bf83d10bca0e6a640c71f0e3931fe032806b058d) (ReplayFast.packedGroup 6 0x13142848b8f077e0f141e68b8d17162e5c1d9853916c60c541cd85190a562d5c17381c703ca07fc31cc6390cd9388618a8e209c670dfc2a6839a898b13147178e318a122e3a717c3bb077e0f145c68d99171538b61bf8396895f01cc05644ab80e6014402784a1095e2c2c0cb80ab0c8a195c08f86f701e2044c54b4463877610e44b083bf08c60f2c1e68b8d17222e5c023837f0772128425584af16162e542208a351c5e1754716803500a2013c061807d020a061c060802500ca037c06d82d503a22da44de8b57049e025431e86570dee045454b4e2d92c20efc5c683cb17220eec1bf83b909560f345cb8e2f0baa12bc58584a10a6a14e4023803500a2014c140807d020a00940e282411c5a0a9c33f80df1a5208bc32d818700e21bdc0ab8a969c5f149c1cd4e2d877e0f345c68b970a7207f45b1469f80ea036c05f461d8c1238ac371869f0e4a1872715c5bf0b8e38a66798e27992a0ca2712c07901ce027264ecd751c2a12cc0948c9c9c47089c0fa4cfd99fa183a710c1c703fd349601a8d249c3f14ac1cf4e1d891212d270dc55919e5386606580c916d5385e06b80cd145d38566ba84b49b3b17746ce4e138ba612d2708c3510f31383e6ec837111a138360ab81189bdf11fc6f74e0b8b4e15f2704c07702e1381e03e81709c0b16943114e0386a6346e2ed8d1a9bbf162c6ef4e0180ca0b12168c2d10c5d37fe1f5840a9bfb043424e4493820e124c00e81709bf735dc19f4df98ac613426fbcd191be537d603281129be71bac4684d2d8b4e34b26f8c1df0bc2147a375c3710dd537be16587029bdb15a41984de986e637a26f5c3450df537a62d286209bcf176c3094de5847209ea6f1c2390555378611c857c89a712042694ddf871a14826eec1ef0619376e1698d7719bd1a4e19a85d48d0f1a1c349831e9a8717a46a14dd98c1e33ac30f4dd788e236961f785a71b4937562ca85e90a59374e2f286de9b1f17746c74cb3869632cc6c04dd1829604aa6e7c1ef0a5d37361b189029b97346430f4dc98a8a14fa6e3c3510bba184a352c55b0c1d1936352864d021d348e31b870e836f348c0db49018af609ea45ec2cf0655226e44d88bd0686240244dc3510696226a348c6910b9537162538c6c9b870b4c1844b4d969a062453e4dc1829a04aa6dfc1ef0a67165c2994dbd846a0cb26ddc5ab0af936e623f84989b6f0ccc1bc4db5847a0cfa6d9c2d30ba936c639086290c1d36be2c485d90c1d36b611e8cde9b5701e404d4da989023222650c3f3194136961db84569913176c2ddc5bb191213443908da49b4f32042688da58ac6186a6cdc545074214f236fc54d0a7a15042b685a90dbe366c1034da399d618426d0c5a90a79367e0e881f09b3b04341a8849d0c221b2636487189b3707342974d9986fe0ee26cbc6111a560caa6cac225040d364e0aa83249b2307541034d8f86a218426c6c243055d323e1c68c8e9b1701f405e4d8981fe361e0a7812a9b0b08b41924d8382aa04526a4c243067d030e03e80c28a3b162c28e4c8f991e1c2a6a1c1ef060d34c667386109a37164430845bb9a1218a42dd4643801a190a672c1210ca6189a65fc07d017d32f623883ef08ad32e62c7860e996f08dc65b4caf8b1e32bc673860e996f0d2c3088d2b065932be24383eb09a1328627184e099330fb42684c8f89321ac436d468b81fe04aa15bc6310d160ada642c4b709661234095471f8912138228ec38d0a391c4e11b833088b315d422c470d8c4a189a385c3eb1909136630484d88d3b180c34e46158c061852384c3eb195d16ee30185ba8e0f00bc65b4705845232f237fc4ed19311bf61b28ca08df7182464746f78076352237ac22d1a851bce3028ce48de300ac69846eb8c0a346a373c15519711b960728cbe865b1824196451d8a261472087c029021d078e01581e283cb00ac0f241e1805607821c7c02d071d025601380948123009c0484093804e024a090c03b0241047e01d811e824700ec091411d80760472054c039015102b601c80ac815700e405540af807202ba0fec03d03f907fe01e81fe83f700f40fd43a5807e0e921d3c03f074d0e8e01f83a2875300fc1d4461f8c0a187a360c7130dd518de38f86368cfb1bdc33e46738dee19ca344c6f70d11191e37b86468d6b1bdc36046ad8dee1ad2354c7070d5919ee383867a8caf1c1c32b464d8e0e1932348c6a90d211a0e35486828cc31aa433046c98dce1b2232fc6e70cbd1b8e37e86f28d8f1bf437d468f8e121a3a358c7090d8d1a9e35386b08dab1a9c36a46c38d4e1b0a35bc6a70d6d1a3637286f08d171b94345467f8dca19fa33ac6e50ce90b4638682d0801b1c3400646258e16189233bc70b0dc518e638586768b971c142e546378dfe172a2b5c6f50ad50b4634682d080ab18e402a46318c6e0152317c63100a9189e3178054801b189c0064d8189e20dac19585c90c0a0cb42b485c30aca188c36cc7210e261b642684d1f8c0a347a194c60906510cc6304833086571824195432f8c120cba307c6030c1d188e302862289a3181c26844d38c0e134a26bc60709ad147e289851e8a43144c2904d3f808634fa694c0411a5134ce0238d329aff087c34a4cf18b5633c2161c0430585340e2d18d0299bf183466f4cd5843e3352088c0310221081e02282068773011c1dc41f38066)) (q (ReplayFast.packedGroup 6 0x39d20aec03f02b93a3e007801500e13a360e882dc99bb337408942fd81f6044a177c2fd05de1752745c3bf087611aa66eccdd01f53a26213839685e30bbc0fa4115822a0bc4743c2ff0ba93a160c68e569d07169c29f4e8185f2044203cc07900f615f2724c441032202aa0ffc3dd03fd087e10f8e488f7b1ef43d083450fe139fe0d78d8a9cfb01cc20280949cf7036c04d4451805e038c038444b889611442be445587020e72229c45308aa15f273cc06900ce0e6c73bc02303e939d60ab81129ce7006c05e429180fe0a440604cab81da32aa738c27704fa039404e4e6f822e044c17d81570c01356e6ad88f711aa0d8c4124d5b9ab60d941b5880c9cdb04dc079811c9cd7036c03a80bc8297052c07b81129cd3108404e4e6782aa196a732c0df05320b12731c0750181398632c811e834f05340d381c29cbf054c08c4e5d81f2045a72dc8a5071a227272cc0190139395e09c811e9cab0c3c1534e53845209e269bc5e91a6d39462b68573055507560ea82dc9c9f165c2964e4d86fe0e6a725c3f908b512c625885d49c9307340f84e4785122f2a722c1f5061e08ac29f4e4385b2091c19f4e418a86365429e4e3f8b3209f271ec5f50ba938ee51f8b15032a2e5271cc0dd1b1538de2bd82470e221382644c48109da3222719c5ed19e538c667384d69c5f0b2c2f786369c5b122425946f983d21be270fc3b709652b7e2f58ade9aa318cc6a84e018b2e09ea6f0ccf30aca0ca26edc6ef0db907de11581f69b9f15343004d918a8a0ac42d94d2788e2349a0cec3710339326e2c18cfc8df30b4c64d830702aa044a360c6c10df135f66408cf29a7f17741a286109a6f165c6e74d258c1a376a67ec5db0c1d33462a98d910a85049600f8019024a3852664c0fb0c712e5e17381e0971b0ee46698e0a820704bc080c103020217525c5c07501b6026c04e869f017a2d5e1f785ab08c52d1e10285a9054d27be00f81a51b81258606e81a1038519e62b68575086110de21b8571085d19c621584170af919ae06b866b08d518fe16a83248c73054c089455787360e5c2ca8cc88a9f009c06986268a571adc32e445d80ca027222cc45908b914a601f803b168d13160358e008017047400581fa895715b42ba843288c716646f0440f81fe34fa1e1c58319f905761e18632824701bc1624051828603cc2538120802f0eec00b8b6900a203b45c783bf078a2e345c5837f072e005c5b4805101da2e3c1e28b8b01ca26f406f8a3500e6118c1df8b8d02462e440ae8b95081e12ac717440f802e2da402880ed171e037c1e68b97077e2e341f781fd8a6a116a028c961002e2da40ae803503fa2e3c1df83cd171a2e5c11783d6802f048c5c88017171a0efc7184017802e26f4028802f02ba0eec719855317160f5c1e280e7171d01461dd8b9719a20f341e48b8f17161074716401782462e4400b8b97079a38c200bc05116ae00cc0ae83bb045619e45c58e1f03fe005c1bf852b00e10c0e0e881f4815b08ac00f80fb060614a40fa4091843e081a028c051152e057432d40518ce2153c127815d077601445c9809116c6071c33c8b8b13de103c51a8073050a02b41eb8071171a005c1df8638815b048c5c8804f00a608c427e8b73171e0b9c23181e11a6e02b2207c123172205741dd80411a4a13f45c783bf171a0dfc2ab839a812305741dd8045044a01c44f783bd09890146338854f02ba01440e38b63008a0894692896080a319c42a7824f02ba01441738b73046219e45c5840f1a490146028804f00a6078433a864f0c7e043c0028090881f013c02983bb0082005c51a839b00e614642074671972e0f34338454f8776153c5cb8cd1079a0f245c78b8b06fe11e41cb4961971619e61e2867183fa2e3a32dc0f90225153e09185f9172114ae5c683bf08f22e3a262c53917191136261812e881f02440f186750c7d07f60918b9109fa2e4a091c051009e014c1dd83cf07960f041e38b97171e2e345c5837f0a9e2c2c09180e101ce03b451a89bd16d201cc262839903fa1464295843916ae2e5412784a5032e02ac32286570ce2047c00581e283ff14ac1cd41238a9e2c2c1e38b8b07822e341bf804707962e3c1e78b9702ba014402983bb12c23494112822b046208bc5b18b5716e62da40e38315089a100420e840f083626f41278679146a113c1dc84a10a6a07fc2be867f00fe196c05f8187024519e60278053050a01cc33c81fa889b08945b18b0b04622dcc18a822f16d211ec227844d172a28d40d982ad032e35f20fec3cf172e0f1c5c583c1171a0dfc1dd83990a562d5c28c83cb171e014c23d853901ce03b45b189bd16d2071c14281fc8c732e3c20c83968a9f0eec1e58b8f07822e341e38b8b06fe011c1e78b9702ba014c29a853916c6153c71b847901c2039c0768399146a26f45b485190a560a145ab81c703fb093c0fe863903c538de1dd83c1171a0f1c5c5837f077200d402383cb171e0f3c5cb815d12c2349423d822b045e100420e840f08362d5c5b489bd0afa071c1278e37146a01fc06080bf048204a40124e37809e014c142807303fa19e604a863b0cf1153e23884750732153c6924e3580ee0272336c08302e105760ae8b91078e2e2c1e08b8d06fe0eec1cb815d172213161e38b8b07962e3c20c8b9282bb014c1dd815102ba055c5858b73152e) (q (ReplayFast.packedGroup 6 0xf345fa8225045608c45e58bb117c6071c17381e50a323aca0dbc0af16ce25a406980cd13a23ad452741a98cb21bdc0c380af16ce003c085c06b00ce070a057c03b015a03c40108139020e041407c8abb005206a45f680d7015e18d432c810a835303e455d813901e200642fb864f1cae194c3318eb117d2003c0378021072e107467089d082bb00b41e28634801f03e400740fd87aa01c2057c3bb079a2fd44b483c50e0d003e07f800e80a30f4c22783b8801f02bc5f78abb1d6e003c59180fd17ea02bc5f7831f15763ae40288b67079e06dc75c803b02ba06a20dbc03b005202b41ec8bed01ae35420aecbf1079e00a405680211d4e3b04200841913a22fb4067854f02ba1acc31e8e9283532fc41e78eb9007600a4056802117d60f4476089d1019e048631a86d1097d014600c805113a2038c14e405180a22c8c07e8bf5015e2fbc18f8abb17d60f441e78029015a0084753839b0a3204845f6841917e1048601d80d30c62024e346854a80a3003c591803b01fa2fd40578bef079e0c7c55d80ad00320084049812100a2194c5f88eaf13a2153c5f683d908323a9a090cabb01fa2fd418f80af17de2c8c01d800f01260f3c01480ad024227440d48a4f036e2fb421e80cd07521adc02a41b780320f920d4c0fd17ea003c59180af17de0f3c18f8abb01e206dc5e58d7304fe0c645f3832503520b7c34f810f0872192435983a8836f03f41d0801f1d1d048600f80fd17ea003c59180af17de0c7c55d81b7040e048406980c717da293c69e82a102b22f9c1898be2824300ec04983cf005202b400c86270d66194c1d486f70872061c0908eaa836f003c591803b01fa2fd40578bef079e0c7c55d8029015a03c46b9827f1a7a0c945f682df01a6192a090c19717e5024e01480ad004201a406280e301ba05744e88a4f0c7a3a9c03984010125003e591803b01fa2fd40578bef079e0c7c55d8029015a003c5f584a7036e2d9c2128be90242031406e80eb0c4e293c5f686b3087a0ea2212c0af0dbd04860908bed0a0a2fc21f2c41d0139048607e8bf5015e2fbc18f8abb00320f9409089d1053b3abc5f8412181fa2fd40578bef02b22f8c036803b079e0c7c55d80ad01e2007c01089690a9e2fc4329812104fe0c4c7538695040e2f9c2098425053a15f21f2c03b079e02b400c8bf11d5e27442a786530dee06f60c381c2836f2fbc00c81790c9e06dc4e88bf107ca01a4757400f815e2fbc55d800f07a23ada0dbc02102f227447608bf0801f2c8c0de81b717e6061c0578bef063e03c400a800f094a06340cb819902422d9c5278be701ba362c150827f00e106f607e8bf5015e2fbc18f865d0daa2fcc25283cf097d06de59180af17de0c7c0788eb9023d02be18f80fd17ea2aec01480ad01e2007c01089691d762d9c0de8beb07aa14245f680d7079a06dc07f81791646274401d8e9d0c4e352c329811f09420ee421c85a70a7e081c14080af149e02ec5c541b781fa2fd42848bed079a3aec5b3831f15763aa401480ad17e6035c01d818d036d06f60de850917d9193e0bc89d117e2039c73445f7831a2fca293c5f3020106f605680fd17ea0c7c55d80291d762d9c06b815d0cce03fc0de8b22863f2aec09f81431d7a2d9a13fc14d02b235ca07ecabb004225a407e8bef092e2fa41ee839b0a4e3a1a07ec0fd0bee2ec455d8ea9015a03c409b85ff17c60b9c087864f0d2e0c7a085ce8517e503f62fb8abb02162fc4083810504fe03f40108969092e1c1e5f4839b0a4e1752085c10b005202b400c802116ce05e44e88bf101fe3afc591803b01fa3a245f4870717da0f1431a866903791c1e07384211c4a1c1a760c4971d4e109c5f44ebf818a035c71a842117d909fe2808bee84eb09d42b9827e81fb0f8c07e8bee9d7b2fbc75dc50117e13ac624b8bef09fa2fc236fcabb092e2fba2fbcabb004217dc75d8bee8a5714ac1d340fd87ba3ada056c0fd17c608745fa8215176225a405686de9d0f041408385d48e0b056c22846df804203f45f18215176208745fa81ff17d22aec24b8bef0bef13fc5f840fd80421b7c16b870501fa2aec2fb830d03fe2fa424b85ff17dd03f636f82d712d203f474347058e0a007c7584eb583422e2a749ce93074d1b7e3828209003e17dc75a8bf5042e2ec436f81f49d6b17dc38285ff17de1b7c010896901f62aec24b8eb48bef1c1400f85f71d6308245fa821117963a3e34a853c8e0b082400f8ebd17ea085c5d887050bca179c0fa47058412007c75e8bf504222f2c103821717621c1475f81f103ea3ac42cb823907a23a9413d80991d1d3afe75e8bf5042e2ec44b4810705dd3af601089690bee17fc29c80fb17de2f2c55d820b17623aee0ff8eb7892e2fa2382c5fb06460824007801f12d22fd410b821117622f2c38281f103ea3ac4103859704723adc7524eb9894a2fca75bc27b082a335a0dec1bd037605e474e89d09d6b2fa4759c3dd07353ac60f88e4f03e93abe213809c9a7b005400783d91a793ab6071809c9d5702fc5274ea981fe2c8a753c497072e2fa2752c37f07a20e5a751c23100e13a8611183248263067c0984e9f820204b274ec969030e06245c58a4e9d3703fc0974e9980ea036c04e4e9789520e8a74ac69f06ea398a3a1c22b07ad1d063a1874100e13a4e00480929d2301dc3834e7581f2) (ReplayFast.packedGroup 6 0x1c0438187210e2a386a64fc6f3193e2b7a791c59d15bd3c861a0832c9d5b01dc7564f1f817606ca78ec57704f5386e70d860e9e371c646e34f198696184a78bc59703e93c561a48d1a8df70d1437d4f1384420b02179c2f30ba900c60198031061939061db85a71c813c4638c8cb89e1f02ec1524f0d89da35822e5c6050b953c1e3048c931e0d36a62748da89e1716946794f098b3a160c6d14d7d9afa1c3a2e5ce110b961c0c69787231bc138462b38e1097eb06cc03e80c08df72fd437d412380d2048a783cef50e013c161f784309e070f641cf4ec58cba3b12647c3db073d2e462408c8e96ff26ec5c0840516fd27ce4f98b9102f22b8a780c4e31dff0fcc2194efd80f2028234ec2cf0bb61a7277dc3cf02413be623885109def0b5c2ea4ef58ace171c194469d88fe1a72628c5af18a13bce2618e1c9b2308146c8444d899a1132778c5cd0c013bbe1c686349ddb14942cd4eeb879a11aa774c3c702413a9e2388ea68b9f173c3004ee78b2a20fa772c3e90dc51a762f7869c8cfb122464b84ff1c3d196602280470a8507ee0fd867d0cb13b8e3ec8e250fd13b8677085070a062e82770cc750a1e2e9a76fc1ff0c013b7607d81169db7119431a4ed99d0e05ba76bc3f90dad1b062ef85850d8214722d6c38d0bbe144c1f585850dde1ae4371851d0b5a101a76ac0b101dd3b4e08b8aba9da312242ea4ecf9a0a3aaa388c59f0e213b362d583f90af93b2e03b817695a72dfc0bc8ad29d93068c0e14ec78b56115a762ce8702ed37766b58ca48e2311942d845b383de377400e8e7085171a14363828b0b6607e46e441639942059c0b18710996b0b5465a4ec389020fb426b4cb5847632d2214c3ef08513b06120820503b1109621b83d10849100e20185b487bb0e041ee4ddd9a6a34dc1eec3dd072d17a62f48ddc9d7f023c2c982529d7b01ac03282bc813f039404f4b8595b227a40bc8b849d7708b415e4eb99622065c51d4eb794662c240cb8b869d6305fc5c24a5b947a2c4c0cb8ba6946328c459d8191144528c60c6818914c928865108b7b160e065c5184a2194b62cbc0c88a20941f2a0454f8197141d36b61ab8dac885311c422d4415882a10a42be4ddb8bbe0e346ed8eab89023aaa757c4c51cc5269e0bd817d134d3aae1f584d69d5305ec0be899884fb39c403b827c8d831b042d94ddb9bb61482753c3ef0dad3a7607280a29d2b15b42ba842c9d2716842d94e8f8a9a14fa744ca63170a062459c4d07803a341a361c0550d8611aa297c5e50a9a374c297853107a20dfc2ca83969d0b01a403681c29cfb011c1da80249cf7039c04d4e69854e0a942d58cbe9cc703a40e141f78b5208140ec81f70a7d393604280770865392624084d69c6f010c02081b29a5303b41634bff8c1a1754743816d0e210abe1538d29055d2ff615780df058d1c265ff8ac1092e2ff236bc5ab0dad15ae1f5856b0dc634bc36e87088db32b7c24384e90db138ce03b80a09b2316a41538d910a7d38ae1218cde9c5302cc22c451f8b12176428f4d6b891e0ff42704cb583d2076230fc4791969158e1198d6a89b313c4310861f0aca158c2e084d89c4b12246504e238b3238fc711827a9c33006c00f81709c2f006c11d8e709bf70d3c11982b3191635ac341c6830e35368e6d18cf29bd734fc6958dea9b7318346fd464f8b06193a643c583190d04560aa81148493092471b4d778c1a35da383c3cb0e0d06762ed8db8824b13dc0ce406180c204926e8c0f71ba138462b08e2a991f177c6474dbf8b3a38ca6d9c0cd1cf92e5e10a8b969b630d3c7084be381ca2f8a6ccc0db1d290bc611482f0895f031c2574d7f819a38626bdc0d91c2d1bde09b86f68dcf00c437346e5845a1b9253ec0db14f901d603a8e7a9ae7054c32d4d5187a2393269ec0db1cc534d62f48dbe99c30f446cc4cd5839a35fa669c03319a932ae2d580bb055d296e0c4818d14b5193e6d88e3285af0b5c3274c879b4638ca635c17915892fd6697871b0c252fb664f862297d715642af8e2897d308b469a4be3844e098c1634bcb844e07c217fc15502320bfc17e41a9872e06a41cd4bb181ce028a53ec0750d3e25a62d580bc928f16ac6c54943835632fa49fc03b027a18ca45ec06f00d20b1a41fc5e50a5d0a4606f80c1052235ea122c245054635ea41cc57108b520ce26184b68e0f110423546fd81ca026a36fc0df1b151b56063807308823924643846a8d6f15dc2bd845e8d2f039c2108e348d1315b42bb82768ce71a243344661845e32aa32ec085010615f2327c2d5004902460e680908c9705ac01246498c1a36ca31ac3e9080d18c667d85b48bef17dc41c883309ce20fa2fbc5f7127e13bc4a345f789ea13ac4a142ad82a6070a152c2ad0aee0a922a7c721192622f20cec19d0cc21ca4656427f84fe10b2217c1eb03b1109621784330b2a393220ccc8306fe175416c802487cb037465f43bb803a00840b743a981c6026e03b809a863f08dc37e429d94fa31c421e8c6a84ff166404d843684bb0f141be843b1d2d071e22c8ea519a6169c22d400f9d52003c5f789690be63a1a0dbce830771003e75c800e815f031c4e8400f801e02bc2878b66801f02bc5b38bed001e04f475e41a98b2a14ba007c00f01f22aea056c25d0af9003e014803b001e02b401081a90ce606dc0ae863517d2)))) (q (q (ReplayFast.packedGroup 6 0x2c9a040c529007a2c8429c8b5112ba00e4516803700fe113c5a48221164e16bc3b5407f818201fc0408cd6806f00e4516803d164214a44ae829f052a0a84151824508a62c9c5a0857d017e14e45a88fd50a520e0c01b872b040a1d64012878506ca05843ae4fd58b5e2d242818b4e8c2f00f45908039145a0a5411086169fa70f4c7e8c44f08f50a4614a84530a760a427e7c6951bc6081a7e6c88710f70dac43d415d819a05727e5ce0d0bce0bf262ac60d06b114ae2958c5b087a3152295c4430882314a049c52b0ded013e027804d01250cc62f682cf066107ee0fd811c8ce719cc15a4cd9846233627e4c0eb03853f1e1a486109f8b11fc24e4131829a04c27e1c06d02253f060ac8d849f7f038c764c1591d9124fe49f86449cff0564731429981be0a6473f4fbd86ca21ea7ddc33306b13ee67dc8351068624127dcc7f7068a1f0a7dbc3510fa53ed6036806f06493ece69289349aa7354c49b4cb791ee32dc49b4ebb8bbe3aea7b9c8f706c2235275dc5891ee5349644382b310c507ce11381f297870b941738bc28063179c0188d249c2f03a475d4cdb8b063432417c4c30a2220bc07081b298db021c0c2493b91020acc42e48398ada20e241fc5970a9a20fa417c4c30a2220cc0d9844f17e91d0e63a8a7f087a31b2386c47108b119f601987428c87165c0f58e16890724d4241864309f219f448b464399b62082241ccdb0905127e2ed8da2890b121427b84f3105d121641a84f91275120e49a891f09ee20820eecd671219023632180aa811704346a187190cbe0614045808d03021c5435887170dde176c2c7838d1ee6377c6ce849f042e0f3c0ee8483090a051c3864fb18b32349a7d7ce8f0b2e1534048883e8df3182c2f385d5091e1be40124cdb82d223ca224c3d319b611ec224857c81fb011c07e49f5983627d40bf8ae49b7b0d1c6de4fad984a2b6424b8c349f570d2411a83691f5316945744df98bd637e27d3c4730a2137b62c883530c2115960bc89e0866313a42438df91bda0cc439085650c453bde2f584f70c450ffe2f3860b07fe3bda1fdc3fb016e117a30bc0df05890cbe30b832e9f073e0c3874e279ace1bb46ef4ae995d23e9c2de8e269f4f33cc2db8ae89f4b0d946df4fa38b0618426f0c5ed1bc13e862c585d90c213e7e2f38091040e088c1834f9d845607ca7cdca5f16fa06245984f9987fa0e227cbc48709d217ac2dd4f958bc604341764d438b1e363a2f4c35705a617a47338d429da3182c7684f9380fa06ca7c8cf8b103d0c362f3830705fe0c32269c4eb09a53e3e1f984e308593e2e7c5851c996f0d2c3e94ad386ce32da1f2c1a107c921c61b8887093c72b4c4f14f8d86e2234a7c3c3691f0d1b261b888cc833b0e346b386c903393e2e3768d669f13345c4664f8786de23027c2c36f1a553e0e6408d169f03036406982529b4f34146d34f7f86e60dbc3c34f25919a232c79288c89efb313c0c78a7e9ac333ac31044ef89de3582674c34919d115a60b98e35047a09ea126c56904993dee0728e349ac334c46b04de98e4a37a27bcc481071a12722e1c4ed1a3d11a61a58da30b86365a206c469081a03442da4d018b020e346808d669b5317ac6d44f778b3a18827bac0ed08f534066808eda9ee7147437686109ee317b46744f6f9dae140c6484f659d56339c6b3471d8b4a08dc1b4834b0e3a3b3247ec60f0b0623f25f6c5a309da186a379c4e917da1bca205c3ed1ec90936126840a9edb167427b85eb0c353dae03e816e9ed303a41634f6789f2347a751c3e11d453d962d186d89ec7167436c4f6187f23d0a7afc5eb196132be2748cae9ebb09046f84f5b9a3218827acc6290c3119ee1d584588caf006c00f81768017195c33d800a9eaf01cc05446fd84ce1bf27aac5d51d0e136c0bb4f53820204aa7a8c0e5058d3d3e76786c49e9b3aac4884f4b9a5a248a6ddc2431b753c463158f109e93121c2738c989e8f3b0c6eb891a8a3f147c3768dae80f7028403a8bb100f6116a78cc3eb0dc513661b584d89d9b176c78c4cc58c163312758c1791d6137c63058ecc8e0f0334383406180b201826bec5eb1af9377e2ef8dde9acf176c65c451d8bbe14722c6c58d1be10bc60e882f08833011c20c4d3f9ace2e9a370c6db0dc21c0c6978567065d156e2ad8d3e9e8301b47a04f45868a1e7a7a1c0bb194d3d06032847a9e7f0b3c1b1832a9abb0b3c6ae4f3d8476081a79dc37f073137b66498d091bd93ce62ce85b09e6f182c2d48cc49bdb37b42684ee58b1e3b922bac57508693cd630485a5046e1b8a6c0c5ab1e6913666c08c9509b137e669787290d4218ac24384e91bf2188a79ac0bb05513c1e78387209e6713cc48e4d7d8b4613cc3114ce9859e0d945f5861119d235f212bc25704ca15f218fc5a5063d0e4e2ca83f507260092700c23d1c013ca6244860b1da23ca42594ebf814e13e45374393872610b270dc23305663afa15ec23d057935f65f58da28ac312042b04ce98e1e15946518ce88ac3386c2ad85611afa183a643c59d190d0ca616783289e63160c3074f2f9a0a3922796c5131a4636ba795c3b107113ca616a83b519493c9e00f816e9b370fa42d88d9b08893c962448f24826704040994d918482364234ec34b0d3934ae2ce864e865308d41a48f151a560ca2792c3b71c3e103c25c4e1b8c06) (ReplayFast.packedGroup 6 0x16106800b0c8a02a4002800703f535161b48e049a63089c1834cb99aa21d82553c3eb1c6232e212ac5930d021ae4047825487e30acc74940a38c0e3c62050c3f10711006669b8019084e375200cc0a1014600646fa402b804e00ac0168029155626542138aa69a2b01dc0b74ceb87b211ea674cf410a21339611483248a4316242908d62999706fc0e08070995b13dc65646ed8c32339c7a445218dda00ac01685d90a411be647483451139004600886f887ff00441ff40fd802203f2663c0111e510e4e0088392994b00446524c9d802239f20b1c01102c532360088ddc8c3f004430f4bff80222ffa16bc01105ad192e008864a97d300445f4441980221062124c0110491198600886609913004464e4b5380223852590c0111b712c5e0088d7495d300446bb438780220e1a265c01109951bd600886f495a7004468a43f580220fd255ec011198d29f60088cca87af00441eb402580220092038c01100e129d6306860b02e51bce2d286f294e709ec11f823d02dd1c0628985e105961c0208ec13b02391d7618c875c80630b4c018455f8b163bba277c5db09dd09362af824c8de717ac37947858bb21e12538c5db15a51d7e041875e8e9f11943a74a538c1a36ea0aec03902b921ee1b9887a949b16447e34a2d8bbe3de24fec58b1bb5043e09b810e817f038405f474985a61d224fdc48b1e55274e0638f5692bb179c6e146498bce1922183c5e7060d0c262f38308806f00ec01b484b834238e23c2c6031e5915862ed856083ef09040fb45b38b2e16ca3c1c6031dc91dee1b98ebe8df7177437d45ad8c0e16b23bcc5851db50f8e00883e3045e3512087c0f3021d1dce1c08eb28edf065c09b80f309520024730476b904620541a487f88ed30d4c1a787a6815702ac1a9835110951d9e7c18cb88ecb0d2c79f418f831e062c516476399420fcc7128ce11a660f4c1ea8ccf086e14442cc83a88ec311c465e845914fa12aa3afc011048e192a3aec283041a002a356c35b06ba0cd4185c5e70615191e3238a01078227ea323c3bf079627f21d1c0111d4502ae6d8879e8013191c35680ab00120e8a313c027018e189a05fc44f017d1d6e2b9856f0ada0f642ab44b9817616ac1ba8d8c87f700442d583b70a863d0c1fd82051a2a35d409484b88eb317d4743415782ae3f2a3aac59f0d8e1aec2328d9a8e9f0fa42cf84448e9b0a1c1428be08e97294c526828314d909462c382330566094200ec01d004205da3a4c5e706ae0c1a3a3c14f1ea6179c19246a1827a047a2aec6a11a5e18ac38d84d70aba1862153c243054d1d162d48e8f043e14ba0fec3b903fa06da399c01100863562397c3131cd91cae2ed8d311c91158e1598562802300443b94673831e0654582452b8a5629cc53a843b14e115ae303856a8c9f2af44e9817916d1125617482e713b100463b785db00221d547c2876888a7176c7c240c18bb634aa031c369046e3ea202fc34915d10046008874c806b0b2c229403399d63cc2017c59d06e2193a008c01100be030411c87730eaa1da43ad876f1f4a33ac01a802f00663e8c6b383411c7e1d7a02fc0110ee61d143aa80350ede093c3ad8d5f068217b402f80630ed20b1c64383710e6605a4678876519121d82127c5ed19d100d62ed876e802300cc01a874f0022093c3b385e50a9a14c2127c76f0e8a077c2898773069e358c38b87150e1e1bbc3478c8d0eaa178c30285ed059618dc24a82ec80231d3c3b9802f002200cc11c8769049e1d9c339875f0b32388c13c834105621dbc2c0859d005e00d46b187170d8e16d4230843107de0fcc3b08d0d0ec9093e0198035049d19ce3b4876f0a26178c3b986051a02359c7c587610e2a151469687550ec617b46f74617892e318a299c2ab0d2a0a92294c3eb0db1149601d8ce48a47077c28f44538a26353220fc58f1eb1106e2c18618853f2d4c1748b70849f17942994245828a2b2a060c3571abd020616685e30b1e0d146cb407f80fe1cec279873880ff13dc27c877a806f00f401c8529164228b401b807f010226d414f82450b2a334c29c8b1716a2107c593824f0e961d24060851b1692106c5a1441f81be3c4a122c039145a14a41228b49070703847e94245848a2d440608382848b091414f8081136a01fc01b8039145a00f459082250a4614945a18b17080a1d1c1278b2701be0b021c1c29f010226d43a58779011e1cba122c29f010226d401e8b210a52334c29c8b1716a203043c187790a36091479d8b42853f02044da8037007a2c8429485990a722d4414f83d3048a2d240608778853f00dc2cb8599007228b42948f3b16860a7c5a480e11fa10a7e294803d164200dc29c8b510b3202044da80c1080a1de2040c07f006e00e4516803d164214a469e844f16920a7c2cc82710b2e2c5c29c8b51018202043c1429f807201d4516424587a60f445a48405168502c633981ba8103146c5a183d11e7501fe294803d164214e45a88039145a0a5459380370ed616bc5a480e107a6113c23d841f169d00de01c8a2d007a2c84294803701c22d2403f82a101622d0429c8b51018223443c283710e7901fe01c8a2d006e03845a480db136a037c5938067007a2c8429482070122074c29c8b1704f22d4412780c10e9500de01c8a2d007a2c84294895d006e01fc22981d30102081a060c6170b5e)) (q (ReplayFast.packedGroup 6 0x8841494245827e09121f8c58707e11d8e27187628417082c710457b81c615ea293c1051655100e09f852687b30f642014521898638b21fbc3f713f50a2e2d0828a81171484045446986d611a2206c585081910663068418980f179c663487b90f6296c0c9818d167d2ff60c68191145521ee7be8ba686cf3f3443d836711ed2fe60d98e3701fe0092349c60d0d252b065608376963f0c4c1888b1e942710ec2208a1295df31d4504840518c527fe4ff8aee965f051409c8b2e97bf31246288bfa97573a647d8807496df2eac5b785af17412f563e987cb09d21f22580c2bb057201c2561cac3160216bc57b427797e630fc2d78c3283af3a3416e81d704ed2ea619c837895572b6456682e3155515ee72c8638886b10d42bd81d907e929ee53d8c6693af275c5d44ae18876369a063cae1018d2f4e1f5872a97a334fc52d818d136529ee2218a7a979b1f443cf879d1bd61eda5dfc4650f8d2db61a3834b10c12d9e16b8cba967b0b640124b2b80ee0cd40b749d193a22e3a0e9c1d3040d2b8606a8e309507166413d45758ada15d2528ca5115051a86350809104f12b060ea82dd03ae0aa255dc4650fc52a461148d9e8e9b099c74e474b8aa601c2144c74d0e960a245fc4a179b5619c24f8ce191aca05c45698b2a93a327c40bc8ae0936f2fc45df8b6c932f26dc4e8899702fa2aea4dbcb67136e05fc5484a0b9ad6341a002c13b000927460bc817b13a1275e57f8179141527164eb8b6c934f269c4e246738ce62cf24c8c991142d275e4eb817915812efe0be89d697731e64159879c85130a245e64b8585ae0c2256ec0ad0609001618a80048df71edc3ce879f0df61f42452cd0111490966134825895171e244f6c8150696208a4d3c9a713da05e456e49a182f605f44d04a2f845e28ba4d9c9b302f22a2a3a6c74d0e952dd61a1835111e927fe0bc89fe863b0c4c18e4b5f84fe0272550cba9187a05ec57f49018ae224024e0c56d1e39268e4d189c11539268e5c2817d02f6268a4e0ceb1138127165c48aa102fe271252aca5516bd26460bc899096d73a6c0d94ac986d634e2547cb29180a0c645e840ad84e202b214fc29f151e2a4c1718a9495532aa45648ad505ce2efa554cac905ca0b8c5544b698bba3e8a564cbb915920ba460349bf844e2ff415f499f805200b4013899e930b26144df4b5996ea08545ac4b5f96d62a0409d8a92960700f401d8b02930b03544c249bf930a036406889be967b2da45b7819916092cae03e845a943f287c73e4b1d963a303459e831517bd2c765af8b2b06222c725afc31306322f4a5aac31306322f5254cc31306322d7a50ec03b1439294606a8a508c4f189c54c4acf86222c0a541cacf14a1295609f8a82943f287c52a8191164d2b3e06c8e488c4f2a442d78aa0895f189c6a584ae943b00f401c8a1c955b01141108070853f0a7c17282e716a92a8e5568acf042e2a8a556c215043a2ab2339c673143f295450f42459b360912653c2651dd92dae0a0813f026e2c1a517c0411abd27560228070931b179c1908600930b261406780d713a926164db80d316d526065698ca6818f261451780c7136d0326064898d01a603344c0498d937e031c51c40c9819e035c064898c94ab06240c68a549507051409c8a829af7010406d807094a335fc6bd8a509d2f20541b288249d27089c116830a9cfb28bc582819716dd19ce33981891649261606780c91309398610c814105692c462d486588d0f04fc58842b58d0e0ad2724c0cb1471242e487851f121538e602383d100e138560228e149c63032c06889809c2b0b5c01281cd19752a360c88189151938160c489b49623050c09b8b108a4f04e40a38a88825b149c0964ce3835a0b0a5f2c35f06220a944374bd78016221a5e7c5970a5b1794296409f84c6027a5d9c21504322eca5e4cbcf1792086c1068bd697932f3c5e4821117c92f3e107821d04322f3a5dbc1cd19c521c617282e9176d2006438880f06de2002438c37310e1001614280048edf0f043b74b19841a086458c476f88861dba6fec2d31beb1edc3d483650fa537be2f587ae9bc30b4c3db4ddd82ee3e640124ddb8bc637f26eac3f519f10e8e0ac80eb0745370e11c85970af9017e11a805e9b77328c64082cf06ca3782179c5e705e536e62c88faa8edf031c3b74db1844e09841634da7877e3a5a6cdc143028e05245494d9790362094274881c9b1b01f404182aa9aef109c71a4d758b523a3a3d0c5df0bc61e826b1c7ab0fba0d943dc436186c21ed26afc0df00e135667c98176984f011411280708d231a447ca4b7d82fe05f454f4a9788ea11cc038499d8ae215b4020804708bd22ee2ef85e311750ffe1ff89bd16fa05fc54b43ff87fe05ec4ce4b8786de1e724f5c9eb15b605e45c3486d984e2b6c24b8c36900b02ec728456b868e15aa3fdc7fb10da0dcc40247fb86de0dc43fd45938282052457d456b846a164c2b54d578bba0d147b84bbd864e0de22b2cbbd180a0b9c56843ff8aca2b42196c23706d20cb21fec3fd07fd35362a78fa493730194192499d952e05f44ce46e382fe26e2118c22b04620c2a217cda70e1d08ee11d842e87030e041cd46a184723cf2322c22d045209d2201c41d072d07ee2c286c708061b8a0d2c13d097e355c35040a9834a12da005cf871f7a21ba003c5e50ba9) (q (ReplayFast.packedGroup 6 0x22e220fc70f1902340c48e43ad82d224521a3c7210c5218642c7890c86871c3c6408dbf11950cc645f834d10d50cbe2d482aa84a73a6471a806516d502ce1f5856b068e02ca0e9c587056608cc12941638a26077c34840b38b72135a031c06311ea018c0b181d301650cae1208cc6840716ac32c832a83a7074c1018f61008e16ac75385031ede32342e98f5d04820814760853f194e3602101cea71dae13946288203065716ac28d81cf1995080e76b85110be6080a059c16300c602ca18fc5a7075a154429e40b38166074e49b8331124102ce2d38659016611cc18f8ccb03a50c7e2d386590516107a0e9c0b308ea11c4239889306ee0fe430585a7058a0cac2278e991ba614f466885430122074c2be859b04ea0d041ac85e70baa11f449b831f0bda17ac472431f91a60b3c18f85df0b950cae1fc85a708be06cc1d9814b0e66059c71a8bf913d60ffa059c3f90b4e196422b83b3075a32941458ccb0b4e392c05983f908ae0eb432c80b70766329414580710996182c28884e31d320cac2f885fb1eaa06ac16b8edd02bd0cae16283f90c16169c32c8e830122074c297857d0b3609d41ac85e7187e1802145c55304023a0a101c5ab01761b5c41c85791d89073e10185530a7d053e145872480c7018c49a806311ee018c491858311aa17bc16785db065d040e0a7810280c7018c4798343123d018e0b1806311da160c0e7832b065b1c843148cfc839f17ac19685ab1d4e182c1fc8f611dae011c1e984750aba0d041a88349118223a444c8dc3047203044788df106be06747c58805140a073c25d854506462d922aec5db1dae11847b080470b3a160c7d18f090e2e0d7c36385b505622e72031c59d00c60d2c30a85eb0bb60cb476b84611ec2011c1a5859d1e120d7c31882b1100a3d7420fc50319190cb60058c7c86571674196406380c60d2c2d98b6280c717ac0318c9f1d4e16fc195432d95be23ba031c34b00c6220c4938bd71bf20cb2031c34b0b0616740318c9f11010cbe1a58b8f0ace0cba195c34b083e24ac4888487154e15742de832a883f0d2c64c89271212107c67a45bf86ca233226bc5c50b7e171c37084d68bbf177c447454f86ca153c6be46ed985a30a42528b32868723441b2869c82c7058c4918343124118562ed8f71119516ce3878dbb11950d0e47688cb06ca17b446e4163868624dc47b8cb7126a246c2c181630dda24aa0b1c91b16c61c5c38786b91946058c4888cff08ca1de4431855f0716303449841638eee058c3b185b3110e357446a43438c2a0d0c47a45b38b5208142a1434386860cc619889288687182c49989190ee213cc68187250e42324c6a08beb06822db41a188a90b6632840b185d3156d16ce35c890f08ca1d542af85770b6624ba5f5ce111956243c2c28bea99570cb46de88851e6e21825f5c3e90eaa3cd42d488848c2b185447988eb107f304c68146158c2a0d944648d030e4218a47664615869617ac41f861491bb0d2c41fcdbb0e1e0b3c5f586188c2b0d2c2f5861511ba13cc34d46158696160c2ce8cf51b461c842de8c930c5218520f7c1ef107d32662f584e91b9531f667a8c138e4218a464d4b45894a128c5a244e7890e139c64c862b1e35300e2ee8f96974316a43aac5850ea91b8630486e0973b20147ae8f61076632925c7c6030bb611fc6918ecc96fb17946e749ff93fe2e7215ec24305792dce2f782cf0e05281605d8a0496c70d2c20d4a058b562c046f147139a8a325438949eb86b20d6c16a81e90615270e5028af702f22e824d2c9eb16fa270c0bd89a496bb091c16c81d8895f00e4257400581960012586c4a509462c32595c4030d0e2a6a099c5e70265271e5bc8a9d05ce2d724cdc029004e266a24ac99b092a271a117c22f0c012c0e6e182391ca926f66098b2b18050d9e1b3800b1049251e22b894708b1005e58189bd002e2c2c5b98b8f16c631f401380d31a8d31f65b1820f16e5027e04f826300362f2a51bc03f007228da5a0c5f5029e3a7a08ec313023928665468a189327270c702899294df29bc5a081891729317e1b88d1c8a3715441d68da085830e7c1ce806f1ced07ce62f8c7d0a362f120e7c22704ae07cc66982c1039e32aa389c3690e252e9e5d3817b15f91ed63ce8f7f0f6934e62f587af8bda1eba633cc671a71367e3fb87690f3535fe2d58dc2913717c42ea47a391361e8c3f983450f7d357e0738e349a7323446e68846939b276c4d8831513991ed63cb836d0f69331e10282a899770fac7b14c758b3a327a633c8f306d6208261fc323187d215605587d110c20d34454434986922db442a835311e90d263db879906921f425b2c5cf060d2ade0f4830c898b13146c243319a820cc44694a3f947e065458a4a3d93662c4a4c8c9911479273e4e78ab702f22d92609c21b0432304a631c92d071a2432628c041008e116220fc41f0e41312619981b2987f0c840384c3d86ca232237fcd0b0c261c3c6828c810dfd30ce2ed8f71119930362a68bce97fb176c7b84bd791e60da44414bc980363c9a26ac58309a90a3e147829b0af9296e52d8bfd169e062453f46318b0618c420d43bf80163eca049c3bf01252ebe5a38bf4874f002c7b98bd686fb0df41de83a695a72b4c7634b2b842e08745e4830f175d0b261648de11bfa0caa518c0ff1c1127ee5188eb68527) (ReplayFast.packedGroup 6 0x141c20084a1134a177c2cc823d1c7e09ec0ed82270dae0d7c1ba81ad035e024426282c5096a287452a8b7d1de239e42a286e10be61b6430a860f06a213b449446e1933e03244d284e7016e0aa4029820f14962f6c5b086d513951b5e71b8e431b6a37540128b9b06fe19e22efc0890986128442a85c71336139c2ef8375035a06bc15f88330c8203244cb80ef008e15ac4d385fb0dad177e0b281611c6e390c227cb17004a0ed425942a98b8a04841e38c20853f0224261829f02ef01dc0bb80150dc10a7e32b85030112130c283829f0b320aa41bb81ad1bca05d441984b5051e011c1c342a98b32195c00e8e370dc2020c0428f931c7e388c218812719ca179476f429f8a0e0224261806107b6139c4cd8503134a171c32b84a1077e2c442d487451c8a1b8403e808301920a7c0d68175106612d46a885cd0c820aa463f8d85016e113c36c42a9932e0aa429c89a70ad7086c77d44e78ad62e0a14fc5030a0e02242618061077e2c44370807d019216a432b87451c8a073c4d283db0b8e007425081871f2636340938d85058e02dc034839b0db2139c14f444f8b8e02242508187089e139e55484e70bbe1b3a370c65716a604a40bb43bf86ee0afc1ff83bf132d1b6644f88ab09da228a36bc15f0aa11af60bd8af68d2305ec57d4685896e14d477840a182c238dc7218bf9162e327405046598a9a14b2320c03b0072288a2a8c5510e9518c60bc8a148c47234c46688c90dfe235230ac9310a3e24da307c91b122e030448c45f391a6147c46745c58b96177c2e285c78b8e2a540a18b828bbf0f2c1e28c228b9700f401c8a4a8b8f051c09f8ad68b8b04843618c370882298200bc01715322b3c58342e38dc62a4a0bec29f02f605f44cc82e3132916f65428179135916ce4388aa505c62b1a002ca5f166200145ec45a5850e292a2bcc22b03e115ae56b817913cd159e5d38c3a8aab2dec0bc89de8a532ddc565817913b5018608c81171c1a0182192ce530649146e1e584be89cf2b5c1738bc089af30dc2538b3a8973391c527448780ce26e2229c1431509113e14f82270cae3b1478b81f0883f2be45d18179140d102e1b788cc87b72dd444c834b11510cc6198876906a2213a1d6c4a309522cda175c5e50aaa2f3c1ed8600851b16cc49b414f829e13b4274891283f32b345bc817913b9053e7998914816f27646358b7081570ccc6aa408980c60eb4055808905d602dc0fc8d79057e053c0b4892109ce24a42748bfa829f02dc0fc8169051a053c445888d112232ec444414f83f235e40a7428d8b4e0a320a7c5a506be169c490893310c217ac2c3823302d224a4274814f0c450bae0448936851b06bc21440898156022403183ad016e0a340fcc375017633c40fc84b8851b018c14682eb0b4a167444142eb85d6247c42f85eb09d20d4c69042eb8b060cb4791841e851b05a4466888108a6249a101ccf5040502de6d68375016d022605583ad00c602241ba80bb19e212e46d681f998fe08847b48b6a8113018c0c380b7126a3ecc44385830872168443183530466346c31887170d021a143638e1b03a63e041f880890a8a0f34741846b03f21af4320828c816f169c32c8dad1a2205840b281af016e150c65a840a816f0d5c11e85a70cb20b4c0488f9f0e9239c41458323152e20e2055c0ab126602ac4908063075a02ac49b88a9016e169c2f5844f1e46121c274872311a61814165842f1f5e3a3c1ae82bf1af202444b58bb517e60bac381442f910a181468b851b0e4502de2d38659016d102e1d98024868f11fc6ce40ab81560eb403185a70cb202dc48f85a7126a36a426b82030e420d1c3148d1102d2102c45c420391a2345c44140ab875a169c0318659015602de0b08375017612e410182050acd02ae1d685830156248c05b842f0c321c3c640841f9196345c43f40b79246169c7d7887f0b0602dc307870f1902345c46540b78bba176445a40ab80c60eb42c185a70c1a14a41ae82bf015605a405b86190e1e32047918fb317e6003c5f8850709fe2fbc2528b23195204bc4cb8065142e01ea05bc2bf0b4e196449d841f001e10a465e80b7076600940d78e428a53169c688856b1f5e14a201ac5ef006914a62bc859d0a523e5c2ee889c8af316cc24388d50bde15e22d9c351115515e62c186030c321c544558035126115ae2d38d1109ae05a420fc41f11023e24495456782ca2fe41d989808abb371c453453d86a6217228dc035125d139e442836f11a510be1a8835310990d361a888a082c7178c1a68162883f1c84314841f1a1e22b220fcd431211102e6458b6910d10eb61d6840b075a018c20f842f1236248c7a4862b0e3236bc49885e91c06218a217c3ad00c6107c273851b10b2244c1a9842e8a370fb437f85a306a61b6442d44e79b5a0d7c1ba84e709da346468f44e792261bcc43e43ad80c6113c03183ad02d224aa1d6c06309ce0eb428d81691239146e68187210c5205a4701885c89cf107c03181691b5a0d7c2f4891d122a24942f584f30b1217646ec442f9a36121c2f584e9085d107e03184e7083e102e49b892108162462273c063083e139c1a8889f115622846858f9689cf018c20f851b123622ac27389228a371bfc44f8c031225107e20f844f09af0d440b488a2883f107c227c1691251107e0b483ad125605a420f8dc70836))))) (q (q (q (ReplayFast.packedGroup 6 0x5c6c282bb05720f5c36781f883ab088400080891c4a0754135874d04b6098c13e41d58112000477981ad011200047128e99044214847528ef30252018427f85030a0e122430584a1030e05a41ac83db1c6a121c117889b03aa0b7474682a50c860e9c60a85651cb508be2e38a51179e02540fc86cf185e308c5f78c390b5e318a0fcc5c717062a545b88b89005207e2110c089000238942908ea51de6018427f85030a0e12840c3885506ba171c0b48e3309ce278c1df81ab078e0a0406484bf0d96352c36789bb13a628ca00bc0c90112122430584a1030e3b54152801703aa02dc44d89a703f3087477d86cf007228ca03ac25f04e615f2000c0751cbe00020f9c4b7008e2d4a0f3c4371d2a2eac21440b18b9a12d2000c0b100ea000404484a103e614340f341f38a1a143c6188ad9186a050c0f986cb0a3507ce0c386530dee067c59c41e781120f6c0d1819f005705840b2802a838b2bf430b8c78834b31bc57a849718b105de57f8c7b092e3192077c239013209e2058c0750a1a02240cf84b7008e12d41ac835d0ba60cdc0b28b17075e332c0f3820103b1028646988c71f16233a03ace5d00ea071428480010112268c0bb8089038a142403a80011346357c23880770822108c73d860d02c208f467c80a1035a0dd419c84b70a6a327466b8aa1096a08ec23e81c50a12022400084a1030e02c461a8ad916720f3c07981a481630ed45d340a1838a01d400089a31cf61424050808880eb39747dd8359038a1424044800101de0d7403a80b11e3e20ba058c5091c6e0594644812705162a5a03ac08902ca0cd419b8e3700ea2d4c4178b4704c23b0203ac0891c6e0cdc62a8187024e06ac110807503f23ed4243847a80eb0c6c03a80b101da19847ba826908923bc426340b1863626441258d55138a031c0f98219050e09bc05842218112049c19b8e3708f211dc30f8599044207e41168324844316640d58127066a0cdc0b0831b03e609845568661086a3bc43008c83096507ce6aa8279007a273c1448be481df022471b8165066a0cdc62a81c50a12357c73d842301ce1bf4208841d08e209b40778baf16a503be0448477024e06ac0778017184e3bc466b84b283d7099c372822f1ea102c605889c70569071600080890377130c288417b94f610ec2208a7882471a1c595813d1501025604a829f18e60f2462b40ef825238dc0ec8bf9162e0e240ec8c9c812b0f2c04a40999bc63354152403f848a366c01f40759b3601d2025c5bd161101260bd8276805712dc7218c9c8003139404485070986012c62a835906ba3eec19b8001013219c46eb826d1c6e05940b08335066e00ac0ec844e805700ac1518d3c805731240938017005500fe03a8b76805714ec25985371de1005e7da8abc800302246eb80890986140c025835902c205941ae85990a0e3eec71b802b066a0cdc62a8061080212840c3801701de049c0d582611b0a00040ec402b87ea2c5c21884190965000601585990496100402486790002375429481c500ea00fc5008af302f22e7a03ac141028a2a6a01fc1bb0072032401f8539012a048c10a80748377263c3188a3a812b0f141e68c6080eb048c31786c30cde078c5cb81f30882285201fc0c9012a048c10a8075007e00e453b4123978a2d6c52386d5139102565cc8647078a05e457540758c661b0c35f829d1d16110453b40498442104c2be82970d2a048c0118b7d073500066cd80c90496100433c8dd5038a000403a85390376025401c80490d9e28e20ddc0c900a61b3c5ac409582423bec1e38c5c80eb032403a86cf146e2d64090407587820f1c62940019b3603241e5851b00ea1b4c36686d10cea18ec35a81bb0a7207ac0908039000202544bf8987172e260a0f5caa303d611041488a41043a2922148c215042e29720f5c555042a08745e341bb819214ac0dd8e8b0882284c52c8b97148906ee24b8af081df1004283850300963eec1ac8165066e0cd41ae8599002e06ac04481271c6e130c13c80ef19ca00f40dd86790aa214fa0ddc55116fa35442a0403d8122335467740179c6e02241ae8c5506820184261883303662d4c00b82610522076200bc24b011212840c38279130a2d1c04881eb17ea3544243899f14aa105c01e8623139a005c0dd81790cce2b8c55f8ab50eba2a2201eca550a360aa4366803d0076000431d80951351105e58e8622855329541e5851b02421b2c32982a9082e2ae41078aae882f1bdc4d5817916090aa610c8b19041a1bdc558404b8112375c025429f878e0f3c62e4075879611ac69d851a8097022403085030986141c20084a1030e0a7c30681650bbe109c20b842b00ea026411e80a11b320dd40d68339106612d402383af19ae11f458b865903b228740568be303ce14d45288071026a012c1da842f05521a445d2442f805200b457643b58db20a341a888d30bda10ba154c2a900a612fc36886b502f611bc35e8ee082f72b0c0bd8b6e85533bec09083cb18ed012e528804b17de30e46118c2f043600b42e2404b90da294450e83b500a6012c15443b5897e1b2c36886530d6a0ed456a86f716690ed6383846f149e16bc53340a182ca058471b8e431b6a00941da8b9a80eb109c044860d0986026c2438075035a0cec25a86850ce101d603a81650141177e14f816502c2022403085030986) (ReplayFast.packedGroup 6 0x6c476b86fa83633a342a280790a9a14d40d883490f461f3413a82b10d821f120d8c07903a208fc0d88ac10b6e17b415887b107861eca135cc07000106ee2728003055e05a42fd826b1dae0e9c76b83f901121bec18482d50ba606ec65242ab8a8a33cc2f5854d055509ae00180890fa6151403c87c90f9e1f1c13584f31ebd0abe27280030bf617c41578e2d1de63b44094833502ce27ac64e42af8bf617c427285450c1602243e9816906b60d644f58d35055617ac15784db02ce3a1c65282c987663772157c35906821514272860b047e37f426d889a847f01e4679832b0bb60e6a001c4e5000617c411f812085571f5c3f58f8b0fcd08fe1fc860b02da136c44d82d90c9606ee1d9838882bb13dc1b888ca8243182c743816f010601f4050c83904cd000e03a85fb0be213943058003014238b47798ed1020204843e981bb06f2057403c854503a22a2c1a4823f060a34d40ed87cd0a3e1f6c3f1831b1ecd08fe03c85450f4609ac2a68f670f9a1f8c7c587d483a32b4460a8497183106ee0b682d9193905f63c483710f51048630585f11de604047688e2d094217ec01f89a5016e05f4488891b024232dc0b782450a7201f4233812282fb02dc250803f02fa05bc29c807d0192048c545837915920ffa0bec0b7094200fc305895d1ea60ce403283ff0a72250c064812307be13e41b888c88247267c4f184e70246172c1078ee88143000c2fd854501421f4c03c80c302fa0c14184815d03b63784099832b0a3e017c3e68d350f3105f60be8a8b076a100a0bec86d0f1213dc3e4415d85221f4a061c5f109ca182c0b684db1d0e137444d833d06720b641618025071214e42a6853503a20abc061879d0f6a29bc3bd83068143000c03a85fb0be2139430589a509b63a1c26e80a11222246c0908cb702de278c122807d080a11044c44121864e25742418465051a0912050c60b113617ec4d2848501420de41ff8ac9151609141928465103102860b6895d067a0ce416c864b07fe0e2429c85530a9a14d40fa82af0ff620040be8495155210144f1400380ea17ec2f884e50c160d0405084a1091238b47798ed102021374209816f06b60d6411f807d049634d416f82f30a720de429a857d04b20aac2bf8367000607443e982c91a5e1c6c39486191ece1f8a001c0c9007e267c4f9869913a2193c1e584bf03761b4c36881210cea057400186f1148502861a085f109ca182c05087d300f2136c209889b06b237f41648c9502650ed627c830789ee1f7a099c62119e617ac3c784f90fbd02861a085f10a8a1394209835b06b234d40508911126e0c1c2c783b50c321c3c651876511a9028603a84e50a8a17c4209835906b634d41a0860b09b63a1c44d813302de2ea403e80a1090a319c130c26113ed0286050841709ee13e4564893d01822362050c0a1159229ba050c81b103220542a780a0882f206c27988188827136c3494411906211944164403996e01e43d1826b062334e430d426b8e4218a464d832a84771f043f187eb0f4a0b3423f85eb1afa178c78340798b3a168c3f0407589ca182c74c80790ada15c42b9857f04d608ec2f885fb00ea05a40b38e871c663d5456e80010fa60c440058bcc86232b0415542718bb63c246438dee80eb15c42b6860b00ea38ca11dc07904d6139474c85450c1620e42f885fb0622136c71a8e871c66226c03380651a2a165c138874902560ce416c8e511f9e08ec4fd80a108061f4c3ce877b0f8d100e146837114de13e4307423b847607441efc823077f0d44403426b84d63a721dacebb11fd0e6e39086290c260cae18d87da85c720ac41680c1101d0746171878a80f3139426e80790bf617c4272860b09b63a1c7bd81d11135075e1b487b683a305a4719816703ae0e6c34481d106550e6e4f5832b8a6a37720ebc1691c66182c03a8add03ad0c6e3f985850e4a1c8436386290b62359c55d40798a9a01e211dc005047607e43fe407989ca17c418d80790aee17c430584db00ee38d47438e331136019c68a8e710c920c0a192c9111052209c279886c80f3182c77e8079199a3b6218dc4e50623182c26d852711350c1e49b8f8b10850b8e3c887950f2634043c641e788e2079a16ecc5115a50ae62d4832a839f16a40e742b599ee32c42db83eb0b823c44268401185a60042154c2e51cc1017e2c8805e854703b41ef8be8853f1fa427987e0853b147c40f429195921e22145c22b060d0a1e1a585db1b5e23f2142c0ff1a290a0e00a8059022509de0b9866d19bd09ce4e08275120233b40fa426f95ea05fc501426d8c9e16bc4fc4269850e2642133c60b07f2382a131c165004907e60fc84b884c32b9c0bc8b9484bf03bc1d3425b847a36aa015c1a3005508ee11d8a8f16620c545ec424595aa27940bc8b8081df3944077423b951e0c4c1888b1a845f2d5458f8b2c84432bf40bf8a08816f02dc75482e316e107e614185a4800b30140028be683ab2f645f3828514bd06ee1098219041a2eb20a4c14902822b5a091c9cb156605e45b040178806048a000c0010112005c0b48e5d03760d644d1819f1de506ee0008089002e38946af8ead0375005e04480011c4a1484752806103aa267c1108ef3024e04a427f85030a0e133c250818702d206ac0d6835907b603241ff89a509ce171c4f183c7097e1b2c33b84fb0016)) (q (ReplayFast.packedGroup 6 0xc49a8003001613940a58ef3011223444998019904207743878c8119461bac3b284828007000c00584e502963bcc01f8e5d0112244449b88250bce042449188d50bb6359c08d87150d623f141c68931003234d4298886306020d4c04789ac807f000c00584e502963bcc72e803f0092248427b890f11a6046c5a48b4316a216bc2028b271ef626d2024c4e502963bcc0448822807f02242728367007e1c3c64083d715920bd46df834b118100fe20d8349179e0a1a005c03f0f9e00fc3e984e500161224024809582d21f4464d870f19021ea47d287b68093030c0be87d119361c3c6408f671b7e387c3d6400b800600fc3e984e5012a338c161816904a6012474d81ab00ca0c8c2e7830b061236c41a0835b024603bc0054095800600fc3e984e50c160254080816909b601240958341069234dc3e687d1037637f471e83088257179c272860b0fa204cc138404980920d245e787d10f7a1be40dd8d0100163b5c61e87ba82031f4c1af8101025605a41a48d370f9a1f440ddc5d91a561ea2095c35f0fa6048e13887d0820305a41af83771dae04041a48bcf0f421f443de8d2b0df234043d6410184e208ea04ac0c302fa025405b40c98fd61ecc27b8d1c816f167467a8ef70f5d0256390862919361f42024c35903a221b40eb879d1dae1f2427987c6807f000c272860b012a3bcc01f893503760122045c34b11e5012607f84e50912182c00088d11b0e04ac2e78065000e38d40248371011626941ff8bbd0905022e1ac8fbb064e09aa024c0010e7a211441583bf1012022c420403f89ca025477980030c1606ec001803f126e244427280951de612243058001051a03fc6c385cf000e0a4201fc4e5012a3bcc001860b0246061c01f85e70c0204046c3403f8246061c27280950a420e8477984a1000603fc6c3868b007e173c300806b00ca175c71a823f009202dc27c80c907fe2b241b883731a9221ba064c9a706f20dec19d82810192215412a824b1be220e47328985132e16bc15489a10c4d032612285af132e0a6414980c8847f0d047dd8d2d047d098613689d0847f08fc4698919121e0dc4179423f883600bc38b88c9118e1aec11f42558556246211fc4f90e9d048e27280951de6000c30581230377179c4c68601180e1d1a091c00109ca122430580ff1b0e173c003882300020caa064c0c9024502562728089037608fc49a809511a20dc412a84f7123d095630584db058606c46db83c306f1025600181bb126a139411f8089012a0954158842f04c10ac627b8483116e252449c836b010109561ac8fbb064e120c12a4261934a3a6471a8f7b1c6603141258bcf0586121c00b8037143e26f415b425591a20b0c1b882611d3229ba11fc089104106ee001808909ca182c164823f09b60d0c488825500920f0c1bc8cb703760ac212ac9371222022416184e509b6182c1a08d0f0e2e1c3c38c8ca30cbe248c46a811b0eca23dc16983571c7a38cc356886303b6023c12a89b1092e06121a1c32500920f0c0ae83bb06f20ffc03b8d150eb22e12192c2c3068236dc17a892111a613dc62f42f5864a106c0ae84f7068508fe16482f500060224272823f12220d34024828d1222182c16189fb1716278c1228b7f080a06344d6434d926e0d041ae8bcf05231dd414888aa847f1394044823f009213dc49084f70872133c1a6841b0e1e05746408dbf1e4908fe2ce834106ba2f3c11f839b124232b4469439b8c0a1c84454892111a624bc23f85eb0e010b260018089104a0b2441184e509b60224305839b07860f5e545838887870b4c71e895c8737022427284db068219241c4c81517fa2032164c823077e379c3878c8105920d7c19585e50a622f3c2968e3306ba087c2b68573134e09144df85af132d0cae1df8817100e1cd4045881e85eb000c04482c305ea0cac48889371236161423283e90712012427a892287130d046db8d0f0e2e1ae4204808713a2270c0cc8193161d0cae0b38049068236dc1928f8d055f0abc626432588361c3c6408f6d0dd6232a17ac089104a0b8c4188837082213cc17a8c7085c7304c171416782ba01d4060816685eb2bdc24b8c5a85c72064681881a859316746df839b19e501264d28f7b00910aae42a8351179e2274452889e8523022c498423f8836176c387802f19023db447188970eae022c46b416789f235b2090c831101620dc208810d09e62bda061c7950f2e1e1c2ed817d1a55000e001814b09ca182c77980c30be23b7407d80890fa605a4099812109b6059c44d82d505920b5a090c07902420aaa099c35f1bfa3e4c7aa412180f2151411f40c389ca182c001814b1de617c476e82e30fa604842a2807901860a44099823f8e420cac3148daf047d0b8e272860b000617c476e82e302430d9c09042e389ca182c00185f105fa019476e814b1de615141c484db197e38d444d82f51752153417189fb196e2b241928a6e85c720944f683c3182e0b8a1e1cd411f22205a1cdc5eb10210e26272860b0be23b741b3c4db0c910c9627c860f00e90c6e11883d6860f33ec38842f388ca2742158c3ff03262dfa157cae7092e310a135c48304c106ee74c828513f506c65378b8b04c101d627c84f711b1000e272807500060abc0dd8c071de638b413587d30be23b440b485450362358c6a08f8b047f15343e641b18252) (q (ReplayFast.packedGroup 6 0xd1a1b3c5951dfd0d8e02c8057038504160828b3d02dd05ee0bd8742863f179c16b85d48403390468983b7063e08044ea812709910d861db8dd2848f16645c641d9848e076215bc3db056e1f42186c30311350ade1ed830d06c1029e27c85a3014e0ada1b0c3db0f3d0d3616785ed0e25053e3e987cb09b21eda097c07d13f502ee05d837502c2390c0a783b1130104562c78bd281ef03dc08a812e868f083c18a8524843f0bec10f4345854207346ca434384ea27044808b02822b12b408a432d87c2309a195c0ff033e3702192ce871d950c361a287b6860300043cf42f586663a22179cf450fa10bbe1b4836085c7130c30042dd9d2e0dc41b188f68593010c6b44007800e17942988e4f0b9e0bbc54842b7888e1aec6f4429f800614420d8c29f0362211a158c1191a7d0aae000879c80db01b46cb42a98b4e392a148c70d12d232f2111c2231cd103263e980c90f95075e3e981d70f9506c614881b0853f0a4441a84f709d220ea148c4f109ee251211dc4ff000504ce099823a850f24444fe893084f3123410282dc84e33e94406426d89e21c2c31587271eed09ae58b864884c716747ad426191d61194479425580ce089c2b4425388fe00d2001c5030005091637683ad09ad04ce27b8132810302043df423b924613d448d412381c232fa061c5831e7100861b688d48007000c01080c309c61f2a061c0210fa2000c01080c30246075e3e78cdb0f8d048e6d48da50f9104065c387a8819336a43e440c380421f4a05bc79b19161e9a010c0210006138c49480c30042032400180b70e4234246eb8f0d123102de06180210192000c6eb891911a617b45f640958bd204aa018cc6d1e09008606480c30006138c05b8095004200c40eb8c3311dd00c605b802109da00c44798821122e1c747538882806313b46eb88eb11920d2c61e8d4c804300c440e8927119a00042ed85830b3a030432480211e620d7c38b81650d8e364458b403189da0404306823b06820d4c091800105a600c4186835f035a05940f981e9047f0304428412387be04ac0918818847716742c1841b0e2e1b1c0b380010c92375c311860f06de0d7c11f887c82cf375c40c40958006138c06180c90476059c0eb892708361c3c640809482cf135404581668477000c27180c90476249c12283510a7a228c4668dad06be0302122c41b0e1e320465885ed119908fe245848d02ca3644012423b8c1a000c27180c3019202dc26a816706820d4c1a8885f114e20841698649156e059458b41678dfe04066eb8916816f040405b84f102cd02de05b8167924e176c0b341d7869623ba05bccb3016e23ca080c10109e213e46eb89410bb600bc46d410183ae04041a888a3016e229a0ebc60d030e179c1698649091a04041a08e19061a2c5c1fa8077134a052c73788330a9a3e7429a8cf88203075c3648101124d075e31680b71be5059e2c1859d08d223ba064c9370186000c271892b126a160c67e870f1a0a3d1a061c00309c6030c49b892902ce24ca061c0890192075c493881d047613dc2ed80c28477160c48e832d1ebd075e0eb882109e237da0ebc0b719361c3c6408f23103503260448825126a160c491892b019233f20b3cc751241048e3068dad16ae0dea00cc3630d39000e00184e51d4a148400c412183ae1f2200cc003003213943e98ea507161f4409087170e1e1ae4640823f00f20c4414f87c50ef21f1a090ccfd022f160c2c787d88097186c2db8f308043102c440401982ce000c27280191d4a1484044882513da0e24411401980063a9427285210112059c00c812b022e0f7a00cc4e502ce000c02584db09ca045c010823d1d4a1484044860b0716137409183350666226c41280190242115c22c856d0b563a6436f881704f209842c281db0ff6208c6f387150d1e3e542e48d9c824705ac2908089104a048c090c01905c60482091c45708b215b42d58e990dbe29ca08bc60b0bd20d5c26d816b073e3f0c1e1404b89ca136c0b380031d4a13942908089022e19241ae8e3309ce2694161804b094a206a00cc0191089045e324802080db061c091892b09d6248a010c1170232008403641678006059c2728ea5071624cc48789370b3a148449085eb09ee186c39286b90ef208fc48c41b1929e13ac4a541678476000c2728ea50a42059c49a88f30116247c1b584f70d35059e2728ea50a4209141c5825309ca182c752818709ba0eec1cb8069128e061c1bc8ac90586059c0d842538b06244465b88f71a1e29c438b88870d721de448d83f91d8d09160c383bb0cb601b603683968477000c27281870476091400c8934848b13947528521071609141c584db0b06094c2ed802f11960d1c44a42538c1a061c19283c2848b24446b387170d721de448d823f87f2169c22b423b8c1a39742f3823b0c91006600c88d084770f7417f860083bb0dc46df41d79a061f1a0ddc3cf127d053e7218262826713e4489412b8ff20d4c41141238016365a08dc14f0bed04062ce8d610835032667384d2818700bc47040b789e2135204acf77196216fc2f688c280932864507400b89e213dc48e400380061f3c00187d300161394001809509ca052c779817d018602dc390862919361f6c3f587b3019213dc08d837916922d0c202865b02da11744da403f807e3ae40c8818d145100fe5a68ba48007) (ReplayFast.packedGroup 6 0x254c04d8be30496078c4b1404f809e25dc24b81e0809f1abc33f820b0d5218f435386ab005a07944ad803b01ee145c28a850b12ea013c06280e901ba038c02a896712ae254c09a8219042636cc039896512da258c1258625043e03cc4ac404f8a1625d40ad86af0cfe082c35586b3005a07944ad804f12e609744bd404f8d4e1abc0f2895b007603dc28983d501fa082402a80cd01b2255c4b38a2f009e25f2105c1e512b60f1c1e283c9077a25dc4ba897d12e6056c075832d074619f44b2896d0416258a0f2c32b03ca093627f8978843b141c4bc421182f2254c34b897883cb000c4bc413f8a2e144c17381e48273144c10e83cf0a9504d6106821112ce0db44be40f7849a257c09c895b027e25640a2896d028e25dc09a895101ed0936195895b026e07866b9895883bf14344bb40c395ce2a1c0cb8a10814f3074598819714bd021e74982c6802705b4009404b97721f3a003c7d307ae001c3e38bbf0b0a1f4468081c91ace340c2a287170f921ae431a838b0c16122426181de800f1f1c5df87250e421ae468486291ace021c02584890c1616142af86350fe20e2c261854d000d021e78687ee80971c8431487250d8e1aec02587c707d2167c5df85850b62359c2a287eb09e611141d08da10f3a05a43d9834d0f81012e3e887c70f121f4c04384c309f20fa45df804b07ad021e3c487c704020fa45df87d3014e1e7404381e10fd5021e5df87c70fa60fa42cf80870e4a1aec363844501860e842a28da0840313e427a87ec83c30fa468180a70e4a2e843ce404b8b3e078438b8725009507862cf86bb088a0e8471641df800e1f320e4c585060e359a0c0cf411f91058e27e8034816f0edc1c38e290401028e2488024810f167418840358a0a000a018ce1903e9003e05188ab001e24d42c084810fa624dc000810d06a2363c6ce88250e320e2c277865f0302246c0da823b1f61003e4318031115600d40868331057e3ecc1ae800f1da500d63ce87f50fee367c05b86830ac500c645581c90902028c0438903120a160401a85990f863ee40868d8f1b3a1cac38c838b07da197c47c8471006100d648285810902181c42b8d531916148c39587150a8a0fb447c8d2d118a00d447d40879156146445d80a302c624dc2c481df090207843f2810d1b1e0d446ce87150e321cac1c586b10cbe0f9c24d8185030233e425d8087036a000c2ba41e187da3edc39541df926e16240b188ab03be078443241df8b12077c1a78c8b0e561c541f6868f11be0b2c7ca87e483c33b0c315871903c1058e45585191176028c12688e70c1a2d5c43584810a26181c0b185450b1a1ba47178dd71299058e165860d16ae21ac24086071a5a25342f781630fed093630384811156028c1268c8b0e2a148c2a288d5006a3d2a126c3ef0afe18345ab84810c0e214c0f08715006a375c43341e19b1e02da0e4c1c907ea1f4a0e4c327099e061c0b940a392220e3424080a30bc23d3436e86db0c561bbc35887191bbe072424e82e91f421fda0e4c4811bb5034e2618e1e814722bc051851d1d9e1ba2051c8af01461b7475540a38a3222ec2c5838d07d61d443a986ef0d72377c2038dff042e034c1e680a3039219bc3178f4f0499028e1c6858b0d7237fc1f5840701a6078428c88bb0ea21d4c28980a30b5a10fc236824d1e5e1b12126c481071a28b40a1849883c31c2c31587191b5e22fa0e4c1c9049a078213ecebd1cc5095611e827d1c3209540fa43ef87de294a110c22118750ffe6098f6c87fb05b404e43fb815626440cd8d3e87eb000441243e39d0e34521f0c177034a16bc38443dd89860a7a1ebc1d70fa10546280823a825b130c0a8812c83cf140c28384ff053d041665c81e6807f00fc23140fb81f6360a009c01302090c7e009831e8177004c05d429f80260a7a135c01304d5000e00980028477004c11d42a380260a8a1d1c01307450efe0098cca8763004c61f43ad80262c021cfc01316cd0e6e0098a968727004c3af438780260fea1b7c0130e090db600983e286c7004c66c40118026004216bc01307f90b260098c8c8523004c1c942838026329213fc0130c3d09260098bfe837b004c16b409d8026192a03fc01317d101c6009845080bb004c124405b8026198202cc0131641015e0098b16808f004c574404580260e1a021c0130995010600986f4807f004c1fa40258026009200ac07100270104023801508b200fc009872d00b2015c02d805d0eda022439d87390e7e20fc3a0403f8086011c4194015802a1cb41648088802b1cdc009c03f002a3144023818700ae004c148809d0506143c1b6403f808e00544ce80410d6e010c02284b7007e1e0427882670efd00fe023801518a20114021803f0a0a2d1463484a9169500fe02280470082010c01f8b0d094612940c88a26802b016402b8015002609fc04e807f037a0dba03fc0470086011425b807e84ff061c009801502e2061c271804300820d8c52d404587360e7c1f98057008e011400980410086328427185410a9a1dcc13f850b14b501fe0c3807e873f061c6b2439b873606f602c805703790e6e02c801502261cb400980430082015c04e84ff17a101fe03f877d09ea1e021c4c15706110dbe089836d8e5a0054009818702de01040218993009226940bc83331c750dae0c68a348593142416443478276)))) (q (q (ReplayFast.packedGroup 6 0x134110832b000a306c03a8e4303e2043c000880d100e026c03f4075800205cc77981770239001601a8275013a0e9c04880570009013642a803507b500de2868001038603140aa8e63036a01342838c0118223eec19582190b2600dc6278c791dc22bf45a783cb00520c72026c507068200040e180eb01ba3a14085807102aa398c1ac835d064e282c7dd832b01de06247798483009a1a8441c83b902f6246c6b7841b0e1e320440c81dd00e901360778001009a0a2443c88730ffa0ffc43b41899c32081c026828910f221d427887fc82ef015c0ae819b03320a345114155800200ea092cc4f032e29b207bc0670445027611c827b0ade0d0a04dcbc317760ba460440999462296a01ec15919c900c601e803501c6068c1bd8ead047a3a447df8d7312ba16a407181c302b633145be8030807b00d43068eb501c608f474880991b5a01dc7568db50ba60b6c04d80010f3a00f42838288813732840b8403584ea38044e08035013605ac0b685f90022062204dc0350136130c0448bd5006a12ec11e8a831c02130c647809c8137380411e8a83006a323c261809b097602760f3850915de03dc48389091b52243a04dc035098601b201ac09b047a380413a82f1067e04940d1835f006a076c541890113821b9c7648e8501ba116c2fd81e714160e6404e8155038a06c40bb81a50e1216bc48b41b189f213b4409883b018220f20aac28712550276092823d1c0209d404d82f1067e068c742860d1c7a00d448089c11d92037422d809d1a6607342a14125806a0a7a04dc035024a026c14f412584ea390c6d681251b69026e0d1809a824b09cc11585ce8137026c6b9895c8063042c018409b9c0209d411e8a831382079c160830f06be00d40ed8901024a35ac38f8e850a86026c0fe412583ce04946e481551216147c577893109e22492092c937126624a4487826d1045026e0f3835f036a076c08581f51c320f942708c971de2151404d81251265026e04d851f12620304467412591a624dc41189210b3a049204dc9330a3e24b201ac50f013627047008275006a3bc429f8649061d00d613a8e0100060bc43068e3d0c8a00d44d181b903d20c8c04e81b0837309d470089c101360626187853e813709d411e8e010456143c4e0860d0be217ec0c485d3067e0d7c743809b035a05940b483750122150c1c2802503d200040d8815f00c21f245ea87d10fa61f2c3d485ef1b9506c61cd83d6813718347008275047a240454185f10312174c743833f0bf606c40f4895d013a124c04d8f41022506c67008275045608f454181890ba60cfc4e0830f04e6150c1c1818b85720dea0c4c22b0c1a1924186417f890606c204ec16d013a136c6b5417998162ca40cb8a5682af001c3e24049941e2a34506818d0091055614e8822827f390c5e441398c9a0d5209ace431ad6009208fc17d0fa5047616e880c821f306c59c819514c503f645e804081ef24c44958b91122103960b184e081b30edc41940cb8fb6001c3f940af81b2032c05740d9949e03444c440d7815609a44e240d58c122dca067c60d078503361b28d4c815702ac4d1401186ae0042061c34b1e89027e00083de813734b46898225076e130c2d3845f0542081c64280651ce5024e12b8b02811b312c5728497188101fe5628ad106262a12026c22f009901ce2d9856480af029c061817f13ee262c0cb89ae80ab06640cd8a2280a706f418f8ab700ad013e2e884b4809b2f841178b3f062a303a01dc487038500d617d8d92801b093401a8951007625dc006802902ae2562006c975011a257c06b803b12ee01344b881e512b603dc28a800d12a6013c4bd809312b203cc0bc81b90cc6199433486b30ca619bc35a8ae11cae25cc2508052809f07944ad808d009e257a006c04d12e2003406d8d7712f1014e1bf8ce11d4a10e4200866b1dd6014c4be81ff0bfe0152006c08d12be25d40f2895b12ae0624049895901e60034039895312f225d4026897103ca256c2138ea512e601fc254897a812700ec73a8976811b00ec0ef407f8a2a024a01dc07f043a257a006c0cd009a25c40f2895b007603dc28b8515001a023432a8439087a047c4b984a119c1023628b8515011901fe0da84bb053d013628a8513009a09344bb83c7092e0e3c4ac840112f201fc4ba840512a615ec001407f849a00d601a897880ab25b409f8962809f06344bd404d809a0f144ba83c712ee13f44bc404d813625dc0268e7512b1013601686a7009e257c06c809b12ee1aac32986b303ca256c01d80f70a2e14540798625009a015408e80fd12ae259c039895301ca027c4b682a300fe25d41ea8973087a0e9204fc1e512b60854107872f12c625945db896e809b013c4af86a70ca21abc33a81e512b6013406a80cf01ae259c4a9897504220a8c087896d05be25e409f8421013e258a08ec1e512b6036401d80f700aa03f44b3811d053225ba08ec0df03ca256c73680f3023a0c644b68965052a29f4048897d042e258a07ec219043625b42ff897c81b307944ad803b01ee06240c5895712de0a644b380d500aa083410d821312ca25f41a289628137026c24b8958813707944ad86ab0d6603644b9802d0d4e013c4af86af0d1a19d401d80f70cb601940aa896d027225f404d8055041e14e44b240d9894e0df204dc5170a26013406a80cf12ce) (q (ReplayFast.packedGroup 6 0x18fc76881a302d206846b9803b06b60d2470a80fd054a04ac031879c807703ec2cc8507059203dc305803d06460c8431f8177068206840b481a30bea3b44190850f077e0224667803b0fa6116403887bb0fc203343d640fb8a0e0b24305803d06460c8431f85fb1a6e35cc0d185f51da235ac00d831f0bfa1154044803b011903de01e85071ad6182c164801b09be0c7a013c12b1662297c4f08c19183e009c5f3403d807a05a407b403d81ee00f419980f7006600f430585f50bfa0d7474084130d26137c6b584891682121c66180fb1b1632fc5ab8d7f073a042408f808c81f700f407b85f50c161a4c2448b41082600cc1a084871986062207bc3590079009616d8024813f0f8c4d14051825e05ba01ec60b0bea079c04f8d6b01f600f415b81e70bea17f42fd8fb503523eb201ec1e70c1617d4743809f056e17f40888d6b1d1a38f4768803d02060a7c07b805102de34546ad807d1aaa3e6c3c44051800206cc3e48051048903de26f860b06f206bc086837705720a0a04fc1e70bea182c743816d026a05a46c480f7007a3ed42fa85fd0dce182c743816d0bf60ce471e8ed1091e137c01281cd036e043414f809f1cf6268c42a82450f91027e14f803517160f6452d8789013e3eb2086c487045213141638265051d03de30585f5090e079c74380f7021a0ce4149813d1c7904360b6813481ef079c0888169090e330c6c4860b0bea3a1c0b685fb021a090c748827513461e2442a810f1c8603dc01285331b420ecc65f410f8c160ce471e813d054227ea086c169198636246c5810f06763a4401a810c821f05a46c58cc31b12182c2fa8e8702da390c012848f1c7a0cf474882751346043c3c4413d8ba61244247816d03b2009209bc13d166e04dc56b413d827a114a0d8c3b504021f920d2c2cd0c061c8c39087030c52156a0cec0d90986344c6968127053e08941cd409b81362aaa0c4c2f510f5034e0698d13076e09e20c2c5cd096e14e430040a989820eac054867a830738640b880ff03e505960b2826a80a7008c00d805282ef0b5455b404b8f92012c5fb8b25094a2fea038cc4700e229ac2218c4482cf08cc34081fb03a505560ab87ce829301b40008bd4801f24ac007893081030fdc012400782ce140c2848e1d0292059c2878509013a001c24484a102d2055416b800106023b8c04087f282ab059c284850f02d2122404e81551be9059e779832b07b9042652d8b8b021235540acc1991479001e779800703ce0522003ce250912079c38f8c9702d2056400387ab0fba1ee406682d705e505660f3871f0912055616b80008293389464b832b081e33a4345412b83f2075208ec12314b5046643d8032822b0b0c0af410f809619ca086c9a30f120afc0258a1e8213397469f4101884a3a9207ac205004900861b9802081a317f41c440278436009c06881bb13a503ae2d5865c81b7221c43785ed040502fe1db84c31c82116425b89ef053d01be0378067046200541b1828a813b000c38f409181220af204ac07d017e12da048c22d1a6100ee6fa803b06be36b46fe808f1c560be404880e9010d024601d835f1b5a023c1d487d303ce143c0be816919e2068467784ab03ae032a01dc08f007637d2047c1010fa500ee0ac803b06be05a47508d851e1e0f5a03dc12b0f1100ce04888170066207c411882100f6340440c407b80f61ffc41085a10122205c019881f071a208c2ed87350e6220946b387671f16389c38b87150e1e15142a385490d721b1c3588c811a5a103440d847f0bd606747e2878519ea12f40e580f505c20da4168407b8122205c019881f1046180c03d8807011e20646b38f8b0e2a1514696880d04a6206a03dc07b1032023e04888170066207c4118d01104101ee2f38033103e208c0488817104a01ec1698f8b1c4e15140ed8d2d1d82206c6d48249103901ee40a88251046024440b88211ace1c3c64082708067208c2ed8095103a182c04e8033102a01ec047881907f220946bf87f9049e2032047c8211046024440b808f1a6e15140e4408f9042167c0488817102a208c2ed87f90ed608d452687170e1e1e0c651811d1de901ee04e81ef10421ffc01988151046176c04888170ff21dac52687170d02386c3c44033813a179c2f482d30f12024441185db0ff237b438b86810256025440e88171da201ec3ff8033101901ee70d88208067206c2f7847f0f12024441185db0ff237b438c865f0e1e205c047812b0c06209401984f3103216ac03d88211a560b0c0c28183021206d411d89b312aa0c5c31b409d900e1e2404f880d0596024440b88231a861c54347810d0bb60bb40ed852e812b1e2406d809d012a027a06dca8b013b208c0488115102d024641288230bb6024440e8f971036059c66d882080ff389403f40919c4a206c048809d09e601fc40c409d9046176c01940919046176c712881b0122206427980328123138c305876108e235447c78839086e3ad473580db0a22073c021407f87f2182c27185951942349c3b08471086635ac03b8107072a2e3414881c7048239aa019c825104620840198f5e80eb179c3004071888210ec53440378336066451540058232143400081c301d60374742810b00e2055473180370a0e0004002837b05020134604822117e2052410c8c3514c627a461883cb088212ba002c0010216) (ReplayFast.packedGroup 6 0x2df40fb8049012501fe05c83fd07260b4c6b9807f0a1e007c06a830b03da02842cd8df1109502e62838d6a815b142c0ad89610551008e01180ac816f0ebc6d0406f825a1442011c0c1004628940c88b0a80d7174c035806e815b02dc53740a789e213dc3e480070f950126199860d171602b2018c033064e092c08d80310092159c05380b9027227ea06ac357004e00c4066ce7f1cc6054c4ae40a7814e2cbc5bd40b7831e28fa059c3b301e9029e0a2813b02822c546e88a9e80a301440598378813f30d44f48c2b15b2298c3b78b38806f027c01b8a7f032a2d3a02ac0a700aa2cec0ca8a6480a3014472f80b701660eec0b9835907b63a1428680cd00fe0e5c6ad81d0819b0d6405b805101660f6c002814d00660f946ad80a680a30d640598a75016e00cc1ed8051050a2e2c4fd4051816e01441ac81e71345014605b83db06b202cc0198ca901f20142061c1731ed635c406440c18046064c0cd8a1a816f034c3db80b300661f44061814e816700043e887b706021f4c6ab87a880bf00cc059805f06ee035406585a102d2176c2c1835f1e621c5c36385b508c2030405b87d3019a022205bc5db1e621c3c6408da90b8634ac46480b71195030649580c111990356065835f1a4a0acc11f405f80660dd4059805f01aa02243db40d5870e001c1ba858311ee23bc68688ea819b068c1ee40b380be00cc059837511e902ce01980b301121f42059c4c303ce35e415f87d1016603341a081a3053e39ec4db40cd83ce0ccc5f840b386920d6c5f8405f80be24dc06682350b0e017c193835f0066167406a8929016624641f683490c3902ce06a89290b3a036c48780b30fa1036e1938ea706ed0356193808301a7001c02b40cd90c2017e1af80cd0b3a017c11f40cd86be218c19488d481971e7404480cb05561e744428dad10920d4c443816911021bfc43e819d033e0362065c01906be221460980da805f00640658887019a00bc003888c805f176c066802f000e200a017c02f000e21d2066c4f10065032e4438019006613dc44585db09ee00bc439402585b20092054c4730151032624880e4809b0d04026401382d2004a011c1990045022e3058e86807b03243e8402d805a3ba200cc08b123e022c01e818700320c9c0bf89351266176c2f587cf1c1e022c01e8187064e05fc49a89330ab216442c4861b10be24b439085e90c52157200cc8d10116015c479808b007a24cc00c891e80ff138c03f8104811724cc003803d11a2176c4938935090213c42f685ba807b24d43e78033000224cc2ed80890106249c01e89171e1a18ac38c8ded10be014c04586fe807b00cc3e780890f9e24cc04189270986079c01e8ef91eca243201ec50f007902fe05a8475107102e605c89fa813b130c04e40b994420b94024407380e60c143cf40ad853200d2051c22b16b9020605c8080813f049459f4097833206345c9408d84ae02b401a4083800e0222037c06f1319014e029816480f7022402b40718b42059a02bc7c90f6e1f443e980570f3a01c46dc879880e31edc02b879d05de08dc3e985eb0fa212840388bd509e61f1c2ed847f1e161c840d28c930c521e7c6b387c509c635ac790807a80e31f442ed87d10fa617ac02b879d0f6e3514390862900e216e4352407180ae1e743db87d30bd63514391847f00e101ee2cc860b08e239340bb807880af1f442508057019101c606a87a880af182c3e985eb0fa21edc3e780570b560fe423f80711b861f343c282cf0f5101c63e885db0fa60d246fa8f0880af1f3c3e987d10f6e1f1c0ab8d030e4218a479b8f150f31014e306835700a500f606980be807700ec5a58b45169d00ee01d8c79095231a201dcb451b89009e0d18dac8047065c1b5401f803e00f419083230bfa001c00180230112144413f839b02a9008e01185fd0bea00f400f8003000e0c84191860b0bf6009c69b803b0682015c13f839b1e063374038809f06f2356c54581b1055d01e630580a3063d00ee01e8027004617f42fa801f00060c84191829f0c1609fc1cd82fd000e00ec03883791ab6357c6aa407186ae357c01a40278bfa17d401e801f0006182c003810306420c8c02b827f073601c403d80791762009c4d183330246046203cc0070077047c3e98079007501ee30582fc80e3047403d40578bfa007c14f403b8fa634e40658117093d009e00183791ab60d6c1a48c1a804717f401e801f0642008c694829e804717f401e801f0642008c16280ed053d008e2fe85f5007a007c00183210646182c1d6802305923e9c01383f30b3209fc66e8f01085a07ac5f1809707220e7a013c2bb0bfa007c0018511006600f430580070bfa007c001832319d6337409981c4804700f43058023003632d418f829709be09640bb401f803e00f426f82d6803f00ec01385070bea00f419183210c7e3b44011860b003e3d4c2fe85fb19863f247428cc901ba038c09f82f7035200cc21b808d0096244401b8aee809710dc0ae837115de231a01dc027003e330c73f80dd0315009e283803b0c1600f419185f5003e3d4c19085fd0bf6001c7b48d6b09c23a1c664896107520ff42e9816f06f2356c1ad8349010614cc0258f9f00ae009a01dc01f007a182c2fa85fd0bf634dc6b584e119923a141fe838106f2356c046401f807a0c8419185f50a0e35ac164801b003e))) (q (ReplayFast.packedGroup 6 0x330c74280330a1a143c42583e50b56155c03a835d179e003c005804b189d0056004800d00260054000850d096e384c00b83af077d005e118898c802b004428681e70066060c6db807d006d004e006800900221434287800503ce088400a860d002e04dc00980350036128405884b71c263a1c015817119863864042807d05c60c2460481010c8202bc6128c350af22ecc016401783ce08840088017003702240364017802a183400481e704420034008850d0a1e001405884b51c26123402c802b02e20dec6618033010a0c240268855051a0a6c27884f913e2023404d88b2802b0034004850d0a1e00140f38051003e018c0df84b70d4601ac1df8e39015210dc0d189f50052353c137834b04c223a2006c32b001300140f38009006629d400881731416386400b89a30156005419b800d197e362c161806f01fe112c3ad8080802f002400881e714ea00cc5c58098801300240448001000a06ac1ee8021002d0026008800900360224002800107ba008400b81291d95006e044800107ba014c73d40098112128400085e7030e00140f389a31a7e264400d860d02c231241698357089a12c4043841f13fe031c1e0844300121b4425f8143028e2a7200dc1e713460224000800506b60f740108017035a049c6aa83a701de016c05b83ac802f179c25b8e1307a60ec4171815f0635001600280e703ce143c0708011002a1424044806908f2006c00e8397133e12844c8803901da271420f89a3018a0d6c01181ad06ee005c25b856b198214e44eb4023800a039c0f3850f1346006c1ad80ed01c2097c6aa401b83ce001428780e101ce004400a80ed1346035c19b8333065e032a00ac033002a05ca002c06503ce006c012850d038203a406e80050022007c53a868b1c3200f4110895d019e1d642fd804502e209dc1bd8023023620cc08083e0807b00cc0f38db7006d0096012801b00ca079c3458033134636dc0068d548037038c00d802587ba022200dc06900ce01946bd80e300661a2c00d4023817e03aa010c4c3011100561fd89a2801b056469f40038032000c02b80230079000e00380030f961edc3e987d11bea1ea42f682cf0ac1000e3e9800d0006001c0c387d10b06179c1698053008e017c19f85db068218443878c810f961ea41eb8f651b7e1f147538b86801b1f4c0be800700661f443e584f104c5000e3e880210f3a0144006860d0f3e177400a8b570fa6000c3e287cb195e0ad43e484f1070e00ca00ac015000e0f5a00ac79f002a2da43878c8102421f4a010c0150f3e1f4c3e88b690e1e320468b87a8801b1f443cf80210f3a00545b487170d8e1a04301879906ba2ee46fd83f104a200343e6854503b601c477387c480431f4c3cf80150fa22da43878c810bba01441ae87a9190e17b40be8cb102d2052405d83d6802b005400381e706821e7c03083d71a260d84696830f0bf6026a00ac0110079004e0108fc100260084028802506560b6c00a803300aa00ee0088e06802b00840288013004a390c72f80e9037e00ec1138bcb06060bac00a403b8602141c04d402580a2390c72f8d491b6a385c13e8bcb0002023c0394021802603a401082d30122337a010c0251cce0084012850d033e01ec25b804107a200a62838fac804b008403d850d0042067c7098d7306110086066801f802205ca009c0e91d92068c156801317520c22009c1a302163da40d180e9034e0a6475782930026068c0088d0701d23b2414c81a7006605e4731815b055a3a147578293003e046c1dc8a65185a2f7461b8adb167609141e0802901e60d1c18a80a511b1007e2648d7503ce35447d640138066004c41c816314c62ce40cb8c3a802729d45ab801100a235d412a401180320044009801f000e000c0f3813107ca0de4017401f80260044742802100060604011816d000e04c41f281e7003e14346b58025077200ec199802e807735cc756813107ca0c240bd803b044224f44588351013d00be01b8032804300440b680131d0a042c0104023802205b40098e850216000c0ab802199420fcc27185cd091e143c011801f01c60dbc5af860116fa3aca009c00700320044010807d00262f241dd807900a1004e001802100221a7c0918cbf00d2008c0098156804732842718367070210da009c01103ce000c0108123053e1a7c01980131cea34fc055819903262c4a010c0110066004c00dc1e714b5004e1618011810605a4069400380320fe4009809d004600cc00d85e70022000c73a84cd0c163a6c27f85091922022c15485d300fa2e2c7b5804301a202d406f8333009200bc04b8021167d012669f87b517bd008e0b4807a8037000c0a880130036000c154805102d205b402180df016a182c5c580190066004473a84cd06f6008c3e987b5014e2f7a011c03300a20ac40558021005d006e2848002802317e4001c01300060a7c1fc8d6b013a004414183fd0066030c16183790045004600983f9013a004403d8bc88023006c02480130006007c1fc829f019211c402e801116fa166c13340498026000c648801f1de20a7c1fc8d6b1f4e02740288e5d07fa05a408a84750736309c05140438086073c05e40138a1e004c028800700ae020c1dd8bc9055201f403c401382d202b403f816d02d60fe4305850f0a0e007c6b5805d07fa004c05080dd1096251c2d580b316ba) (q (ReplayFast.packedGroup 3 0x16000814b000203e40f384c30c72044c14f8007000a03647a040078066025452d4005800205d417f84c3096a03e431c8185106601842f382e30a6a044c00381e7030e00146ac865706ee00fc02f4005830e014c63f805f054e20ba000c0090a1a00440058005000202242f3800d0656013c192400d804e0ea2002c00900160044286850f000a079c00f8e851986282c5188a7507523ab403b8eb504b605c40788107096a091c22c811b001a36dc1bd8031053610540e2400d8012002c0088a3114ea3ad40f3802e801700340098015011200f400a8089001229d4009801f066a0044249889b066e36dc0f38a0b000a) (ReplayFast.packedGroup 0 0x18019000235cc0028089000203e401d81e7000a022401982c314b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20914 : (runProg 6 (evenMask 217) (s20914,get4 s20914 0) p20914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h77 h78 h91 h96 h106 h111 h112 h115 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s20914 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4925,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u115 Z947 115),Z6869,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1924,(R (R Z7682 u46 46) u111 111),Z1924,Z1924⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u65 Z214 65),(R (R Z5239 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,Z7038,Z1129,Z1129⟩,(R u57 (R u42 Z2089 42) 57),Z3531⟩,⟨⟨(R u65 Z427 65),(R (R Z5582 u120 120) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,(R Z7170 u111 111),Z1331,Z1331⟩,(R u112 Z2493 112),Z3835⟩,⟨⟨(R (R Z675 u13 13) u46 46),Z6716,(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u65 Z1694 65),Z7447,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2754 53),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z6906,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,Z7742,Z1965,Z1965⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z279 u78 78),(R (R Z5343 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1172,Z7080,Z1172,Z1172⟩,Z2189,Z3595⟩,⟨⟨Z517,(R (R (R Z5623 u32 32) u96 96) u126 126),Z517,Z517⟩,⟨(R u124 Z1435 124),(R Z7224 u111 111),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2585,Z3882⟩,⟨⟨(R u77 Z733 77),Z6742,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1765,(R Z7476 u111 111),Z1765,Z1765⟩,(R u53 Z2810 53),(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5043 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z6948,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1986,(R Z7772 u46 46),Z1986,Z1986⟩,Z3382⟩,⟨⟨Z330,(R (R (R Z5418 u32 32) u91 91) u96 96),Z330,Z330⟩,⟨(R Z1231 u120 120),(R Z7114 u46 46),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u112 Z2273 112),Z3692⟩,⟨⟨(R u4 Z560 4),(R Z5728 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R Z7262 u111 111),Z1500,Z1500⟩,(R (R u115 (R Z2663 u113 113) 115) u123 123),(R Z4118 u127 127)⟩,⟨⟨(R u112 Z793 112),(R Z6789 u46 46),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u4 Z1827 4),Z7526,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2921 57),(R (R Z4824 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,Z6996,Z1113,Z1113⟩,⟨Z2030,Z7810,Z2030,Z2030⟩,Z3467⟩,⟨⟨(R u68 Z367 68),(R Z5473 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1296,Z7139,Z1296,Z1296⟩,(R Z2342 u111 111),Z3741⟩,⟨⟨(R u77 Z637 77),Z6316,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1564,Z7413,Z1564,Z1564⟩,(R u53 Z2726 53),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z885,Z6839,Z885,Z885⟩,⟨(R u68 Z1863 68),(R Z7601 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2955 57),(R (R Z4855 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4948 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R (R Z6878 u46 46) u111 111),Z970,Z970⟩,⟨(R Z1948 u46 46),(R Z7693 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z236,(R Z5256 u126 126),Z236,Z236⟩,⟨Z1146,Z7048,Z1146,Z1146⟩,(R u121 Z2121 121),Z3548⟩,⟨⟨Z440,(R (R Z5590 u32 32) u96 96),Z440,Z440⟩,⟨Z1337,Z7192,Z1337,Z1337⟩,(R u128 (R u112 Z2497 112) 128),Z3861⟩,⟨⟨Z710,Z6721,Z710,Z710⟩,⟨(R Z1706 u113 113),Z7451,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2758 53),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4993,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z6912,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,Z7749,Z1969,Z1969⟩,Z3331⟩,⟨⟨Z302,(R (R (R Z5350 u32 32) u96 96) u126 126),Z302,Z302⟩,⟨Z1178,Z7089,Z1178,Z1178⟩,Z2207,Z3620⟩,⟨⟨Z532,(R (R (R Z5630 u32 32) u96 96) u126 126),Z532,Z532⟩,⟨Z1469,Z7238,Z1469,Z1469⟩,Z2601,Z3886⟩,⟨⟨Z739,Z6751,Z739,Z739⟩,⟨(R Z1790 u51 51),(R Z7484 u46 46),(R Z1790 u51 51),(R Z1790 u51 51)⟩,(R u117 (R u115 Z2845 115) 117),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5060 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),Z6957,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,(R Z7784 u111 111),Z2004,Z2004⟩,Z3412⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,Z7122,Z1235,Z1235⟩,(R u124 Z2278 124),Z3713⟩,⟨⟨(R u4 Z566 4),(R (R Z5812 u120 120) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,(R Z7280 u111 111),Z1509,Z1509⟩,Z2679,Z4167⟩,⟨⟨(R u1 Z817 1),Z6801,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1834 4),Z7567,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2928 57),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5168 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1117,Z7002,Z1117,Z1117⟩,⟨Z2046,(R Z7823 u46 46),Z2046,Z2046⟩,Z3472⟩,⟨⟨(R u68 Z377 68),(R (R Z5509 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,Z7143,Z1305,Z1305⟩,Z2413,Z3775⟩,⟨⟨(R u77 Z641 77),Z6456,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1568,Z7425,Z1568,Z1568⟩,(R u53 Z2735 53),(R (R (R Z4454 u32 32) u96 96) u120 120)⟩,⟨⟨Z895,(R Z6844 u46 46),Z895,Z895⟩,⟨(R u53 Z1874 53),Z7644,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2981 121),(R (R Z4872 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4957 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z6892,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,(R (R Z7727 u46 46) u111 111),Z1954,Z1954⟩,(R Z3180 u64 64)⟩,⟨⟨Z249,(R (R Z5308 u120 120) u126 126),Z249,Z249⟩,⟨Z1158,Z7070,Z1158,Z1158⟩,(R u121 Z2128 121),Z3570⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5597 u32 32) u96 96) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1346,Z7197,Z1346,Z1346⟩,(R u112 (R Z2502 u111 111) 112),Z3874⟩,⟨⟨Z714,(R Z6727 u46 46),Z714,Z714⟩,⟨Z1739,Z7456,Z1739,Z1739⟩,(R u53 Z2762 53),(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5010 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z6935,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,(R Z7755 u46 46),Z1973,Z1973⟩,Z3352⟩,⟨⟨Z315,Z5364,Z315,Z315⟩,⟨Z1182,Z7096,Z1182,Z1182⟩,Z2230,Z3641⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5642 u32 32) u96 96) u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1473 u13 13),Z7248,(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R Z2610 u113 113),(R (R Z4069 u32 32) u96 96)⟩,⟨⟨Z748,Z6759,Z748,Z748⟩,⟨Z1802,Z7502,Z1802,Z1802⟩,(R Z2880 u64 64),(R (R (R Z4809 u78 78) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,Z6976,Z1098,Z1098⟩,⟨Z2013,(R Z7794 u111 111),Z2013,Z2013⟩,Z3420⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1256,Z7128,Z1256,Z1256⟩,(R Z2316 u46 46),Z3729⟩,⟨⟨(R u68 Z581 68),Z5914,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1519,(R Z7290 u111 111),Z1519,Z1519⟩,(R u124 (R u115 Z2700 115) 124),(R Z4309 u127 127)⟩,⟨⟨(R u65 Z845 65),Z6819,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z7578,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2940 121),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5210 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1121,Z7009,Z1121,Z1121⟩,⟨(R u112 Z2058 112),(R Z7834 u111 111),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3491⟩,⟨⟨Z387,(R (R Z5515 u32 32) u96 96),Z387,Z387⟩,⟨Z1317,(R Z7155 u111 111),Z1317,Z1317⟩,Z2417,Z3799⟩,⟨⟨(R (R u77 Z647 77) u78 78),Z6537,(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1572,Z7434,Z1572,Z1572⟩,(R u117 Z2740 117),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨Z911,Z6850,Z911,Z911⟩,⟨(R u117 Z1903 117),(R Z7648 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u128 (R u124 Z3089 124) 128),(R (R Z4892 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4980 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z6898 u111 111),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,Z7736,Z1961,Z1961⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z270,(R (R Z5327 u32 32) u96 96),Z270,Z270⟩,⟨Z1163,Z7076,Z1163,Z1163⟩,(R (R u42 Z2157 42) u46 46),Z3589⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5606 u32 32) u96 96) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1358,Z7216,Z1358,Z1358⟩,Z2560,Z3878⟩,⟨⟨Z724,Z6737,Z724,Z724⟩,⟨Z1761,Z7468,Z1761,Z1761⟩,(R u117 Z2789 117),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5028 u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),Z6940,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z7761,Z1977,Z1977⟩,Z3359⟩,⟨⟨Z323,(R Z5393 u120 120),Z323,Z323⟩,⟨Z1209,Z7107,Z1209,Z1209⟩,(R (R Z2241 u111 111) u123 123),Z3675⟩,⟨⟨(R u4 Z551 4),(R Z5676 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u77 Z1485 77),(R Z7253 u46 46),(R u77 Z1485 77),(R u77 Z1485 77)⟩,(R u115 Z2649 115),Z4080⟩,⟨⟨(R Z780 u48 48),Z6782,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1813,Z7516,Z1813,Z1813⟩,(R u57 Z2916 57),(R Z4814 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5116 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1104,Z6985,Z1104,Z1104⟩,⟨(R Z2025 u111 111),(R Z7804 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3427⟩,⟨⟨(R u4 Z353 4),(R Z5455 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R Z7133 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2321 u13 13),Z3735⟩,⟨⟨(R u68 Z589 68),Z6129,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z7405,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,(R u53 Z2721 53),(R (R Z4355 u91 91) u120 120)⟩,⟨⟨(R Z859 u113 113),Z6829,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u68 Z1857 68),Z7588,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2951 57),(R (R Z4845 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5221 u91 91) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,(R Z7018 u46 46),Z1125,Z1125⟩,⟨(R u112 Z2071 112),(R (R Z7843 u46 46) u111 111),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3500⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z5541 u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1326,(R Z7163 u46 46),Z1326,Z1326⟩,Z2421,Z3827⟩,⟨⟨Z663,(R Z6553 u46 46),Z663,Z663⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z7440 u46 46),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,(R u117 Z2749 117),(R Z4499 u120 120)⟩,⟨⟨Z917,Z6854,Z917,Z917⟩,⟨(R u117 Z1911 117),(R Z7656 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u128 (R u124 Z3095 124) 128),(R (R Z4908 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4929,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u115 Z950 115),(R Z6870 u46 46),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1928,(R Z7685 u111 111),Z1928,Z1928⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1134,Z7042,Z1134,Z1134⟩,(R u57 (R u42 Z2091 42) 57),Z3534⟩,⟨⟨(R u65 Z428 65),(R (R Z5583 u120 120) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,Z7189,Z1334,Z1334⟩,(R u128 (R u112 Z2494 112) 128),Z3837⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z6717,(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u65 Z1698 65),Z7448,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2755 53),(R Z4679 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4989 u32 32) u96 96) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z6907,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,Z7743,Z1966,Z1966⟩,Z3237⟩,⟨⟨(R Z280 u78 78),(R (R Z5344 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1174,Z7084,Z1174,Z1174⟩,Z2194,Z3596⟩,⟨⟨Z518,(R (R (R Z5624 u32 32) u96 96) u127 127),Z518,Z518⟩,⟨(R u124 Z1436 124),Z7228,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2598,Z3883⟩,⟨⟨(R u77 Z734 77),(R Z6744 u46 46),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1787,(R Z7479 u46 46),Z1787,Z1787⟩,(R u53 Z2820 53),(R (R Z4795 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5046 u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z6950,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1995,(R Z7773 u111 111),Z1995,Z1995⟩,Z3384⟩,⟨⟨Z333,(R Z5423 u91 91),Z333,Z333⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z7115 u111 111),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u124 (R u112 Z2274 112) 124),Z3696⟩,⟨⟨(R u4 Z561 4),(R Z5731 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1506,(R Z7269 u111 111),Z1506,Z1506⟩,(R (R u115 (R Z2665 u113 113) 115) u123 123),(R Z4120 u127 127)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z6790 u111 111),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1828 4),(R Z7527 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2922 57),(R (R Z4825 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R Z6997 u46 46),Z1114,Z1114⟩,⟨Z2031,(R (R Z7812 u46 46) u111 111),Z2031,Z2031⟩,Z3469⟩,⟨⟨(R u68 Z371 68),(R Z5475 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,Z7140,Z1299,Z1299⟩,(R u112 Z2376 112),Z3750⟩,⟨⟨(R u77 Z638 77),Z6361,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1565,Z7414,Z1565,Z1565⟩,(R u53 Z2728 53),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z887,Z6840,Z887,Z887⟩,⟨(R u68 Z1864 68),Z7633,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 (R u42 Z2956 42) 57),(R (R Z4857 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4950 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z6879 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1949 u46 46),(R Z7694 u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z237,(R Z5283 u126 126),Z237,Z237⟩,⟨Z1151,(R Z7049 u46 46),Z1151,Z1151⟩,(R u121 Z2123 121),Z3550⟩,⟨⟨(R u42 Z453 42),(R (R Z5592 u32 32) u96 96),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1338,Z7193,Z1338,Z1338⟩,(R u112 Z2498 112),Z3866⟩,⟨⟨Z711,Z6722,Z711,Z711⟩,⟨Z1712,Z7453,Z1712,Z1712⟩,(R u53 Z2759 53),(R Z4739 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4998 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z6913 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1970,(R Z7750 u46 46),Z1970,Z1970⟩,Z3337⟩,⟨⟨Z303,(R (R (R Z5351 u32 32) u96 96) u127 127),Z303,Z303⟩,⟨Z1179,(R Z7091 u46 46),Z1179,Z1179⟩,Z2217,Z3632⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5631 u32 32) u96 96) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1470 u13 13),Z7242,(R Z1470 u13 13),(R Z1470 u13 13)⟩,Z2602,(R Z3959 u120 120)⟩,⟨⟨(R u77 Z742 77),Z6752,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1796,(R Z7486 u111 111),Z1796,Z1796⟩,(R u117 Z2848 117),(R (R Z4801 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z5075 u32 32) u96 96),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1076,Z6961,Z1076,Z1076⟩,⟨Z2007,(R Z7787 u46 46),Z2007,Z2007⟩,Z3413⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),Z7123,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u124 (R u112 Z2285 112) 124),Z3725⟩,⟨⟨(R u68 Z574 68),(R (R Z5813 u120 120) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1510,(R Z7283 u46 46),Z1510,Z1510⟩,(R (R Z2690 u51 51) u60 60),(R Z4175 u120 120)⟩,⟨⟨(R u1 Z819 1),Z6808,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1836 4),Z7568,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2929 57),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5192 u126 126) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,Z7003,Z1118,Z1118⟩,⟨(R Z2052 u48 48),(R Z7824 u111 111),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3475⟩,⟨⟨(R u68 Z378 68),(R (R Z5510 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1306,Z7147,Z1306,Z1306⟩,Z2414,Z3776⟩,⟨⟨(R u77 Z644 77),(R Z6481 u111 111),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1569,Z7428,Z1569,Z1569⟩,(R u53 Z2736 53),(R (R (R Z4455 u32 32) u96 96) u120 120)⟩,⟨⟨Z897,(R Z6845 u111 111),Z897,Z897⟩,⟨(R u53 Z1879 53),Z7645,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z3011 57),(R (R Z4874 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4958 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z6894,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1955,(R Z7730 u111 111),Z1955,Z1955⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z250,(R (R Z5312 u126 126) u127 127),Z250,Z250⟩,⟨Z1160,Z7071,Z1160,Z1160⟩,(R Z2131 u106 106),Z3583⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5599 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1347,(R Z7198 u46 46),Z1347,Z1347⟩,(R u57 (R u53 Z2512 53) 57),Z3875⟩,⟨⟨Z715,(R Z6728 u111 111),Z715,Z715⟩,⟨Z1744,(R Z7457 u46 46),Z1744,Z1744⟩,(R u53 Z2763 53),(R (R Z4747 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5011 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z6936,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,(R Z7756 u111 111),Z1974,Z1974⟩,Z3353⟩,⟨⟨Z316,Z5365,Z316,Z316⟩,⟨Z1186,Z7097,Z1186,Z1186⟩,(R (R Z2236 u111 111) u123 123),Z3642⟩,⟨⟨(R Z545 u91 91),(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u77 Z1476 77),Z7250,(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R Z2611 u113 113),(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R Z756 u111 111),(R Z6760 u46 46),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u115 Z1803 115),(R Z7508 u46 46),(R u115 Z1803 115),(R u115 Z1803 115)⟩,(R Z2881 u64 64),(R (R (R Z4811 u78 78) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5101 u91 91) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1100,(R Z6978 u46 46),Z1100,Z1100⟩,⟨Z2016,Z7797,Z2016,Z2016⟩,Z3422⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z7129,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2318 u13 13) u46 46),Z3730⟩,⟨⟨(R u68 Z583 68),Z5989,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1520,Z7400,Z1520,Z1520⟩,(R u124 (R u115 Z2701 115) 124),(R Z4311 u127 127)⟩,⟨⟨(R u65 Z849 65),Z6820,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),Z7582,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2944 121),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5213 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1122,Z7010,Z1122,Z1122⟩,⟨(R u112 Z2061 112),Z7835,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3493⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1319,Z7158,Z1319,Z1319⟩,Z2418,Z3806⟩,⟨⟨(R (R u77 Z648 77) u78 78),Z6541,(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1573,Z7435,Z1573,Z1573⟩,(R u117 Z2741 117),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨⟨Z913,Z6851,Z913,Z913⟩,⟨(R u117 Z1905 117),(R Z7649 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u128 (R u124 Z3090 124) 128),(R (R (R Z4899 u78 78) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4982 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z6902,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1962,(R Z7737 u46 46),Z1962,Z1962⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z275 u78 78),(R Z5336 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1164,Z7077,Z1164,Z1164⟩,(R (R u42 Z2159 42) u46 46),Z3591⟩,⟨⟨Z512,(R (R (R Z5607 u32 32) u96 96) u127 127),Z512,Z512⟩,⟨Z1394,Z7217,Z1394,Z1394⟩,Z2576,Z3879⟩,⟨⟨Z725,Z6738,Z725,Z725⟩,⟨(R Z1762 u106 106),Z7469,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2805 u120 120) u126 126),(R (R Z4767 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5032 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),Z6941,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1982,(R (R Z7763 u46 46) u111 111),Z1982,Z1982⟩,Z3373⟩,⟨⟨Z327,(R Z5407 u127 127),Z327,Z327⟩,⟨Z1211,Z7108,Z1211,Z1211⟩,Z2242,Z3684⟩,⟨⟨(R u4 Z554 4),(R Z5721 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u77 Z1487 77),(R Z7254 u111 111),(R u77 Z1487 77),(R u77 Z1487 77)⟩,(R u115 Z2658 115),Z4088⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6783,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1818,(R Z7518 u46 46),Z1818,Z1818⟩,(R u57 Z2917 57),(R Z4815 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5118 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R Z6989 u111 111),Z1105,Z1105⟩,⟨(R Z2027 u111 111),(R Z7805 u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3428⟩,⟨⟨(R u68 Z361 68),(R Z5456 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z7134 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u77 Z2328 77),Z3737⟩,⟨⟨(R u68 Z590 68),Z6193,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z7406,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,(R u53 Z2722 53),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z864,Z6834,Z864,Z864⟩,⟨(R u68 Z1859 68),Z7591,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 (R u42 Z2952 42) 57),(R (R Z4847 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5222 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,(R Z7023 u46 46),Z1126,Z1126⟩,⟨(R Z2079 u120 120),(R Z7844 u46 46),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3501⟩,⟨⟨(R u65 Z421 65),(R Z5558 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R Z7164 u111 111),Z1328,Z1328⟩,(R Z2424 u48 48),Z3829⟩,⟨⟨Z664,(R Z6557 u111 111),Z664,Z664⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z7441 u111 111),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u117 Z2751 117),Z4520⟩,⟨⟨Z938,Z6863,Z938,Z938⟩,⟨(R u117 Z1913 117),(R Z7657 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u128 (R u124 Z3096 124) 128),Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4937 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u115 Z956 115),(R Z6871 u111 111),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1937,Z7688,Z1937,Z1937⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1135,Z7043,Z1135,Z1135⟩,(R u57 (R u42 Z2093 42) 57),Z3540⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5586 u126 126) u127 127),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1335,Z7190,Z1335,Z1335⟩,(R u112 Z2495 112),Z3841⟩,⟨⟨(R (R Z677 u13 13) u46 46),Z6719,(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u65 Z1700 65),(R Z7449 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2756 53),(R (R Z4719 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z6908,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1967,(R Z7744 u46 46),Z1967,Z1967⟩,Z3317⟩,⟨⟨Z290,(R (R Z5346 u32 32) u96 96),Z290,Z290⟩,⟨Z1176,Z7086,Z1176,Z1176⟩,Z2196,Z3601⟩,⟨⟨Z523,(R (R Z5626 u32 32) u96 96),Z523,Z523⟩,⟨(R (R Z1441 u91 91) u96 96),Z7229,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2599,Z3884⟩,⟨⟨Z736,(R Z6745 u111 111),Z736,Z736⟩,⟨(R Z1788 u51 51),(R Z7480 u111 111),(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R u53 Z2821 53),(R (R Z4797 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5052 u120 120) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z6952,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1998,Z7776,Z1998,Z1998⟩,Z3385⟩,⟨⟨Z334,(R (R Z5430 u91 91) u127 127),Z334,Z334⟩,⟨(R (R Z1233 u96 96) u120 120),Z7118,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R u112 Z2275 112),Z3707⟩,⟨⟨(R u4 Z563 4),(R Z5792 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,(R Z7274 u46 46),Z1507,Z1507⟩,Z2666,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z811,Z6791,Z811,Z811⟩,⟨(R u4 Z1831 4),(R Z7558 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2926 57),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5147 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,(R Z6998 u111 111),Z1115,Z1115⟩,⟨Z2033,(R Z7813 u46 46),Z2033,Z2033⟩,Z3470⟩,⟨⟨(R u68 Z372 68),(R (R Z5479 u91 91) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,(R Z7141 u46 46),Z1300,Z1300⟩,(R (R (R Z2399 u78 78) u106 106) u126 126),Z3756⟩,⟨⟨(R u77 Z639 77),Z6409,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1566,(R Z7419 u46 46),Z1566,Z1566⟩,(R u53 Z2729 53),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z888,Z6842,Z888,Z888⟩,⟨Z1865,Z7641,Z1865,Z1865⟩,(R u124 (R u121 Z2974 121) 124),(R (R Z4858 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z6884,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1950 u46 46),Z7699,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z243,(R Z5290 u126 126),Z243,Z243⟩,⟨Z1152,(R Z7050 u111 111),Z1152,Z1152⟩,(R u121 Z2125 121),Z3555⟩,⟨⟨(R u42 Z459 42),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1339,Z7195,Z1339,Z1339⟩,(R u128 (R u112 Z2499 112) 128),Z3868⟩,⟨⟨Z712,Z6725,Z712,Z712⟩,⟨(R u42 Z1729 42),Z7454,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2760 53),(R Z4740 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5000 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z6914 u111 111),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,(R Z7751 u111 111),Z1971,Z1971⟩,Z3341⟩,⟨⟨Z304,Z5355,Z304,Z304⟩,⟨Z1180,Z7093,Z1180,Z1180⟩,Z2219,Z3635⟩,⟨⟨Z541,(R (R (R Z5639 u32 32) u96 96) u120 120),Z541,Z541⟩,⟨(R Z1471 u13 13),(R Z7244 u46 46),(R Z1471 u13 13),(R Z1471 u13 13)⟩,(R Z2607 u113 113),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R u77 Z743 77),Z6754,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u115 Z1797 115),Z7490,(R u115 Z1797 115),(R u115 Z1797 115)⟩,Z2865,(R (R Z4802 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5079,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1082,(R Z6967 u46 46),Z1082,Z1082⟩,⟨Z2009,(R Z7788 u111 111),Z2009,Z2009⟩,Z3415⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R Z7124 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u124 (R u112 Z2287 112) 124),Z3726⟩,⟨⟨(R u68 Z577 68),(R (R Z5816 u126 126) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1517,(R Z7284 u111 111),Z1517,Z1517⟩,(R u124 (R u115 Z2694 115) 124),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),Z6813,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R Z7574 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2933 121),(R (R (R Z4832 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5193 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,(R Z7005 u46 46),Z1119,Z1119⟩,⟨(R Z2055 u48 48),(R (R Z7827 u46 46) u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3488⟩,⟨⟨(R u68 Z379 68),(R (R Z5512 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1313,(R Z7149 u111 111),Z1313,Z1313⟩,Z2415,Z3778⟩,⟨⟨(R u77 Z645 77),Z6493,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1570,(R Z7430 u46 46),Z1570,Z1570⟩,(R u117 Z2737 117),(R (R (R Z4456 u32 32) u96 96) u120 120)⟩,⟨⟨Z899,Z6846,Z899,Z899⟩,⟨(R u53 Z1885 53),Z7646,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3012 57),(R (R Z4875 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4966 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z6896,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,Z7733,Z1957,Z1957⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z251,(R (R (R Z5314 u32 32) u91 91) u96 96),Z251,Z251⟩,⟨Z1161,Z7072,Z1161,Z1161⟩,(R u42 Z2145 42),Z3585⟩,⟨⟨(R Z490 u106 106),(R (R Z5600 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1349,(R Z7199 u111 111),Z1349,Z1349⟩,(R u57 (R u53 Z2524 53) 57),Z3876⟩,⟨⟨Z722,Z6734,Z722,Z722⟩,⟨Z1750,(R Z7458 u111 111),Z1750,Z1750⟩,(R u117 Z2785 117),(R (R Z4749 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5025 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z6937,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,(R Z7759 u46 46),Z1975,Z1975⟩,Z3355⟩,⟨⟨Z317,Z5384,Z317,Z317⟩,⟨(R Z1203 u32 32),Z7102,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2238 u111 111) u123 123),Z3647⟩,⟨⟨Z546,(R (R (R (R Z5649 u32 32) u96 96) u120 120) u127 127),Z546,Z546⟩,⟨(R u77 Z1479 77),Z7251,(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R u115 Z2645 115),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z758,(R Z6761 u111 111),Z758,Z758⟩,⟨(R u115 Z1805 115),(R Z7509 u111 111),(R u115 Z1805 115),(R u115 Z1805 115)⟩,(R Z2883 u64 64),(R (R (R Z4812 u78 78) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5102 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,(R Z6979 u111 111),Z1101,Z1101⟩,⟨Z2022,(R Z7800 u111 111),Z2022,Z2022⟩,Z3424⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z7131,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2319 u13 13) u46 46),Z3732⟩,⟨⟨(R u68 Z586 68),(R Z6013 u46 46),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1521 u32 32),Z7401,(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u124 Z2706 124),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R u65 Z851 65),Z6823,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z7584 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R u121 (R Z2945 u113 113) 121) u123 123),(R Z4838 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5214 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1123,(R Z7013 u111 111),Z1123,Z1123⟩,⟨(R u112 Z2065 112),(R (R Z7837 u46 46) u111 111),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3495⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1320,(R Z7159 u46 46),Z1320,Z1320⟩,Z2419,Z3809⟩,⟨⟨(R (R u77 Z649 77) u78 78),Z6545,(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1593,Z7438,Z1593,Z1593⟩,(R u117 Z2744 117),(R (R (R Z4467 u32 32) u96 96) u127 127)⟩,⟨⟨Z914,(R Z6852 u46 46),Z914,Z914⟩,⟨(R u117 Z1907 117),Z7650,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u128 (R u124 Z3091 124) 128),(R (R (R Z4900 u78 78) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4983 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z6904,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,(R Z7738 u111 111),Z1963,Z1963⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z5340 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1166,(R Z7078 u46 46),Z1166,Z1166⟩,(R (R u42 Z2161 42) u46 46),Z3593⟩,⟨⟨Z514,(R (R Z5617 u32 32) u96 96),Z514,Z514⟩,⟨(R (R Z1419 u32 32) u60 60),Z7221,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,Z2581,Z3880⟩,⟨⟨(R Z728 u13 13),Z6739,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨(R Z1763 u106 106),(R Z7470 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2808 53),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5034 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z6942 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,(R Z7764 u46 46),Z1984,Z1984⟩,Z3375⟩,⟨⟨Z328,(R (R Z5413 u120 120) u126 126),Z328,Z328⟩,⟨(R Z1229 u96 96),Z7109,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u42 Z2246 42),Z3689⟩,⟨⟨(R u4 Z555 4),(R Z5723 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u77 Z1490 77),Z7259,(R u77 Z1490 77),(R u77 Z1490 77)⟩,(R (R u115 (R Z2660 u113 113) 115) u123 123),(R Z4107 u120 120)⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z6784,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u4 Z1822 4),Z7522,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2918 57),(R Z4820 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5119 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,Z6990,Z1108,Z1108⟩,⟨(R Z2028 u111 111),Z7806,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3430⟩,⟨⟨(R u68 Z365 68),(R (R Z5460 u91 91) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1282 u91 91),Z7135,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u77 Z2330 77),Z3738⟩,⟨⟨(R u68 Z592 68),(R Z6224 u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z7407 u46 46),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,(R u53 Z2724 53),(R Z4407 u120 120)⟩,⟨⟨Z873,(R Z6835 u46 46),Z873,Z873⟩,⟨(R u68 Z1860 68),(R Z7594 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2953 57),(R (R Z4848 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z5236 u32 32) u96 96),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1127,(R Z7028 u111 111),Z1127,Z1127⟩,⟨Z2083,(R Z7846 u111 111),Z2083,Z2083⟩,Z3503⟩,⟨⟨(R u65 Z422 65),(R Z5573 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,(R (R Z7167 u46 46) u111 111),Z1329,Z1329⟩,(R u112 Z2491 112),Z3830⟩,⟨⟨Z666,Z6561,Z666,Z666⟩,⟨(R u1 Z1663 1),Z7444,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 (R Z2752 u113 113) 117),(R Z4552 u127 127)⟩,⟨⟨(R Z940 u51 51),Z6864,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u117 Z1914 117),(R Z7663 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u128 (R u124 Z3097 124) 128),(R Z4922 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4939 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R Z6874 u46 46),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1945 u46 46),Z7691,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z228,(R (R (R Z5246 u32 32) u96 96) u127 127),Z228,Z228⟩,⟨Z1137,Z7044,Z1137,Z1137⟩,(R u57 Z2095 57),Z3547⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5589 u32 32) u96 96),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1336,Z7191,Z1336,Z1336⟩,(R u128 (R u112 Z2496 112) 128),Z3854⟩,⟨⟨Z705,Z6720,Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z7450 u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2757 53),(R (R Z4736 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4991,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z6910,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,(R Z7745 u111 111),Z1968,Z1968⟩,Z3319⟩,⟨⟨Z301,(R (R (R Z5348 u32 32) u96 96) u120 120),Z301,Z301⟩,⟨Z1177,Z7087,Z1177,Z1177⟩,Z2198,Z3613⟩,⟨⟨Z526,(R (R (R Z5628 u32 32) u96 96) u120 120),Z526,Z526⟩,⟨Z1447,(R Z7235 u111 111),Z1447,Z1447⟩,Z2600,Z3885⟩,⟨⟨Z737,Z6746,Z737,Z737⟩,⟨(R Z1789 u51 51),(R (R Z7483 u46 46) u111 111),(R Z1789 u51 51),(R Z1789 u51 51)⟩,(R u117 (R u115 Z2844 115) 117),(R (R Z4798 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5053 u120 120) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z6954,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2001,(R Z7779 u111 111),Z2001,Z2001⟩,Z3386⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z7119,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R u124 Z2276 124),Z3710⟩,⟨⟨(R u4 Z564 4),(R Z5795 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1508,(R Z7275 u111 111),Z1508,Z1508⟩,Z2678,Z4143⟩,⟨⟨(R u1 Z814 1),Z6796,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R Z7564 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2927 57),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5164 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,Z6999,Z1116,Z1116⟩,⟨Z2034,(R Z7819 u46 46),Z2034,Z2034⟩,Z3471⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,(R Z7142 u111 111),Z1302,Z1302⟩,Z2412,Z3763⟩,⟨⟨(R u77 Z640 77),Z6453,(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1567,Z7424,Z1567,Z1567⟩,(R u53 Z2732 53),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨Z891,Z6843,Z891,Z891⟩,⟨Z1871,Z7643,Z1871,Z1871⟩,(R u124 (R u121 Z2976 121) 124),(R Z4870 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4954 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z6886,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1951,(R Z7701 u46 46),Z1951,Z1951⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z248,(R Z5301 u126 126),Z248,Z248⟩,⟨Z1157,Z7068,Z1157,Z1157⟩,(R u121 Z2126 121),Z3566⟩,⟨⟨Z461,(R (R (R Z5596 u32 32) u96 96) u126 126),Z461,Z461⟩,⟨Z1340,Z7196,Z1340,Z1340⟩,(R u128 (R u112 Z2500 112) 128),Z3873⟩,⟨⟨Z713,Z6726,Z713,Z713⟩,⟨Z1735,Z7455,Z1735,Z1735⟩,(R u53 Z2761 53),(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5008 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z6934,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,Z7754,Z1972,Z1972⟩,Z3351⟩,⟨⟨Z306,(R Z5362 u127 127),Z306,Z306⟩,⟨Z1181,Z7095,Z1181,Z1181⟩,Z2224,Z3639⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5641 u32 32) u96 96) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1472 u13 13),(R Z7245 u111 111),(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R Z2608 u113 113),(R (R Z4035 u78 78) u120 120)⟩,⟨⟨(R u77 Z745 77),Z6755,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u115 Z1799 115),Z7501,(R u115 Z1799 115),(R u115 Z1799 115)⟩,Z2878,(R (R Z4804 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5087 u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,Z6972,Z1088,Z1088⟩,⟨Z2010,(R (R Z7791 u46 46) u111 111),Z2010,Z2010⟩,Z3418⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),Z7126,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2295,Z3727⟩,⟨⟨(R u68 Z580 68),(R (R Z5834 u120 120) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,(R (R Z7287 u46 46) u111 111),Z1518,Z1518⟩,(R u115 Z2696 115),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z6814 u46 46),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),Z7576,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2934 121),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1120,(R Z7006 u111 111),Z1120,Z1120⟩,⟨(R Z2056 u48 48),(R Z7833 u46 46),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3489⟩,⟨⟨Z384,(R (R Z5513 u32 32) u96 96),Z384,Z384⟩,⟨Z1316,(R Z7154 u46 46),Z1316,Z1316⟩,Z2416,Z3780⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z6533,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1571,(R Z7431 u111 111),Z1571,Z1571⟩,(R u117 Z2739 117),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨Z908,Z6848,Z908,Z908⟩,⟨(R u117 Z1900 117),Z7647,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3015 57),(R (R Z4881 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4979 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R Z6897 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,Z7735,Z1959,Z1959⟩,(R Z3183 u46 46)⟩,⟨⟨Z264,(R Z5318 u91 91),Z264,Z264⟩,⟨Z1162,Z7073,Z1162,Z1162⟩,(R u42 Z2151 42),Z3586⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z5604 u32 32) u96 96) u120 120),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1353,(R Z7212 u111 111),Z1353,Z1353⟩,(R u57 (R u53 Z2525 53) 57),Z3877⟩,⟨⟨Z723,Z6736,Z723,Z723⟩,⟨(R Z1760 u106 106),Z7459,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2786 117),(R (R Z4750 u78 78) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5027 u126 126),Z88,Z88⟩,⟨(R u53 Z1038 53),Z6939,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1976,(R Z7760 u111 111),Z1976,Z1976⟩,Z3357⟩,⟨⟨Z322,(R Z5386 u120 120),Z322,Z322⟩,⟨(R Z1208 u32 32),(R Z7103 u46 46),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2240 u111 111) u123 123),Z3651⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z5652 u32 32) u96 96) u126 126) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u77 Z1481 77),Z7252,(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u115 Z2646 115),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R Z779 u32 32),Z6781,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u115 Z1808 115),Z7513,(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u57 Z2914 57),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5114 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,Z6982,Z1103,Z1103⟩,⟨(R Z2024 u111 111),Z7803,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3425⟩,⟨⟨(R u4 Z352 4),(R Z5445 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),Z7132,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2320 u13 13) u46 46),Z3733⟩,⟨⟨(R u68 Z587 68),Z6061,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1531,Z7402,Z1531,Z1531⟩,(R u124 Z2707 124),(R Z4335 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z6825 u46 46),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),Z7586,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2946,(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z5220 u91 91) u126 126),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1124,Z7017,Z1124,Z1124⟩,⟨(R u112 Z2067 112),(R Z7840 u111 111),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3498⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,(R Z7160 u111 111),Z1325,Z1325⟩,Z2420,Z3823⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z6549,(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z7439,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,(R u117 Z2745 117),(R (R (R Z4468 u32 32) u96 96) u127 127)⟩,⟨⟨Z916,(R Z6853 u111 111),Z916,Z916⟩,⟨(R u117 Z1909 117),Z7655,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u124 Z3093 124),(R (R (R Z4903 u78 78) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4985 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z6905,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1964,Z7739,Z1964,Z1964⟩,(R Z3234 u64 64)⟩,⟨⟨Z277,(R (R Z5341 u32 32) u96 96),Z277,Z277⟩,⟨Z1167,(R Z7079 u111 111),Z1167,Z1167⟩,(R (R u42 Z2162 42) u46 46),Z3594⟩,⟨⟨Z515,(R (R (R Z5621 u32 32) u96 96) u120 120),Z515,Z515⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z7223 u46 46),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,Z2582,Z3881⟩,⟨⟨(R u77 Z732 77),Z6740,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R Z1764 u106 106),Z7474,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2809 53),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5035 u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R Z6943 u111 111),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1985,(R Z7766 u111 111),Z1985,Z1985⟩,Z3378⟩,⟨⟨Z329,(R (R Z5417 u126 126) u127 127),Z329,Z329⟩,⟨(R (R Z1230 u96 96) u120 120),Z7113,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R (R Z2267 u48 48) u60 60),Z3691⟩,⟨⟨(R u4 Z557 4),(R Z5724 u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R Z7261 u46 46),Z1495,Z1495⟩,(R (R u115 (R Z2661 u113 113) 115) u123 123),(R Z4116 u126 126)⟩,⟨⟨(R u112 Z791 112),Z6787,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u4 Z1825 4),Z7525,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2920 57),(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,Z6992,Z1110,Z1110⟩,⟨(R Z2029 u111 111),(R Z7809 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3456⟩,⟨⟨(R u68 Z366 68),(R (R Z5463 u91 91) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,Z7137,Z1288,Z1288⟩,(R u77 Z2339 77),Z3739⟩,⟨⟨Z595,Z6309,Z595,Z595⟩,⟨Z1553,Z7412,Z1553,Z1553⟩,(R u53 Z2725 53),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z882,(R Z6836 u111 111),Z882,Z882⟩,⟨(R u68 Z1862 68),Z7599,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 (R u42 Z2954 42) 57),(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5238 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1128,(R (R Z7031 u46 46) u111 111),Z1128,Z1128⟩,(R u57 (R u42 Z2086 42) 57),Z3505⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5576 u127 127),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1330,(R Z7168 u46 46),Z1330,Z1330⟩,(R u128 (R u112 Z2492 112) 128),Z3833⟩,⟨⟨Z669,Z6713,Z669,Z669⟩,⟨(R u65 Z1689 65),Z7445,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2753,Z4592⟩,⟨⟨(R Z941 u51 51),(R Z6865 u46 46),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u117 Z1917 117),(R Z7678 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u124 Z3098 124),(R (R Z4924 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20914 ok20914)
